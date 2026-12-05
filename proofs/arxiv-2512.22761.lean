import OMAStatements.S_arxiv_2512_22761
import Mathlib

namespace OMA.P_arxiv_2512_22761

open OMA.S_arxiv_2512_22761
open scoped BigOperators Classical

/-! ### Part 1: Perfect Matching Partner Involution and Basic Cardinality Lemmas -/

private lemma pm_not_isDiag {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsPerfectMatching G M)
    {e : Sym2 V} (he : e ∈ M) : ¬ e.IsDiag :=
  G.not_isDiag_of_mem_edgeSet (hM.1 e he)

/-- The unique edge of a perfect matching `M` incident to vertex `v`. -/
private noncomputable def pmEdge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsPerfectMatching G M) (v : V) : Sym2 V :=
  Classical.choose (hM.2 v)

private lemma pmEdge_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsPerfectMatching G M) (v : V) :
    pmEdge hM v ∈ M :=
  (Classical.choose_spec (hM.2 v)).1.1

private lemma mem_pmEdge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsPerfectMatching G M) (v : V) :
    v ∈ pmEdge hM v :=
  (Classical.choose_spec (hM.2 v)).1.2

private lemma pmEdge_eq_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsPerfectMatching G M)
    {v : V} {e : Sym2 V} (he : e ∈ M) (hv : v ∈ e) : e = pmEdge hM v :=
  (Classical.choose_spec (hM.2 v)).2 e ⟨he, hv⟩

/-- The unique partner `mate hM v` of vertex `v` in perfect matching `M`. -/
private noncomputable def mate {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsPerfectMatching G M) (v : V) : V :=
  Sym2.Mem.other (mem_pmEdge hM v)

private lemma pmEdge_eq_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsPerfectMatching G M) (v : V) :
    pmEdge hM v = s(v, mate hM v) :=
  (Sym2.other_spec (mem_pmEdge hM v)).symm

private lemma pair_mate_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsPerfectMatching G M) (v : V) :
    s(v, mate hM v) ∈ M := by
  rw [← pmEdge_eq_pair]; exact pmEdge_mem hM v

private lemma adj_mate {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsPerfectMatching G M) (v : V) :
    G.Adj v (mate hM v) :=
  G.mem_edgeSet.mp (hM.1 _ (pair_mate_mem hM v))

private lemma mate_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsPerfectMatching G M) (v : V) :
    mate hM v ≠ v :=
  (adj_mate hM v).ne.symm

private lemma mate_eq_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsPerfectMatching G M)
    {u v : V} (h : s(u, v) ∈ M) : mate hM u = v := by
  have heq : s(u, v) = s(u, mate hM u) :=
    (pmEdge_eq_of_mem hM h (Sym2.mem_mk_left u v)).trans (pmEdge_eq_pair hM u)
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨_, h2⟩ | ⟨h1, h2⟩
  · exact h2.symm
  · exact h1.symm.trans h2.symm

private lemma mate_mate {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsPerfectMatching G M) (v : V) :
    mate hM (mate hM v) = v := by
  apply mate_eq_of_mem hM
  rw [Sym2.eq_swap]; exact pair_mate_mem hM v

private lemma mate_injective {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsPerfectMatching G M) :
    Function.Injective (mate hM) :=
  Function.LeftInverse.injective (mate_mate hM)

private lemma pm_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsPerfectMatching G M) :
    2 * M.card = Fintype.card V := by
  have hfiber : ∀ e ∈ M, (Finset.univ.filter (fun v : V => pmEdge hM v = e)).card = 2 := by
    intro e he
    rcases e with ⟨u, w⟩
    have hne : u ≠ w := by
      intro h; subst h; exact pm_not_isDiag hM he rfl
    have hset : Finset.univ.filter (fun v : V => pmEdge hM v = s(u, w)) = {u, w} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hv
        have hmem : v ∈ s(u, w) := hv ▸ mem_pmEdge hM v
        exact Sym2.mem_iff.mp hmem
      · rintro (h | h)
        · rw [h]; exact (pmEdge_eq_of_mem hM he (Sym2.mem_mk_left u w)).symm
        · rw [h]; exact (pmEdge_eq_of_mem hM he (Sym2.mem_mk_right u w)).symm
    rw [hset, Finset.card_pair hne]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := pmEdge hM) (s := Finset.univ) (t := M)
    (fun v _ => pmEdge_mem hM v)
  rw [Finset.card_univ, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  exact hsum.symm

/-- Vertices saturated by a subset `T ⊆ M` of a perfect matching `M`. -/
private def satVerts {V : Type*} [Fintype V] [DecidableEq V] (T : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter (fun v => ∃ e ∈ T, v ∈ e)

private lemma card_satVerts {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsPerfectMatching G M)
    {T : Finset (Sym2 V)} (hT : T ⊆ M) :
    (satVerts T).card = 2 * T.card := by
  have hfiber : ∀ e ∈ T, ((satVerts T).filter (fun v : V => pmEdge hM v = e)).card = 2 := by
    intro e he
    have heM : e ∈ M := hT he
    rcases e with ⟨u, w⟩
    have hne : u ≠ w := fun h => pm_not_isDiag hM heM (by subst h; rfl)
    have hset : (satVerts T).filter (fun v : V => pmEdge hM v = s(u, w)) = {u, w} := by
      ext v
      simp only [Finset.mem_filter, satVerts, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hv⟩
        exact Sym2.mem_iff.mp (hv ▸ mem_pmEdge hM v)
      · rintro (h | h)
        · rw [h]; exact ⟨⟨s(u, w), he, Sym2.mem_mk_left u w⟩, (pmEdge_eq_of_mem hM heM (Sym2.mem_mk_left u w)).symm⟩
        · rw [h]; exact ⟨⟨s(u, w), he, Sym2.mem_mk_right u w⟩, (pmEdge_eq_of_mem hM heM (Sym2.mem_mk_right u w)).symm⟩
    rw [hset, Finset.card_pair hne]
  have hmaps : ∀ v ∈ satVerts T, pmEdge hM v ∈ T := by
    intro v hv
    rcases (Finset.mem_filter.mp hv).2 with ⟨e, heT, hve⟩
    rw [← pmEdge_eq_of_mem hM (hT heT) hve]; exact heT
  have hsum := Finset.card_eq_sum_card_fiberwise (f := pmEdge hM) (s := satVerts T) (t := T) hmaps
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm] at hsum
  exact hsum

/-- Every perfect matching of a graph on `2n` vertices (`n ≥ 1`) has a forcing set of size `n - 1`. -/
private lemma forcingNumber_le_pred {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsPerfectMatching G M)
    {n : ℕ} (hn : Fintype.card V = 2 * n) (hn1 : 1 ≤ n) :
    forcingNumber G M ≤ n - 1 := by
  have hMcard : M.card = n := by have := pm_card_eq hM; omega
  have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e₀, he₀⟩ := hMne
  let S := M.erase e₀
  have hS : IsForcingSet G M S := by
    refine ⟨hM, Finset.erase_subset e₀ M, fun M' hM' hSM' => ?_⟩
    have hM'card : M'.card = n := by have := pm_card_eq hM'; omega
    -- Show `e₀ ∈ M'`, hence `M ⊆ M'`, hence `M' = M`!
    rcases e₀ with ⟨u, w⟩
    have hne : u ≠ w := fun h => pm_not_isDiag hM he₀ (by subst h; rfl)
    have hu_not : ∀ e ∈ S, u ∉ e := by
      intro e heS hue
      have heq := pmEdge_eq_of_mem hM (Finset.mem_of_mem_erase heS) hue
      have heq0 := pmEdge_eq_of_mem hM he₀ (Sym2.mem_mk_left u w)
      exact (Finset.ne_of_mem_erase heS) (heq.trans heq0.symm)
    have hw_not : ∀ e ∈ S, w ∉ e := by
      intro e heS hwe
      have heq := pmEdge_eq_of_mem hM (Finset.mem_of_mem_erase heS) hwe
      have heq0 := pmEdge_eq_of_mem hM he₀ (Sym2.mem_mk_right u w)
      exact (Finset.ne_of_mem_erase heS) (heq.trans heq0.symm)
    have hmate_u : mate hM' u = w := by
      set z := mate hM' u
      have hz_ne_u : z ≠ u := mate_ne hM' u
      by_contra hzw
      have hz_mem_S : pmEdge hM z ∈ S := by
        refine Finset.mem_erase.mpr ⟨?_, pmEdge_mem hM z⟩
        intro heq
        have hz_in : z ∈ s(u, w) := by change z ∈ Quot.mk (Sym2.Rel V) (u, w); rw [← heq]; exact mem_pmEdge hM z
        rcases Sym2.mem_iff.mp hz_in with h1 | h2
        · exact hz_ne_u h1
        · exact hzw h2
      have h1 := pmEdge_eq_of_mem hM' (hSM' hz_mem_S) (mem_pmEdge hM z)
      have h2 := pmEdge_eq_of_mem hM' (pair_mate_mem hM' u) (Sym2.mem_mk_right u z)
      have hu_in : u ∈ pmEdge hM z := (h1.trans h2.symm) ▸ Sym2.mem_mk_left u z
      exact hu_not _ hz_mem_S hu_in
    have he0_M' : s(u, w) ∈ M' := hmate_u ▸ pair_mate_mem hM' u
    have hsub : M ⊆ M' := by
      intro e heM
      by_cases h : e = s(u, w)
      · rw [h]; exact he0_M'
      · exact hSM' (Finset.mem_erase.mpr ⟨h, heM⟩)
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hScard : S.card = n - 1 := by rw [Finset.card_erase_of_mem he₀, hMcard]
  exact Nat.sInf_le ⟨S, hS, hScard⟩

private lemma maxForcingNumber_le_pred {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} (hn : Fintype.card V = 2 * n) (hn1 : 1 ≤ n) :
    maxForcingNumber G ≤ n - 1 := by
  unfold maxForcingNumber
  refine csSup_le' ?_
  rintro k ⟨M, hM, rfl⟩
  exact forcingNumber_le_pred hM hn hn1

private lemma exists_pm_maxForcing {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} (hn : Fintype.card V = 2 * n) (hn1 : 1 ≤ n)
    (hpm : ∃ M : Finset (Sym2 V), IsPerfectMatching G M) :
    ∃ M : Finset (Sym2 V), IsPerfectMatching G M ∧ forcingNumber G M = maxForcingNumber G := by
  let S : Set ℕ := { k : ℕ | ∃ M : Finset (Sym2 V), IsPerfectMatching G M ∧ forcingNumber G M = k }
  have hne : S.Nonempty := by
    rcases hpm with ⟨M, hM⟩
    exact ⟨forcingNumber G M, M, hM, rfl⟩
  have hbdd : BddAbove S := ⟨n - 1, fun k hk => by rcases hk with ⟨M, hM, rfl⟩; exact forcingNumber_le_pred hM hn hn1⟩
  have hmem : sSup S ∈ S := Nat.sSup_mem hne hbdd
  exact hmem

private lemma forcingNumber_spec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsPerfectMatching G M) :
    ∃ S : Finset (Sym2 V), IsForcingSet G M S ∧ S.card = forcingNumber G M := by
  have hne : { k : ℕ | ∃ S : Finset (Sym2 V), IsForcingSet G M S ∧ S.card = k }.Nonempty :=
    ⟨M.card, M, ⟨hM, Finset.Subset.refl M, fun M' hM' hsub => by
      have h1 := pm_card_eq hM
      have h2 := pm_card_eq hM'
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm⟩, rfl⟩
  exact Nat.sInf_mem hne

private lemma forcingNumber_le_of_forcing {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M S : Finset (Sym2 V)} (hS : IsForcingSet G M S) :
    forcingNumber G M ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

private lemma minForcingNumber_le_of_pm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsPerfectMatching G M) :
    minForcingNumber G ≤ forcingNumber G M :=
  Nat.sInf_le ⟨M, hM, rfl⟩

private lemma exists_pm_minForcing {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hpm : ∃ M : Finset (Sym2 V), IsPerfectMatching G M) :
    ∃ M : Finset (Sym2 V), IsPerfectMatching G M ∧ forcingNumber G M = minForcingNumber G := by
  rcases hpm with ⟨M, hM⟩
  exact Nat.sInf_mem (s := { k : ℕ | ∃ M : Finset (Sym2 V), IsPerfectMatching G M ∧ forcingNumber G M = k })
    ⟨forcingNumber G M, M, hM, rfl⟩

/-- Key Lemma 2.1 (forcing-set form): if `n - k ≤ f(G, M)` and `T ⊆ M` has `T.card ≥ k + 1`,
then `M \ T` is NOT a forcing set, so there exists another perfect matching `M' ≠ M` containing `M \ T`. -/
private lemma exists_alt_pm_of_forcing_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : IsPerfectMatching G M)
    {n k : ℕ} (hn : Fintype.card V = 2 * n) (hF : n - k ≤ forcingNumber G M)
    {T : Finset (Sym2 V)} (hT : T ⊆ M) (hTcard : k + 1 ≤ T.card) :
    ∃ M' : Finset (Sym2 V), IsPerfectMatching G M' ∧ M \ T ⊆ M' ∧ M' ≠ M := by
  have hMcard : M.card = n := by have := pm_card_eq hM; omega
  have hScard : (M \ T).card < forcingNumber G M := by
    rw [Finset.card_sdiff_of_subset hT, hMcard]
    have hle : T.card ≤ n := by rw [← hMcard]; exact Finset.card_le_card hT
    omega
  by_contra hall
  push Not at hall
  have hforcing : IsForcingSet G M (M \ T) := ⟨hM, Finset.sdiff_subset, hall⟩
  exact not_lt_of_ge (forcingNumber_le_of_forcing hforcing) hScard

/-! ### Part 2: Theorem 3.1 & Corollary 3.2 (Confirming Conjecture 1.1 of Liu–Zhang) -/

private lemma thm_edges_ge_n_sq_div_k :
    ∀ k : ℕ, 1 ≤ k →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (n : ℕ), Fintype.card V = 2 * n → k ≤ n →
        ∀ M : Finset (Sym2 V), IsPerfectMatching G M → n - k ≤ forcingNumber G M →
        n ^ 2 ≤ k * G.edgeFinset.card := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ V _ _ G _ n hn hkn M hM hF
    have hMcard : M.card = n := by have := pm_card_eq hM; omega
    by_cases hk0 : k = 0
    · -- Base case `k + 1 = 1`: every pair of distinct edges in `M` has ≥ 2 non-`M` edges between them!
      subst hk0
      simp only [zero_add, one_mul]
      -- For each unordered pair `{e₁, e₂} ∈ M.powersetCard 2`, count edges in `E(G) \ M` with one endpoint in `e₁` and one in `e₂`
      let cross : Finset (Sym2 V) → Finset (Sym2 V) := fun P =>
        (G.edgeFinset \ M).filter (fun e =>
          ∃ u ∈ satVerts P, ∃ w ∈ satVerts P, e = s(u, w) ∧ pmEdge hM u ≠ pmEdge hM w)
      have hcross_ge2 : ∀ P ∈ M.powersetCard 2, 2 ≤ (cross P).card := by
        intro P hP
        rcases Finset.mem_powersetCard.mp hP with ⟨hPM, hPcard⟩
        obtain ⟨M', hM', hsub, hne⟩ := exists_alt_pm_of_forcing_ge hM hn hF hPM (by omega)
        -- `M' \ (M \ P)` has cardinality `2` and is disjoint from `M` (wait: could an edge of `P` be in `M'`?
        -- If one edge `e₁ ∈ P` is in `M'`, then `M' \ {e₁} \ (M \ P)` matches the 2 vertices of `e₂`, so `e₂ ∈ M'`, forcing `M' = M`!)
        have hP_disj : Disjoint P M' := by
          rw [Finset.disjoint_left]
          intro e₁ he₁P he₁M'
          obtain ⟨e₂, he₂P, hne12⟩ : ∃ e₂ ∈ P, e₂ ≠ e₁ := by
            have hlt : 1 < P.card := by omega
            obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
            by_cases h1 : a = e₁
            · exact ⟨b, hb, fun h => hab (h1.trans h.symm)⟩
            · exact ⟨a, ha, h1⟩
          have hP_eq : P = {e₁, e₂} := by
            have hsub2 : {e₁, e₂} ⊆ P := by
              intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
              · exact he₁P
              · rw [Finset.mem_singleton.mp hx]; exact he₂P
            exact (Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hne12.symm, hPcard])).symm
          -- Every edge of `M.erase e₂` is in `M'`!
          have hsub_er : M.erase e₂ ⊆ M' := by
            intro e he
            by_cases h1 : e = e₁
            · rw [h1]; exact he₁M'
            · exact hsub (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase he, by
                rw [hP_eq]; simp [h1, Finset.ne_of_mem_erase he]⟩)
          -- Hence `M' = M`, contradiction!
          have he2_M' : e₂ ∈ M' := by
            rcases e₂ with ⟨u, w⟩
            have hne_uw : u ≠ w := fun h => pm_not_isDiag hM (hPM he₂P) (by subst h; rfl)
            have hmu : mate hM' u = w := by
              set z := mate hM' u
              by_contra hzw
              have hz_er : pmEdge hM z ∈ M.erase s(u, w) := by
                refine Finset.mem_erase.mpr ⟨fun heq => ?_, pmEdge_mem hM z⟩
                have hz_in : z ∈ s(u, w) := by rw [← heq]; exact mem_pmEdge hM z
                rcases Sym2.mem_iff.mp hz_in with h1 | h2
                · exact mate_ne hM' u h1
                · exact hzw h2
              have h1 := pmEdge_eq_of_mem hM' (hsub_er hz_er) (mem_pmEdge hM z)
              have h2 := pmEdge_eq_of_mem hM' (pair_mate_mem hM' u) (Sym2.mem_mk_right u z)
              have hu_in : u ∈ pmEdge hM z := (h1.trans h2.symm) ▸ Sym2.mem_mk_left u z
              have heq_u := pmEdge_eq_of_mem hM (pmEdge_mem hM z) hu_in
              have heq_u0 := pmEdge_eq_of_mem hM (hPM he₂P) (Sym2.mem_mk_left u w)
              exact (Finset.ne_of_mem_erase hz_er) (heq_u.trans heq_u0.symm)
            exact hmu ▸ pair_mate_mem hM' u
          have hMsub : M ⊆ M' := by
            intro e heM
            by_cases h : e = e₂
            · rw [h]; exact he2_M'
            · exact hsub_er (Finset.mem_erase.mpr ⟨h, heM⟩)
          have hM'card : M'.card = n := by have := pm_card_eq hM'; omega
          exact hne (Finset.eq_of_subset_of_card_le hMsub (by omega)).symm
        -- Now every edge of `M' \ (M \ P)` belongs to `cross P`!
        have hsub_cross : M' \ (M \ P) ⊆ cross P := by
          intro e he
          rcases Finset.mem_sdiff.mp he with ⟨heM', henot⟩
          have henotM : e ∉ M := by
            intro heM
            by_cases heP : e ∈ P
            · exact Finset.disjoint_left.mp hP_disj heP heM'
            · exact henot (Finset.mem_sdiff.mpr ⟨heM, heP⟩)
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨G.mem_edgeFinset.mpr (hM'.1 e heM'), henotM⟩, ?_⟩
          rcases e with ⟨u, w⟩
          have hu_sat : u ∈ satVerts P := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, pmEdge hM u, ?_, mem_pmEdge hM u⟩
            by_contra hnotP
            have hmem' : pmEdge hM u ∈ M' := hsub (Finset.mem_sdiff.mpr ⟨pmEdge_mem hM u, hnotP⟩)
            have heq := (pmEdge_eq_of_mem hM' hmem' (mem_pmEdge hM u)).trans
              (pmEdge_eq_of_mem hM' heM' (Sym2.mem_mk_left u w)).symm
            exact henotM (heq ▸ pmEdge_mem hM u)
          have hw_sat : w ∈ satVerts P := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, pmEdge hM w, ?_, mem_pmEdge hM w⟩
            by_contra hnotP
            have hmem' : pmEdge hM w ∈ M' := hsub (Finset.mem_sdiff.mpr ⟨pmEdge_mem hM w, hnotP⟩)
            have heq := (pmEdge_eq_of_mem hM' hmem' (mem_pmEdge hM w)).trans
              (pmEdge_eq_of_mem hM' heM' (Sym2.mem_mk_right u w)).symm
            exact henotM (heq ▸ pmEdge_mem hM w)
          refine ⟨u, hu_sat, w, hw_sat, rfl, fun heq => ?_⟩
          have hne_uw : u ≠ w := fun h => pm_not_isDiag hM' heM' (by subst h; rfl)
          have hu_in : u ∈ pmEdge hM u := mem_pmEdge hM u
          have hw_in : w ∈ pmEdge hM u := heq ▸ mem_pmEdge hM w
          have hpair : s(u, w) = pmEdge hM u := by
            rcases hpm : pmEdge hM u with ⟨a, b⟩
            rw [hpm] at hu_in hw_in
            rcases Sym2.mem_iff.mp hu_in with rfl | rfl <;> rcases Sym2.mem_iff.mp hw_in with rfl | rfl
            · exact False.elim (hne_uw rfl)
            · rfl
            · exact Sym2.eq_swap
            · exact False.elim (hne_uw rfl)
          exact henotM (by change s(u, w) ∈ M; rw [hpair]; exact pmEdge_mem hM u)
        have hcard_diff : (M' \ (M \ P)).card = 2 := by
          have hM'card : M'.card = n := by have := pm_card_eq hM'; omega
          rw [Finset.card_sdiff_of_subset hsub, Finset.card_sdiff_of_subset hPM, hM'card, hMcard, hPcard]
          have hle : 2 ≤ n := by rw [← hMcard, ← hPcard]; exact Finset.card_le_card hPM
          omega
        exact hcard_diff ▸ Finset.card_le_card hsub_cross
      -- The sets `cross P` for `P ∈ M.powersetCard 2` are pairwise disjoint subsets of `G.edgeFinset \ M`!
      have hdisj : Set.PairwiseDisjoint (M.powersetCard 2 : Set (Finset (Sym2 V))) cross := by
        intro P₁ hP₁ P₂ hP₂ hne
        change Disjoint (cross P₁) (cross P₂)
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        rcases (Finset.mem_filter.mp he₁).2 with ⟨u₁, hu₁, w₁, hw₁, heq1, hne1⟩
        rcases (Finset.mem_filter.mp he₂).2 with ⟨u₂, hu₂, w₂, hw₂, heq2, hne2⟩
        have hP₁_eq : P₁ = {pmEdge hM u₁, pmEdge hM w₁} := by
          rcases Finset.mem_powersetCard.mp hP₁ with ⟨hP₁M, hP₁c⟩
          have hsub : {pmEdge hM u₁, pmEdge hM w₁} ⊆ P₁ := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · rcases (Finset.mem_filter.mp hu₁).2 with ⟨e', he', hu'⟩
              rwa [← pmEdge_eq_of_mem hM (hP₁M he') hu']
            · rw [Finset.mem_singleton.mp hx]
              rcases (Finset.mem_filter.mp hw₁).2 with ⟨e', he', hw'⟩
              rwa [← pmEdge_eq_of_mem hM (hP₁M he') hw']
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne1, hP₁c])).symm
        have hP₂_eq : P₂ = {pmEdge hM u₂, pmEdge hM w₂} := by
          rcases Finset.mem_powersetCard.mp hP₂ with ⟨hP₂M, hP₂c⟩
          have hsub : {pmEdge hM u₂, pmEdge hM w₂} ⊆ P₂ := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · rcases (Finset.mem_filter.mp hu₂).2 with ⟨e', he', hu'⟩
              rwa [← pmEdge_eq_of_mem hM (hP₂M he') hu']
            · rw [Finset.mem_singleton.mp hx]
              rcases (Finset.mem_filter.mp hw₂).2 with ⟨e', he', hw'⟩
              rwa [← pmEdge_eq_of_mem hM (hP₂M he') hw']
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne2, hP₂c])).symm
        have hpair : s(u₁, w₁) = s(u₂, w₂) := heq1.symm.trans heq2
        rw [Sym2.eq_iff] at hpair
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne (hP₁_eq.trans hP₂_eq.symm)
        · exact hne (hP₁_eq.trans ((Finset.pair_comm _ _).trans hP₂_eq.symm))
      have hbi_sub : (M.powersetCard 2).biUnion cross ⊆ G.edgeFinset \ M := by
        intro e he
        rcases Finset.mem_biUnion.mp he with ⟨P, _, heP⟩
        exact (Finset.mem_filter.mp heP).1
      have hM_sub : M ⊆ G.edgeFinset := fun e he => G.mem_edgeFinset.mpr (hM.1 e he)
      have hbi_card : 2 * (n.choose 2) ≤ (G.edgeFinset \ M).card := by
        calc 2 * (n.choose 2)
            = ∑ _P ∈ M.powersetCard 2, 2 := by
                rw [Finset.sum_const, Finset.card_powersetCard, hMcard, smul_eq_mul, mul_comm]
          _ ≤ ∑ P ∈ M.powersetCard 2, (cross P).card := Finset.sum_le_sum hcross_ge2
          _ = ((M.powersetCard 2).biUnion cross).card := (Finset.card_biUnion hdisj).symm
          _ ≤ (G.edgeFinset \ M).card := Finset.card_le_card hbi_sub
      have htot : G.edgeFinset.card = M.card + (G.edgeFinset \ M).card := by
        have := Finset.card_sdiff_add_card_eq_card hM_sub; omega
      have hch : 2 * n.choose 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      have h1 : n + n * (n - 1) = n ^ 2 := by
        cases n with | zero => simp | succ n => simp only [Nat.add_sub_cancel]; ring
      rw [hch] at hbi_card
      omega
    · -- Inductive step `k + 1 ≥ 2` (`1 ≤ k`)
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hVne : (Finset.univ : Finset V).Nonempty := by
        rw [Finset.univ_nonempty_iff]
        exact Fintype.card_pos_iff.mp (by omega)
      obtain ⟨w, _, hw_min⟩ := Finset.exists_min_image Finset.univ (fun v : V => G.degree v) hVne
      set d := G.degree w
      let N := G.neighborFinset w
      have hNcard : N.card = d := G.card_neighborFinset_eq_degree w
      let D_edges : Finset (Sym2 V) := M.filter (fun e => ∃ v ∈ N, v ∈ e)
      set t := D_edges.card
      -- `t ≤ d` because `pmEdge hM` maps `N` onto `D_edges`!
      have ht_le_d : t ≤ d := by
        have hsub : D_edges ⊆ N.image (pmEdge hM) := by
          intro e he
          rcases (Finset.mem_filter.mp he) with ⟨heM, v, hvN, hve⟩
          exact Finset.mem_image.mpr ⟨v, hvN, (pmEdge_eq_of_mem hM heM hve).symm⟩
        exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by rw [hNcard]))
      have hDsub : D_edges ⊆ M := Finset.filter_subset _ _
      have ht_le_n : t ≤ n := by rw [← hMcard]; exact Finset.card_le_card hDsub
      -- Case A: `n - t ≤ k` (i.e. `t ≥ n - k`)
      by_cases hcase : n - t ≤ k
      · have hhand : 2 * n * d ≤ 2 * G.edgeFinset.card := by
          rw [← G.sum_degrees_eq_twice_card_edges]
          calc 2 * n * d = ∑ _v : V, d := by rw [Finset.sum_const, Finset.card_univ, hn, smul_eq_mul]
            _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum (fun v _ => hw_min v (Finset.mem_univ v))
        have he_ge : n * t ≤ G.edgeFinset.card := by
          have hnd : 2 * (n * d) ≤ 2 * G.edgeFinset.card := by linarith
          have : n * d ≤ G.edgeFinset.card := by omega
          exact le_trans (Nat.mul_le_mul_left n ht_le_d) this
        have hnt : n - k ≤ t := by omega
        have he_ge2 : n * (n - k) ≤ G.edgeFinset.card := le_trans (Nat.mul_le_mul_left n hnt) he_ge
        -- `(k + 1) * n * (n - k) ≥ n^2` because `n ≥ k + 1`!
        have hmul : n ^ 2 ≤ (k + 1) * (n * (n - k)) := by
          have hsub : n * (n - k) + n * k = n * n := by
            rw [← Nat.mul_add, Nat.sub_add_cancel (by omega : k ≤ n)]
          have h1 : 1 ≤ n - k := by omega
          have h2 : n ≤ n * (n - k) := Nat.le_mul_of_pos_right n h1
          nlinarith
        exact le_trans hmul (Nat.mul_le_mul_left (k + 1) he_ge2)
      · -- Case B: `k ≤ n - t` (actually `k + 1 ≤ n - t`!)
        have hk_le_nt : k ≤ n - t := by omega
        let Vdel : Finset V := satVerts D_edges
        have hVdel_card : Vdel.card = 2 * t := card_satVerts hM hDsub
        have hN_sub_Vdel : N ⊆ Vdel := by
          intro v hvN
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, pmEdge hM v,
            Finset.mem_filter.mpr ⟨pmEdge_mem hM v, v, hvN, mem_pmEdge hM v⟩, mem_pmEdge hM v⟩
        have hw_in_Vdel : w ∈ Vdel := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, pmEdge hM w, ?_, mem_pmEdge hM w⟩
          refine Finset.mem_filter.mpr ⟨pmEdge_mem hM w, mate hM w,
            (G.mem_neighborFinset w _).mpr (adj_mate hM w), ?_⟩
          rw [pmEdge_eq_pair]; exact Sym2.mem_mk_right w (mate hM w)
        -- Induced graph `G'` on `V' := { v : V // v ∉ Vdel }`
        let V' := { v : V // v ∉ Vdel }
        have hV'card : Fintype.card V' = 2 * (n - t) := by
          dsimp only [V']
          have h1 := Fintype.card_subtype_compl (fun v : V => v ∈ Vdel)
          rw [Fintype.card_coe, hn, hVdel_card] at h1
          omega
        let G' : SimpleGraph V' := G.comap Subtype.val
        let liftEdge : Sym2 V' → Sym2 V := Sym2.map Subtype.val
        have hlift_inj : Function.Injective liftEdge := Sym2.map.injective Subtype.val_injective
        -- Lift `M \ D_edges` to a perfect matching `M'` of `G'`
        let M' : Finset (Sym2 V') := Finset.univ.filter (fun e => liftEdge e ∈ M \ D_edges)
        have hmem_M' : ∀ e : Sym2 V', e ∈ M' ↔ liftEdge e ∈ M \ D_edges := by
          intro e; simp [M']
        have hM'_pm : IsPerfectMatching G' M' := by
          refine ⟨fun e he => ?_, fun v => ?_⟩
          · rcases e with ⟨u, x⟩
            exact G.mem_edgeSet.mp (hM.1 _ (Finset.mem_sdiff.mp ((hmem_M' _).mp he)).1)
          · have hvM : pmEdge hM v.1 ∈ M \ D_edges := by
              refine Finset.mem_sdiff.mpr ⟨pmEdge_mem hM v.1, fun hD => ?_⟩
              exact v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, pmEdge hM v.1, hD, mem_pmEdge hM v.1⟩)
            have hmv_not : mate hM v.1 ∉ Vdel := by
              intro hmv
              rcases (Finset.mem_filter.mp hmv).2 with ⟨e, heD, hme⟩
              have heq : e = pmEdge hM v.1 := by
                have h1 := pmEdge_eq_of_mem hM (hDsub heD) hme
                have h2 : pmEdge hM (mate hM v.1) = pmEdge hM v.1 := by
                  rw [pmEdge_eq_pair, mate_mate, Sym2.eq_swap, ← pmEdge_eq_pair]
                exact h1.trans h2
              exact (Finset.mem_sdiff.mp hvM).2 (heq ▸ heD)
            let e₀ : Sym2 V' := s(v, ⟨mate hM v.1, hmv_not⟩)
            refine ⟨e₀, ⟨(hmem_M' e₀).mpr (by
              change s(v.1, mate hM v.1) ∈ M \ D_edges
              rw [← pmEdge_eq_pair]; exact hvM), Sym2.mem_mk_left _ _⟩, ?_⟩
            rintro e ⟨heM', hve⟩
            apply hlift_inj
            have heM : liftEdge e ∈ M := (Finset.mem_sdiff.mp ((hmem_M' e).mp heM')).1
            have hv_in : v.1 ∈ liftEdge e := Sym2.mem_map.mpr ⟨v, hve, rfl⟩
            have heq := pmEdge_eq_of_mem hM heM hv_in
            rw [heq, pmEdge_eq_pair]; rfl
        -- Show `(n - t) - k ≤ forcingNumber G' M'`
        have hF' : (n - t) - k ≤ forcingNumber G' M' := by
          obtain ⟨S', hS'_forc, hS'_card⟩ := forcingNumber_spec hM'_pm
          rw [← hS'_card]
          by_contra hlt
          push Not at hlt
          let T' := M' \ S'
          have hM'card : M'.card = n - t := by have := pm_card_eq hM'_pm; omega
          have hT'card : k + 1 ≤ T'.card := by rw [Finset.card_sdiff_of_subset hS'_forc.2.1, hM'card]; omega
          -- Take `T := T'.image liftEdge ∪ {pmEdge hM w} ⊆ M`! Wait: `T'.card` might be `≥ k + 1`, we only need `T.card ≥ k + 2`!
          have hsub_lift : T'.image liftEdge ⊆ M \ D_edges := by
            intro e he
            rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
            exact (hmem_M' e').mp (Finset.mem_sdiff.mp he').1
          have hw_not_in : pmEdge hM w ∉ T'.image liftEdge := by
            intro hmem
            have hnotD := (Finset.mem_sdiff.mp (hsub_lift hmem)).2
            exact hnotD (Finset.mem_filter.mpr ⟨pmEdge_mem hM w, mate hM w,
              (G.mem_neighborFinset w _).mpr (adj_mate hM w), by rw [pmEdge_eq_pair]; exact Sym2.mem_mk_right _ _⟩)
          let T := insert (pmEdge hM w) (T'.image liftEdge)
          have hTM : T ⊆ M := Finset.insert_subset (pmEdge_mem hM w) (Finset.Subset.trans hsub_lift Finset.sdiff_subset)
          have hTcard : (k + 1) + 1 ≤ T.card := by
            rw [Finset.card_insert_of_notMem hw_not_in, Finset.card_image_of_injective _ hlift_inj]
            omega
          obtain ⟨M₁, hM₁, hsub₁, hne₁⟩ := exists_alt_pm_of_forcing_ge hM hn hF hTM hTcard
          -- Crucial observation: `pmEdge hM w ∈ M₁` because `w` has no neighbor outside `Vdel`,
          -- and every vertex in `Vdel \ {w, mate hM w}` is already matched by `M \ T`!
          have hw_stay : pmEdge hM w ∈ M₁ := by
            set z := mate hM₁ w
            have hz_in_N : z ∈ N := (G.mem_neighborFinset w _).mpr (adj_mate hM₁ w)
            have hz_in_Vdel : z ∈ Vdel := hN_sub_Vdel hz_in_N
            have hzm : z = mate hM w := by
              by_contra hne_z
              have hze_in_D : pmEdge hM z ∈ D_edges := by
                rcases (Finset.mem_filter.mp hz_in_Vdel).2 with ⟨e, heD, hze⟩
                rwa [← pmEdge_eq_of_mem hM (hDsub heD) hze]
              have hze_ne_w : pmEdge hM z ≠ pmEdge hM w := by
                intro heq
                have hz_mem : z ∈ s(w, mate hM w) := by rw [← pmEdge_eq_pair, ← heq]; exact mem_pmEdge hM z
                rcases Sym2.mem_iff.mp hz_mem with h1 | h2
                · exact mate_ne hM₁ w h1
                · exact hne_z h2
              have hze_not_T : pmEdge hM z ∉ T := by
                simp only [T, Finset.mem_insert, not_or]
                exact ⟨hze_ne_w, fun hmem => (Finset.mem_sdiff.mp (hsub_lift hmem)).2 hze_in_D⟩
              have hze_in_M₁ : pmEdge hM z ∈ M₁ := hsub₁ (Finset.mem_sdiff.mpr ⟨pmEdge_mem hM z, hze_not_T⟩)
              have heq1 := pmEdge_eq_of_mem hM₁ hze_in_M₁ (mem_pmEdge hM z)
              have heq2 := pmEdge_eq_of_mem hM₁ (pair_mate_mem hM₁ w) (Sym2.mem_mk_right w z)
              have hw_in : w ∈ pmEdge hM z := (heq1.trans heq2.symm) ▸ Sym2.mem_mk_left w z
              exact hze_ne_w (pmEdge_eq_of_mem hM (pmEdge_mem hM z) hw_in)
            rw [pmEdge_eq_pair, ← hzm]; exact pair_mate_mem hM₁ w
          -- Now every edge of `D_edges` is in `M₁`!
          have hD_sub_M₁ : D_edges ⊆ M₁ := by
            intro e heD
            by_cases hew : e = pmEdge hM w
            · rw [hew]; exact hw_stay
            · exact hsub₁ (Finset.mem_sdiff.mpr ⟨hDsub heD, by
                simp only [T, Finset.mem_insert, not_or]
                exact ⟨hew, fun hmem => (Finset.mem_sdiff.mp (hsub_lift hmem)).2 heD⟩⟩)
          -- Hence `M₁ \ D_edges` lifts to a perfect matching `M₁'` of `G'` containing `S'` and `≠ M'`!
          let M₁' : Finset (Sym2 V') := Finset.univ.filter (fun e => liftEdge e ∈ M₁ \ D_edges)
          have hM₁'_pm : IsPerfectMatching G' M₁' := by
            refine ⟨fun e he => ?_, fun v => ?_⟩
            · rcases e with ⟨u, x⟩
              exact G.mem_edgeSet.mp (hM₁.1 _ (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).2).1)
            · have hv_notD : pmEdge hM₁ v.1 ∉ D_edges := fun hD =>
                v.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v.1, pmEdge hM₁ v.1, hD, mem_pmEdge hM₁ v.1⟩)
              have hmv_not : mate hM₁ v.1 ∉ Vdel := by
                intro hmv
                rcases (Finset.mem_filter.mp hmv).2 with ⟨e, heD, hme⟩
                have heq : e = pmEdge hM₁ v.1 := by
                  have h1 := pmEdge_eq_of_mem hM₁ (hD_sub_M₁ heD) hme
                  have h2 : pmEdge hM₁ (mate hM₁ v.1) = pmEdge hM₁ v.1 := by
                    rw [pmEdge_eq_pair, mate_mate, Sym2.eq_swap, ← pmEdge_eq_pair]
                  exact h1.trans h2
                exact hv_notD (heq ▸ heD)
              let e₀ : Sym2 V' := s(v, ⟨mate hM₁ v.1, hmv_not⟩)
              refine ⟨e₀, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, Finset.mem_sdiff.mpr ⟨by
                change s(v.1, mate hM₁ v.1) ∈ M₁; rw [← pmEdge_eq_pair]; exact pmEdge_mem hM₁ v.1,
                by change s(v.1, mate hM₁ v.1) ∉ D_edges; rw [← pmEdge_eq_pair]; exact hv_notD⟩⟩,
                Sym2.mem_mk_left _ _⟩, ?_⟩
              rintro e ⟨heM₁', hve⟩
              apply hlift_inj
              have heM₁ : liftEdge e ∈ M₁ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp heM₁').2).1
              have heq := pmEdge_eq_of_mem hM₁ heM₁ (Sym2.mem_map.mpr ⟨v, hve, rfl⟩)
              rw [heq, pmEdge_eq_pair]; rfl
          have hS'_sub : S' ⊆ M₁' := by
            intro e heS'
            have heM' : e ∈ M' := hS'_forc.2.1 heS'
            have hle_diff := (hmem_M' e).mp heM'
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp hle_diff).2⟩⟩
            apply hsub₁
            refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hle_diff).1, ?_⟩
            simp only [T, Finset.mem_insert, not_or]
            refine ⟨fun heq => (Finset.mem_sdiff.mp hle_diff).2 (heq ▸ Finset.mem_filter.mpr
              ⟨pmEdge_mem hM w, mate hM w, (G.mem_neighborFinset w _).mpr (adj_mate hM w),
                by rw [pmEdge_eq_pair]; exact Sym2.mem_mk_right _ _⟩), ?_⟩
            rintro hmem
            rcases Finset.mem_image.mp hmem with ⟨e', he', heq⟩
            have : e' = e := hlift_inj heq
            subst this
            exact (Finset.mem_sdiff.mp he').2 heS'
          have hM₁'_eq : M₁' = M' := hS'_forc.2.2 M₁' hM₁'_pm hS'_sub
          -- Deduce `M₁ = M`, contradicting `hne₁`!
          apply hne₁
          have hM₁_sub_M : M₁ ⊆ M := by
            intro e heM₁
            by_cases heD : e ∈ D_edges
            · exact hDsub heD
            · rcases e with ⟨u, x⟩
              have hu_not : u ∉ Vdel := by
                intro hu
                rcases (Finset.mem_filter.mp hu).2 with ⟨e', he'D, hue'⟩
                have h1 := pmEdge_eq_of_mem hM₁ (hD_sub_M₁ he'D) hue'
                have h2 := pmEdge_eq_of_mem hM₁ heM₁ (Sym2.mem_mk_left u x)
                exact heD ((h2.trans h1.symm) ▸ he'D)
              have hx_not : x ∉ Vdel := by
                intro hx
                rcases (Finset.mem_filter.mp hx).2 with ⟨e', he'D, hxe'⟩
                have h1 := pmEdge_eq_of_mem hM₁ (hD_sub_M₁ he'D) hxe'
                have h2 := pmEdge_eq_of_mem hM₁ heM₁ (Sym2.mem_mk_right u x)
                exact heD ((h2.trans h1.symm) ▸ he'D)
              let e' : Sym2 V' := s(⟨u, hu_not⟩, ⟨x, hx_not⟩)
              have he'_mem : e' ∈ M₁' := Finset.mem_filter.mpr ⟨Finset.mem_univ e',
                Finset.mem_sdiff.mpr ⟨heM₁, heD⟩⟩
              rw [hM₁'_eq] at he'_mem
              exact (Finset.mem_sdiff.mp ((hmem_M' e').mp he'_mem)).1
          have hM₁card : M₁.card = n := by have := pm_card_eq hM₁; omega
          exact Finset.eq_of_subset_of_card_le hM₁_sub_M (by omega)
        -- Apply induction hypothesis to `G'`!
        have hIH : (n - t) ^ 2 ≤ k * G'.edgeFinset.card :=
          ih hk1 V' G' (n - t) hV'card hk_le_nt M' hM'_pm hF'
        -- Count edges: `G'.edgeFinset.card + d * t ≤ G.edgeFinset.card`!
        let E_in : Finset (Sym2 V) := G'.edgeFinset.image liftEdge
        have hEin_sub : E_in ⊆ G.edgeFinset := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
          rcases e' with ⟨u, x⟩
          exact G.mem_edgeFinset.mpr (G'.mem_edgeFinset.mp he')
        have hEin_card : E_in.card = G'.edgeFinset.card := Finset.card_image_of_injective _ hlift_inj
        -- Every edge incident to `v ∈ Vdel` is in `G.edgeFinset \ E_in`!
        have hdeg_sum : ∑ v ∈ Vdel, G.degree v ≤ 2 * (G.edgeFinset \ E_in).card := by
          have hinc : ∀ v ∈ Vdel, (G.incidenceFinset v) ⊆ G.edgeFinset \ E_in := by
            intro v hv e he
            refine Finset.mem_sdiff.mpr ⟨G.incidenceFinset_subset v he, fun hmem => ?_⟩
            rcases Finset.mem_image.mp hmem with ⟨e', _, rfl⟩
            rcases e' with ⟨u, x⟩
            rcases Sym2.mem_iff.mp ((G.mem_incidenceFinset v _).mp he).2 with h1 | h2
            · exact u.2 (h1 ▸ hv)
            · exact x.2 (h2 ▸ hv)
          -- Double count pairs `(v, e)` with `v ∈ Vdel`, `e ∈ G.edgeFinset \ E_in`, `v ∈ e`
          have h1 : ∑ v ∈ Vdel, G.degree v =
              ∑ e ∈ G.edgeFinset \ E_in, (Vdel.filter (fun v => v ∈ e)).card := by
            calc ∑ v ∈ Vdel, G.degree v
                = ∑ v ∈ Vdel, (G.incidenceFinset v).card := Finset.sum_congr rfl (fun v _ => (G.card_incidenceFinset_eq_degree v).symm)
              _ = ∑ v ∈ Vdel, ((G.edgeFinset \ E_in).filter (fun e => v ∈ e)).card := by
                  refine Finset.sum_congr rfl (fun v hv => congrArg Finset.card ?_)
                  ext e
                  simp only [Finset.mem_filter, G.mem_incidenceFinset]
                  constructor
                  · intro he; exact ⟨hinc v hv ((G.mem_incidenceFinset v e).mpr he), he.2⟩
                  · rintro ⟨he, hve⟩; exact ⟨G.mem_edgeFinset.mp (Finset.mem_sdiff.mp he).1, hve⟩
              _ = ∑ v ∈ Vdel, ∑ e ∈ G.edgeFinset \ E_in, if v ∈ e then 1 else 0 := by
                  refine Finset.sum_congr rfl (fun v _ => ?_); rw [Finset.card_filter]
              _ = ∑ e ∈ G.edgeFinset \ E_in, ∑ v ∈ Vdel, if v ∈ e then 1 else 0 := Finset.sum_comm
              _ = ∑ e ∈ G.edgeFinset \ E_in, (Vdel.filter (fun v => v ∈ e)).card := by
                  refine Finset.sum_congr rfl (fun e _ => ?_); rw [Finset.card_filter]
          rw [h1]
          calc ∑ e ∈ G.edgeFinset \ E_in, (Vdel.filter (fun v => v ∈ e)).card
              ≤ ∑ _e ∈ G.edgeFinset \ E_in, 2 := by
                refine Finset.sum_le_sum (fun e _ => ?_)
                rcases e with ⟨u, x⟩
                have hsub : Vdel.filter (fun v => v ∈ s(u, x)) ⊆ {u, x} := by
                  intro v hv
                  rcases Sym2.mem_iff.mp (Finset.mem_filter.mp hv).2 with rfl | rfl <;> simp
                exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
            _ = 2 * (G.edgeFinset \ E_in).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have hdel_edges : t * t ≤ (G.edgeFinset \ E_in).card := by
          have hsum_ge : 2 * t * d ≤ ∑ v ∈ Vdel, G.degree v := by
            calc 2 * t * d = ∑ _v ∈ Vdel, d := by rw [Finset.sum_const, hVdel_card, smul_eq_mul]
              _ ≤ ∑ v ∈ Vdel, G.degree v := Finset.sum_le_sum (fun v _ => hw_min v (Finset.mem_univ v))
          have htd2 : 2 * (t * d) ≤ 2 * (G.edgeFinset \ E_in).card := by linarith
          have h1 : t * d ≤ (G.edgeFinset \ E_in).card := by omega
          exact le_trans (Nat.mul_le_mul_left t ht_le_d) h1
        have htot : G.edgeFinset.card = G'.edgeFinset.card + (G.edgeFinset \ E_in).card := by
          have := Finset.card_sdiff_add_card_eq_card hEin_sub; rw [hEin_card] at this; omega
        -- Combine `(n - t)^2 ≤ k * e(G')` and `t^2 ≤ e(G) - e(G')`!
        have hkey : k * n ^ 2 ≤ k * ((k + 1) * G.edgeFinset.card) := by
          have h1 : (n - t) ^ 2 + k * (t * t) ≤ k * G.edgeFinset.card := by
            rw [htot, Nat.mul_add]
            exact Nat.add_le_add hIH (Nat.mul_le_mul_left k hdel_edges)
          -- `(k + 1) * ((n - t)^2 + k * t^2) = k * n^2 + ((k + 1) * t - n)^2` in `ℤ`!
          have hident : (k : ℤ) * (n : ℤ) ^ 2 ≤ ((k : ℤ) + 1) * (((n : ℤ) - (t : ℤ)) ^ 2 + (k : ℤ) * ((t : ℤ) * (t : ℤ))) := by
            nlinarith [sq_nonneg (((k : ℤ) + 1) * (t : ℤ) - (n : ℤ))]
          have hident_nat : k * n ^ 2 ≤ (k + 1) * ((n - t) ^ 2 + k * (t * t)) := by
            zify [ht_le_n]
            exact hident
          calc k * n ^ 2 ≤ (k + 1) * ((n - t) ^ 2 + k * (t * t)) := hident_nat
            _ ≤ (k + 1) * (k * G.edgeFinset.card) := Nat.mul_le_mul_left (k + 1) h1
            _ = k * ((k + 1) * G.edgeFinset.card) := by ring
        exact Nat.le_of_mul_le_mul_left hkey hk1

/-! ### Part 3: Bipartite Forcing Lower Bounds (Corollary 2.2, Lemma 5.4, Corollary 5.3, Theorem 5.1) -/

/-- Lemma 5.4 (Liu–Zhang): if `G` is bipartite with a perfect matching `M` and forcing set `S ⊆ M`
with `S ≠ M`, then `G - V(S)` has a vertex of degree `≤ 1`, so `minDeg G ≤ S.card + 1`. -/
private lemma min_deg_le_forcing_add_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : V → Bool}
    (hbip : ∀ u v : V, G.Adj u v → c u ≠ c v)
    {M S : Finset (Sym2 V)} (hS : IsForcingSet G M S)
    (hne : S ≠ M) :
    ∀ d : ℕ, (∀ v : V, d ≤ G.degree v) → d ≤ S.card + 1 := by
  intro d hd
  have hM := hS.1
  let Hverts : Finset V := Finset.univ \ satVerts S
  have hHne : Hverts.Nonempty := by
    have hlt : S.card < M.card := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hS.2.1, hne⟩)
    have hsat := card_satVerts hM hS.2.1
    have htot := pm_card_eq hM
    have hpos : 0 < Hverts.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
    exact Finset.card_pos.mp hpos
  -- Claim: some `z ∈ Hverts` has at most 1 neighbor in `Hverts`!
  have hex_deg1 : ∃ z ∈ Hverts, (Hverts.filter (fun w => G.Adj z w)).card ≤ 1 := by
    by_contra hall
    push Not at hall
    -- Every `v ∈ Hverts` has `mate hM v ∈ Hverts` AND another neighbor `next v ∈ Hverts \ {mate hM v}`!
    have hmate_H : ∀ v ∈ Hverts, mate hM v ∈ Hverts := by
      intro v hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hsat => ?_⟩
      rcases (Finset.mem_filter.mp hsat).2 with ⟨e, heS, hme⟩
      have heq : e = pmEdge hM v := by
        have h1 := pmEdge_eq_of_mem hM (hS.2.1 heS) hme
        have h2 : pmEdge hM (mate hM v) = pmEdge hM v := by
          rw [pmEdge_eq_pair, mate_mate, Sym2.eq_swap, ← pmEdge_eq_pair]
        exact h1.trans h2
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, e, heS, heq ▸ mem_pmEdge hM v⟩)
    have hnext_ex : ∀ v ∈ Hverts, ∃ w ∈ Hverts, G.Adj v w ∧ w ≠ mate hM v := by
      intro v hv
      have hge2 := hall v hv
      have hsub : {mate hM v} ⊂ Hverts.filter (fun w => G.Adj v w) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq => by
          have := congrArg Finset.card heq; simp at this; omega⟩
        intro x hx; rw [Finset.mem_singleton.mp hx]
        exact Finset.mem_filter.mpr ⟨hmate_H v hv, adj_mate hM v⟩
      obtain ⟨w, hw, hwne⟩ := Finset.exists_of_ssubset hsub
      rcases Finset.mem_filter.mp hw with ⟨hwH, hadj⟩
      exact ⟨w, hwH, hadj, by simpa using hwne⟩
    -- Build alternating walk `u_0, v_0 = mate u_0, u_1 ∈ N_H(v_0) \ {u_0}, ...` with all `c (u_k) = c (u_0)`!
    obtain ⟨u₀, hu₀⟩ := hHne
    let stepU : { u : V // u ∈ Hverts } → { u : V // u ∈ Hverts } := fun u =>
      let v := mate hM u.1
      have hv : v ∈ Hverts := hmate_H u.1 u.2
      ⟨Classical.choose (hnext_ex v hv), (Classical.choose_spec (hnext_ex v hv)).1⟩
    let uSeq : ℕ → { u : V // u ∈ Hverts } := fun k => stepU^[k] ⟨u₀, hu₀⟩
    have hu_adj : ∀ k : ℕ, G.Adj (mate hM (uSeq k).1) (uSeq (k + 1)).1 ∧
        (uSeq (k + 1)).1 ≠ (uSeq k).1 := by
      intro k
      have hspec := Classical.choose_spec (hnext_ex (mate hM (uSeq k).1) (hmate_H (uSeq k).1 (uSeq k).2))
      have heq : (uSeq (k + 1)).1 = Classical.choose (hnext_ex (mate hM (uSeq k).1) (hmate_H (uSeq k).1 (uSeq k).2)) := by
        dsimp only [uSeq]; rw [Function.iterate_succ_apply']
      rw [heq]
      exact ⟨hspec.2.1, by simpa [mate_mate] using hspec.2.2⟩
    have hu_col : ∀ k : ℕ, c (uSeq k).1 = c u₀ := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        have h1 : c (uSeq k).1 ≠ c (mate hM (uSeq k).1) := hbip _ _ (adj_mate hM _)
        have h2 : c (mate hM (uSeq k).1) ≠ c (uSeq (k + 1)).1 := hbip _ _ (hu_adj k).1
        rw [← ih]; cases hcu : c (uSeq k).1 <;> cases hcv : c (mate hM (uSeq k).1) <;>
          cases hcn : c (uSeq (k + 1)).1 <;> simp_all
    -- By pigeonhole, `uSeq` repeats; pick minimal `j` such that `∃ i < j, uSeq i = uSeq j`!
    have hrep : ∃ j : ℕ, ∃ i < j, uSeq i = uSeq j := by
      obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite uSeq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨b, a, hlt, hab⟩
      · exact ⟨a, b, hgt, hab.symm⟩
    set j₀ := Nat.find hrep
    obtain ⟨i₀, hi₀j₀, hu_eq⟩ := Nat.find_spec hrep
    have hinj_seg : ∀ a b : ℕ, i₀ ≤ a → a < j₀ → i₀ ≤ b → b < j₀ → uSeq a = uSeq b → a = b := by
      intro a b ha1 ha2 hb1 hb2 hab
      by_contra hne_ab
      rcases lt_or_gt_of_ne hne_ab with hlt | hgt
      · exact Nat.find_min hrep hb2 ⟨a, hlt, hab⟩
      · exact Nat.find_min hrep ha2 ⟨b, hgt, hab.symm⟩
    -- Build the switched perfect matching `M'`!
    let I := Finset.Ico i₀ j₀
    let cycOld : Finset (Sym2 V) := I.image (fun r => s((uSeq r).1, mate hM (uSeq r).1))
    let cycNew : Finset (Sym2 V) := I.image (fun r => s(mate hM (uSeq r).1, (uSeq (r + 1)).1))
    let M' := (M \ cycOld) ∪ cycNew
    have hcycOld_sub : cycOld ⊆ M := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
      exact pair_mate_mem hM _
    have hcycOld_disj_S : Disjoint cycOld S := by
      rw [Finset.disjoint_left]
      intro e heO heS
      rcases Finset.mem_image.mp heO with ⟨r, _, rfl⟩
      exact (Finset.mem_sdiff.mp (uSeq r).2).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s((uSeq r).1, mate hM (uSeq r).1), heS, Sym2.mem_mk_left _ _⟩)
    -- `M'` is a perfect matching of `G` containing `S` and `M' ≠ M`!
    have hS_sub_M' : S ⊆ M' := by
      intro e heS
      refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hS.2.1 heS, ?_⟩)
      exact Finset.disjoint_right.mp hcycOld_disj_S heS
    have hM'_ne : M' ≠ M := by
      intro heq
      have hnew_mem : s(mate hM (uSeq i₀).1, (uSeq (i₀ + 1)).1) ∈ M' :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i₀, Finset.mem_Ico.mpr ⟨le_refl i₀, hi₀j₀⟩, rfl⟩)
      rw [heq] at hnew_mem
      have hm := mate_eq_of_mem hM hnew_mem
      rw [mate_mate] at hm
      exact (hu_adj i₀).2 hm.symm
    -- Show `M'` is a perfect matching!
    have hu_ne_v : ∀ r s : ℕ, (uSeq r).1 ≠ mate hM (uSeq s).1 := by
      intro r s heq
      have h1 : c (uSeq r).1 = c (mate hM (uSeq s).1) := congrArg c heq
      rw [hu_col r, ← hu_col s] at h1
      exact hbip _ _ (adj_mate hM (uSeq s).1) h1
    have hM'_pm : IsPerfectMatching G M' := by
      refine ⟨fun e he => ?_, fun v => ?_⟩
      · rcases Finset.mem_union.mp he with he1 | he2
        · exact hM.1 e (Finset.mem_sdiff.mp he1).1
        · rcases Finset.mem_image.mp he2 with ⟨r, _, rfl⟩
          exact G.mem_edgeSet.mpr (hu_adj r).1
      · by_cases hvU : ∃ r ∈ I, (uSeq r).1 = v
        · rcases hvU with ⟨r, hrI, rfl⟩
          -- Preceding index `p ∈ I` with `uSeq (p + 1) = uSeq r`!
          have hp_ex : ∃ p ∈ I, (uSeq (p + 1)).1 = (uSeq r).1 := by
            rcases Finset.mem_Ico.mp hrI with ⟨hri, hrj⟩
            by_cases hreq : r = i₀
            · subst hreq
              refine ⟨j₀ - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
              rw [show j₀ - 1 + 1 = j₀ by omega, ← hu_eq]
            · exact ⟨r - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by rw [show r - 1 + 1 = r by omega]⟩
          rcases hp_ex with ⟨p, hpI, hp_eq⟩
          refine ⟨s(mate hM (uSeq p).1, (uSeq (p + 1)).1),
            ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hpI, rfl⟩),
              hp_eq ▸ Sym2.mem_mk_right _ _⟩, ?_⟩
          rintro e ⟨heM', hve⟩
          rcases Finset.mem_union.mp heM' with he1 | he2
          · exfalso
            have heM := (Finset.mem_sdiff.mp he1).1
            have heq := (pmEdge_eq_of_mem hM heM hve).trans (pmEdge_eq_pair hM (uSeq r).1)
            exact (Finset.mem_sdiff.mp he1).2 (heq ▸ Finset.mem_image.mpr ⟨r, hrI, rfl⟩)
          · rcases Finset.mem_image.mp he2 with ⟨q, hqI, rfl⟩
            rcases Sym2.mem_iff.mp hve with h1 | h2
            · exact False.elim (hu_ne_v r q h1)
            · have hq_eq_p : q = p := by
                rcases Finset.mem_Ico.mp hpI with ⟨hpi, hpj⟩
                rcases Finset.mem_Ico.mp hqI with ⟨hqi, hqj⟩
                have hu_pq : uSeq (q + 1) = uSeq (p + 1) := Subtype.ext (h2.symm.trans hp_eq.symm)
                by_cases hq1 : q + 1 < j₀
                · by_cases hp1 : p + 1 < j₀
                  · have := hinj_seg (q + 1) (p + 1) (by omega) hq1 (by omega) hp1 hu_pq; omega
                  · have hpeq : p + 1 = j₀ := by omega
                    rw [hpeq, ← hu_eq] at hu_pq
                    have := hinj_seg (q + 1) i₀ (by omega) hq1 (le_refl i₀) hi₀j₀ hu_pq; omega
                · have hqeq : q + 1 = j₀ := by omega
                  by_cases hp1 : p + 1 < j₀
                  · rw [hqeq, ← hu_eq] at hu_pq
                    have := hinj_seg i₀ (p + 1) (le_refl i₀) hi₀j₀ (by omega) hp1 hu_pq; omega
                  · omega
              rw [hq_eq_p]
        · by_cases hvV : ∃ r ∈ I, mate hM (uSeq r).1 = v
          · rcases hvV with ⟨r, hrI, rfl⟩
            refine ⟨s(mate hM (uSeq r).1, (uSeq (r + 1)).1),
              ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hrI, rfl⟩), Sym2.mem_mk_left _ _⟩, ?_⟩
            rintro e ⟨heM', hve⟩
            rcases Finset.mem_union.mp heM' with he1 | he2
            · exfalso
              have heM := (Finset.mem_sdiff.mp he1).1
              have heq : e = s((uSeq r).1, mate hM (uSeq r).1) := by
                have h1 := pmEdge_eq_of_mem hM heM hve
                have h2 := pmEdge_eq_of_mem hM (pair_mate_mem hM (uSeq r).1) (Sym2.mem_mk_right _ _)
                exact h1.trans h2.symm
              exact (Finset.mem_sdiff.mp he1).2 (heq ▸ Finset.mem_image.mpr ⟨r, hrI, rfl⟩)
            · rcases Finset.mem_image.mp he2 with ⟨q, hqI, rfl⟩
              rcases Sym2.mem_iff.mp hve with h1 | h2
              · have hqr : q = r := by
                  rcases Finset.mem_Ico.mp hrI with ⟨hri, hrj⟩
                  rcases Finset.mem_Ico.mp hqI with ⟨hqi, hqj⟩
                  exact hinj_seg q r hqi hqj hri hrj (Subtype.ext (mate_injective hM h1.symm))
                rw [hqr]
              · exact False.elim (hu_ne_v (q + 1) r h2.symm)
          · -- `v` is not on the cycle, so `pmEdge hM v ∈ M \ cycOld` is its unique edge in `M'`!
            have hv_notO : pmEdge hM v ∉ cycOld := by
              intro hO
              rcases Finset.mem_image.mp hO with ⟨r, hrI, heq⟩
              have hv_in : v ∈ s((uSeq r).1, mate hM (uSeq r).1) := heq ▸ mem_pmEdge hM v
              rcases Sym2.mem_iff.mp hv_in with rfl | rfl
              · exact hvU ⟨r, hrI, rfl⟩
              · exact hvV ⟨r, hrI, rfl⟩
            refine ⟨pmEdge hM v, ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨pmEdge_mem hM v, hv_notO⟩),
              mem_pmEdge hM v⟩, ?_⟩
            rintro e ⟨heM', hve⟩
            rcases Finset.mem_union.mp heM' with he1 | he2
            · exact pmEdge_eq_of_mem hM (Finset.mem_sdiff.mp he1).1 hve
            · rcases Finset.mem_image.mp he2 with ⟨q, hqI, rfl⟩
              rcases Sym2.mem_iff.mp hve with h1 | h2
              · exact False.elim (hvV ⟨q, hqI, h1.symm⟩)
              · exfalso
                rcases Finset.mem_Ico.mp hqI with ⟨hqi, hqj⟩
                by_cases hq1 : q + 1 < j₀
                · exact hvU ⟨q + 1, Finset.mem_Ico.mpr ⟨by omega, hq1⟩, h2.symm⟩
                · have hqeq : q + 1 = j₀ := by omega
                  rw [hqeq, ← hu_eq] at h2
                  exact hvU ⟨i₀, Finset.mem_Ico.mpr ⟨le_refl i₀, hi₀j₀⟩, h2.symm⟩
    exact hM'_ne (hS.2.2 M' hM'_pm hS_sub_M')
  -- Now use `z ∈ Hverts` with `(Hverts.filter (G.Adj z)).card ≤ 1`!
  rcases hex_deg1 with ⟨z, hzH, hz_deg⟩
  -- Split `G.neighborFinset z` into neighbors in `Hverts` (≤ 1) and neighbors in `satVerts S` (≤ `S.card` by bipartiteness!)
  have hS_nb_le : ((satVerts S).filter (fun w => G.Adj z w)).card ≤ S.card := by
    have hinj : Set.InjOn (pmEdge hM) (((satVerts S).filter (fun w => G.Adj z w)) : Set V) := by
      intro w₁ hw₁ w₂ hw₂ heq
      rcases Finset.mem_filter.mp hw₁ with ⟨_, hadj1⟩
      rcases Finset.mem_filter.mp hw₂ with ⟨_, hadj2⟩
      have hw₂_in : w₂ ∈ s(w₁, mate hM w₁) := by rw [← pmEdge_eq_pair, heq]; exact mem_pmEdge hM w₂
      rcases Sym2.mem_iff.mp hw₂_in with h1 | hmate
      · exact h1.symm
      · exfalso
        have hc1 : c z ≠ c w₁ := hbip z w₁ hadj1
        have hc2 : c z ≠ c w₂ := hbip z w₂ hadj2
        have hc12 : c w₁ ≠ c w₂ := by rw [hmate]; exact hbip w₁ (mate hM w₁) (adj_mate hM w₁)
        cases hz : c z <;> cases hw1 : c w₁ <;> cases hw2 : c w₂ <;> simp_all
    have hmaps : (((satVerts S).filter (fun w => G.Adj z w)).image (pmEdge hM)) ⊆ S := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2 with ⟨e', he'S, hwe'⟩
      rwa [← pmEdge_eq_of_mem hM (hS.2.1 he'S) hwe']
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hmaps
  have hcov : G.neighborFinset z ⊆
      (Hverts.filter (fun w => G.Adj z w)) ∪ ((satVerts S).filter (fun w => G.Adj z w)) := by
    intro w hw
    have hadj : G.Adj z w := (G.mem_neighborFinset z w).mp hw
    by_cases hwS : w ∈ satVerts S
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hwS, hadj⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwS⟩, hadj⟩)
  have hdz : d ≤ G.degree z := hd z
  rw [← G.card_neighborFinset_eq_degree] at hdz
  have hle := le_trans (Finset.card_le_card hcov) (Finset.card_union_le _ _)
  omega

/-- Corollary 2.2: a bipartite graph of order `2n` (`n ≥ 1`) with `F(G) ≥ n - 1` is `K_{n, n}`,
hence `f(G) = n - 1`. -/
private lemma cor2_2_bipartite_k1 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ)
    (hn : Fintype.card V = 2 * n) (hn1 : 1 ≤ n)
    (hbip : IsBipartite G) (hpm : ∃ M : Finset (Sym2 V), IsPerfectMatching G M)
    (hF : n - 1 ≤ maxForcingNumber G) :
    minForcingNumber G = n - 1 := by
  rcases hbip with ⟨c, hc⟩
  obtain ⟨M, hM, hFM⟩ := exists_pm_maxForcing hn hn1 hpm
  rw [← hFM] at hF
  -- Show `G.Adj u v` whenever `c u ≠ c v`!
  have hcomplete : ∀ u v : V, c u ≠ c v → G.Adj u v := by
    intro u v huv
    by_cases hvm : v = mate hM u
    · rw [hvm]; exact adj_mate hM u
    · let e₁ := pmEdge hM u
      let e₂ := pmEdge hM v
      have hne12 : e₁ ≠ e₂ := by
        intro heq
        have hv_in : v ∈ s(u, mate hM u) := by rw [← pmEdge_eq_pair, show pmEdge hM u = e₁ from rfl, heq]; exact mem_pmEdge hM v
        rcases Sym2.mem_iff.mp hv_in with h1 | h
        · exact huv (congrArg c h1.symm)
        · exact hvm h
      let T : Finset (Sym2 V) := {e₁, e₂}
      have hTM : T ⊆ M := Finset.insert_subset (pmEdge_mem hM u) (Finset.singleton_subset_iff.mpr (pmEdge_mem hM v))
      have hTcard : 1 + 1 ≤ T.card := by rw [Finset.card_pair hne12]
      obtain ⟨M', hM', hsub, hneM'⟩ := exists_alt_pm_of_forcing_ge hM hn hF hTM hTcard
      -- `mate hM' u` must be in `{mate hM u, v, mate hM v}`, and cannot be `mate hM v` (same color as `u`),
      -- and cannot be `mate hM u` (otherwise `M' = M`)!
      have hmu_eq : mate hM' u = v := by
        set z := mate hM' u
        have hz_sat : z ∈ satVerts T := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, pmEdge hM z, ?_, mem_pmEdge hM z⟩
          by_contra hnotT
          have hmem' : pmEdge hM z ∈ M' := hsub (Finset.mem_sdiff.mpr ⟨pmEdge_mem hM z, hnotT⟩)
          have heq1 := pmEdge_eq_of_mem hM' hmem' (mem_pmEdge hM z)
          have heq2 := pmEdge_eq_of_mem hM' (pair_mate_mem hM' u) (Sym2.mem_mk_right u z)
          have hu_in : u ∈ pmEdge hM z := (heq1.trans heq2.symm) ▸ Sym2.mem_mk_left u z
          have heq_u := pmEdge_eq_of_mem hM (pmEdge_mem hM z) hu_in
          exact hnotT (heq_u ▸ Finset.mem_insert_self e₁ {e₂})
        rcases (Finset.mem_filter.mp hz_sat).2 with ⟨e, heT, hze⟩
        rcases Finset.mem_insert.mp heT with rfl | he2
        · -- `z ∈ e₁ = s(u, mate hM u)`
          dsimp only [e₁] at hze
          rw [pmEdge_eq_pair] at hze
          rcases Sym2.mem_iff.mp hze with hzu | hzm
          · exact False.elim (mate_ne hM' u hzu)
          · -- If `mate hM' u = mate hM u`, then `e₁ ∈ M'`, forcing `e₂ ∈ M'`, hence `M' = M`!
            exfalso
            have he1_M' : e₁ ∈ M' := by dsimp only [e₁]; rw [pmEdge_eq_pair, ← hzm]; exact pair_mate_mem hM' u
            have hsub_er : M.erase e₂ ⊆ M' := by
              intro e' he'
              by_cases h1 : e' = e₁
              · rw [h1]; exact he1_M'
              · exact hsub (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase he', by simp [T, h1, Finset.ne_of_mem_erase he']⟩)
            have hmv_eq : mate hM' v = mate hM v := by
              set y := mate hM' v
              by_contra hy_ne
              have hy_er : pmEdge hM y ∈ M.erase e₂ := by
                refine Finset.mem_erase.mpr ⟨fun heq => ?_, pmEdge_mem hM y⟩
                have hy_in : y ∈ s(v, mate hM v) := by rw [← pmEdge_eq_pair, show pmEdge hM v = e₂ from rfl, ← heq]; exact mem_pmEdge hM y
                rcases Sym2.mem_iff.mp hy_in with hy1 | hy2
                · exact mate_ne hM' v hy1
                · exact hy_ne hy2
              have h1 := pmEdge_eq_of_mem hM' (hsub_er hy_er) (mem_pmEdge hM y)
              have h2 := pmEdge_eq_of_mem hM' (pair_mate_mem hM' v) (Sym2.mem_mk_right v y)
              have hv_in : v ∈ pmEdge hM y := (h1.trans h2.symm) ▸ Sym2.mem_mk_left v y
              exact (Finset.ne_of_mem_erase hy_er) (pmEdge_eq_of_mem hM (pmEdge_mem hM y) hv_in)
            have he2_M' : e₂ ∈ M' := by dsimp only [e₂]; rw [pmEdge_eq_pair, ← hmv_eq]; exact pair_mate_mem hM' v
            have hMsub : M ⊆ M' := fun e' he' => if h : e' = e₂ then h ▸ he2_M' else hsub_er (Finset.mem_erase.mpr ⟨h, he'⟩)
            have h1 := pm_card_eq hM; have h2 := pm_card_eq hM'
            exact hneM' (Finset.eq_of_subset_of_card_le hMsub (by omega)).symm
        · -- `z ∈ e₂ = s(v, mate hM v)`
          rw [Finset.mem_singleton.mp he2] at hze
          dsimp only [e₂] at hze
          rw [pmEdge_eq_pair] at hze
          rcases Sym2.mem_iff.mp hze with hzv | hzmv
          · exact hzv
          · exfalso
            have hc1 : c u ≠ c z := hc u z (adj_mate hM' u)
            have hc2 : c v ≠ c (mate hM v) := hc v (mate hM v) (adj_mate hM v)
            rw [hzmv] at hc1
            cases hcu : c u <;> cases hcv : c v <;> cases hcm : c (mate hM v) <;> simp_all
      rw [← hmu_eq]; exact adj_mate hM' u
  -- Now every vertex has degree `n`, so by Lemma 5.4 every perfect matching has `f(G, M') ≥ n - 1`!
  obtain ⟨M₀, hM₀, hFM₀⟩ := exists_pm_minForcing hpm
  rw [← hFM₀]
  refine le_antisymm (forcingNumber_le_pred hM₀ hn hn1) ?_
  obtain ⟨S, hS, hScard⟩ := forcingNumber_spec hM₀
  rw [← hScard]
  by_cases hSM : S = M₀
  · have := pm_card_eq hM₀; rw [hSM]; omega
  · have hdeg_n : ∀ v : V, n ≤ G.degree v := by
      intro v
      have hcard_opp : (Finset.univ.filter (fun u : V => c u ≠ c v)).card = n := by
        have hbij : (Finset.univ.filter (fun u : V => c u = c v)).card =
            (Finset.univ.filter (fun u : V => c u ≠ c v)).card := by
          refine Finset.card_bij (fun u _ => mate hM u) ?_ ?_ ?_
          · intro u hu
            have hcu : c u = c v := (Finset.mem_filter.mp hu).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [← hcu]; exact (hc u (mate hM u) (adj_mate hM u)).symm
          · intro u₁ _ u₂ _ heq; exact mate_injective hM heq
          · intro w hw
            have hcw : c w ≠ c v := (Finset.mem_filter.mp hw).2
            refine ⟨mate hM w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mate_mate hM w⟩
            have hcm : c w ≠ c (mate hM w) := hc w (mate hM w) (adj_mate hM w)
            cases h1 : c w <;> cases h2 : c v <;> cases h3 : c (mate hM w) <;> simp_all
        have hsum : (Finset.univ.filter (fun u : V => c u = c v)).card +
            (Finset.univ.filter (fun u : V => c u ≠ c v)).card = Fintype.card V := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext u; by_cases h : c u = c v <;> simp [h]
          · rw [Finset.disjoint_left]; intro u h1 h2
            exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
        omega
      have hsub : Finset.univ.filter (fun u : V => c u ≠ c v) ⊆ G.neighborFinset v := by
        intro u hu
        exact (G.mem_neighborFinset v u).mpr (hcomplete v u (Finset.mem_filter.mp hu).2.symm)
      rw [← G.card_neighborFinset_eq_degree, ← hcard_opp]
      exact Finset.card_le_card hsub
    have := min_deg_le_forcing_add_one hc hS hSM n hdeg_n
    omega

/-- Switching a perfect matching `M` along a bipartite `M`-alternating cycle disjoint from `S`
contradicts `IsForcingSet G M S`. -/
private lemma alt_cycle_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {c : V → Bool}
    (hbip : ∀ u v : V, G.Adj u v → c u ≠ c v)
    {M S : Finset (Sym2 V)} (hS : IsForcingSet G M S)
    (m : ℕ) (hm : 2 ≤ m) (u : Fin m → V)
    (hcol : ∀ i : Fin m, c (u i) = c (u ⟨0, by omega⟩))
    (hH : ∀ i : Fin m, u i ∉ satVerts S)
    (hinj : Function.Injective u)
    (hadj : ∀ i : Fin m, G.Adj (mate hS.1 (u i)) (u ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    False := by
  have hM := hS.1
  let nxt : Fin m → Fin m := fun i => ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  let prv : Fin m → Fin m := fun i => ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  have hnxt_prv : ∀ i : Fin m, nxt (prv i) = i := by
    intro i; apply Fin.ext; dsimp only [nxt, prv]
    by_cases hi0 : i.1 = 0
    · rw [hi0]; simp [Nat.mod_eq_of_lt (show m - 1 < m by omega), show m - 1 + 1 = m by omega]
    · have h1 : (i.1 + m - 1) % m = i.1 - 1 := by
        have hlt : i.1 - 1 < m := by omega
        have heq : i.1 + m - 1 = (i.1 - 1) + m := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      rw [h1, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.2]
  have hprv_nxt : ∀ i : Fin m, prv (nxt i) = i := by
    intro i; apply Fin.ext; dsimp only [nxt, prv]
    by_cases him : i.1 + 1 = m
    · rw [him, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (show m - 1 < m by omega)]; omega
    · have hlt : i.1 + 1 < m := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have heq : i.1 + 1 + m - 1 = i.1 + m := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  have hnxt_inj : Function.Injective nxt := Function.LeftInverse.injective hprv_nxt
  have hu_ne_v : ∀ i j : Fin m, u i ≠ mate hM (u j) := by
    intro i j heq
    have h1 : c (u i) = c (mate hM (u j)) := congrArg c heq
    rw [hcol i, ← hcol j] at h1
    exact hbip _ _ (adj_mate hM (u j)) h1
  let cycOld : Finset (Sym2 V) := Finset.univ.image (fun i : Fin m => s(u i, mate hM (u i)))
  let cycNew : Finset (Sym2 V) := Finset.univ.image (fun i : Fin m => s(mate hM (u i), u (nxt i)))
  let M' := (M \ cycOld) ∪ cycNew
  have hS_sub : S ⊆ M' := by
    intro e heS
    refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hS.2.1 heS, fun hO => ?_⟩)
    rcases Finset.mem_image.mp hO with ⟨i, _, rfl⟩
    exact hH i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s(u i, mate hM (u i)), heS, Sym2.mem_mk_left _ _⟩)
  have hM'_ne : M' ≠ M := by
    intro heq
    let i0 : Fin m := ⟨0, by omega⟩
    have hmem : s(mate hM (u i0), u (nxt i0)) ∈ M' :=
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i0, Finset.mem_univ _, rfl⟩)
    rw [heq] at hmem
    have hm_eq := mate_eq_of_mem hM hmem
    rw [mate_mate] at hm_eq
    have hi_eq : nxt i0 = i0 := hinj hm_eq.symm
    have h01 : (0 + 1) % m = 0 := congrArg Fin.val hi_eq
    rw [Nat.mod_eq_of_lt (by omega : 1 < m)] at h01
    omega
  have hM'_pm : IsPerfectMatching G M' := by
    refine ⟨fun e he => ?_, fun v => ?_⟩
    · rcases Finset.mem_union.mp he with he1 | he2
      · exact hM.1 e (Finset.mem_sdiff.mp he1).1
      · rcases Finset.mem_image.mp he2 with ⟨i, _, rfl⟩
        exact G.mem_edgeSet.mpr (hadj i)
    · by_cases hvU : ∃ i : Fin m, u i = v
      · rcases hvU with ⟨i, rfl⟩
        refine ⟨s(mate hM (u (prv i)), u (nxt (prv i))),
          ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨prv i, Finset.mem_univ _, rfl⟩),
            by rw [hnxt_prv]; exact Sym2.mem_mk_right _ _⟩, ?_⟩
        rintro e ⟨heM', hve⟩
        rcases Finset.mem_union.mp heM' with he1 | he2
        · exfalso
          have heq := (pmEdge_eq_of_mem hM (Finset.mem_sdiff.mp he1).1 hve).trans (pmEdge_eq_pair hM (u i))
          exact (Finset.mem_sdiff.mp he1).2 (heq ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        · rcases Finset.mem_image.mp he2 with ⟨j, _, rfl⟩
          rcases Sym2.mem_iff.mp hve with h1 | h2
          · exact False.elim (hu_ne_v i j h1)
          · have hj : j = prv i := hnxt_inj (hinj (h2.symm.trans (congrArg u (hnxt_prv i).symm)))
            rw [hj]
      · by_cases hvV : ∃ i : Fin m, mate hM (u i) = v
        · rcases hvV with ⟨i, rfl⟩
          refine ⟨s(mate hM (u i), u (nxt i)),
            ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩),
              Sym2.mem_mk_left _ _⟩, ?_⟩
          rintro e ⟨heM', hve⟩
          rcases Finset.mem_union.mp heM' with he1 | he2
          · exfalso
            have h1 := pmEdge_eq_of_mem hM (Finset.mem_sdiff.mp he1).1 hve
            have h2 := pmEdge_eq_of_mem hM (pair_mate_mem hM (u i)) (Sym2.mem_mk_right _ _)
            exact (Finset.mem_sdiff.mp he1).2 ((h1.trans h2.symm) ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
          · rcases Finset.mem_image.mp he2 with ⟨j, _, rfl⟩
            rcases Sym2.mem_iff.mp hve with h1 | h2
            · have hj : j = i := hinj (mate_injective hM h1.symm)
              rw [hj]
            · exact False.elim (hu_ne_v (nxt j) i h2.symm)
        · have hv_notO : pmEdge hM v ∉ cycOld := by
            intro hO
            rcases Finset.mem_image.mp hO with ⟨i, _, heq⟩
            rcases Sym2.mem_iff.mp (heq ▸ mem_pmEdge hM v) with rfl | rfl
            · exact hvU ⟨i, rfl⟩
            · exact hvV ⟨i, rfl⟩
          refine ⟨pmEdge hM v, ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨pmEdge_mem hM v, hv_notO⟩),
            mem_pmEdge hM v⟩, ?_⟩
          rintro e ⟨heM', hve⟩
          rcases Finset.mem_union.mp heM' with he1 | he2
          · exact pmEdge_eq_of_mem hM (Finset.mem_sdiff.mp he1).1 hve
          · rcases Finset.mem_image.mp he2 with ⟨j, _, rfl⟩
            rcases Sym2.mem_iff.mp hve with h1 | h2
            · exact False.elim (hvV ⟨j, h1.symm⟩)
            · exact False.elim (hvU ⟨nxt j, h2.symm⟩)
  exact hM'_ne (hS.2.2 M' hM'_pm hS_sub)

/-- Theorem 5.1 (Liu–Diwan–Zhang): if `G` is a bipartite graph of order `2n` (`n ≥ 2`) with a
perfect matching and `F(G) = n - 2`, then `f(G) ≥ ⌈n / 2⌉ - 1`, i.e. `n ≤ 2 * (f(G) + 1)`. -/
private lemma thm5_1_bipartite_k2 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ)
    (hn : Fintype.card V = 2 * n) (hn2 : 2 ≤ n)
    (hbip : IsBipartite G) (hpm : ∃ M : Finset (Sym2 V), IsPerfectMatching G M)
    (hF : maxForcingNumber G = n - 2) :
    n ≤ 2 * (minForcingNumber G + 1) := by
  rcases hbip with ⟨c, hc⟩
  have hn1 : 1 ≤ n := by omega
  obtain ⟨Ms, hMs, hFMs⟩ := exists_pm_maxForcing hn hn1 hpm
  have hFMs_eq : forcingNumber G Ms = n - 2 := hFMs.trans hF
  have hVne : (Finset.univ : Finset V).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₁, _, hv₁_min⟩ := Finset.exists_min_image Finset.univ (fun v : V => G.degree v) hVne
  set δ := G.degree v₁
  let col₁ := c v₁
  let U : Finset V := Finset.univ.filter (fun u => c u = col₁)
  let W : Finset V := Finset.univ.filter (fun w => c w ≠ col₁)
  have hUcard : U.card = n := by
    have hbij : U.card = W.card := by
      refine Finset.card_bij (fun u _ => mate hMs u) ?_ ?_ ?_
      · intro u hu
        have hcu : c u = col₁ := (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hcu]; exact (hc u (mate hMs u) (adj_mate hMs u)).symm
      · intro u₁ _ u₂ _ heq; exact mate_injective hMs heq
      · intro w hw
        have hcw : c w ≠ col₁ := (Finset.mem_filter.mp hw).2
        refine ⟨mate hMs w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mate_mate hMs w⟩
        have hcm : c w ≠ c (mate hMs w) := hc w (mate hMs w) (adj_mate hMs w)
        dsimp only [col₁] at *
        cases h1 : c w <;> cases h2 : c v₁ <;> cases h3 : c (mate hMs w) <;> simp_all
    have hsum : U.card + W.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext u; by_cases h : c u = col₁ <;> simp [U, W, h]
      · rw [Finset.disjoint_left]; intro u h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    omega
  let W₁ : Finset V := G.neighborFinset v₁
  let U₁ : Finset V := W₁.image (mate hMs)
  let U₂ : Finset V := U \ U₁
  let W₂ : Finset V := W \ W₁
  have hW₁_sub : W₁ ⊆ W := by
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hc v₁ w ((G.mem_neighborFinset v₁ w).mp hw)).symm⟩
  have hU₁_sub : U₁ ⊆ U := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨w, hwW₁, rfl⟩
    have hcw : c w ≠ col₁ := (Finset.mem_filter.mp (hW₁_sub hwW₁)).2
    have hcm : c w ≠ c (mate hMs w) := hc w (mate hMs w) (adj_mate hMs w)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      dsimp only [col₁] at *; cases h1 : c w <;> cases h2 : c v₁ <;> cases h3 : c (mate hMs w) <;> simp_all⟩
  have hU₁_card : U₁.card = δ := by
    rw [Finset.card_image_of_injective _ (mate_injective hMs), G.card_neighborFinset_eq_degree]
  have hv₁_in_U₁ : v₁ ∈ U₁ := by
    refine Finset.mem_image.mpr ⟨mate hMs v₁, (G.mem_neighborFinset v₁ _).mpr (adj_mate hMs v₁), mate_mate hMs v₁⟩
  -- Claim 1: `G₂ = (U₂, W₂)` is complete bipartite!
  have hG2_complete : ∀ u ∈ U₂, ∀ w ∈ W₂, G.Adj u w := by
    intro u huU₂ w hwW₂
    by_cases hwm : w = mate hMs u
    · rw [hwm]; exact adj_mate hMs u
    · have huU : u ∈ U := (Finset.mem_sdiff.mp huU₂).1
      have hu_not1 : u ∉ U₁ := (Finset.mem_sdiff.mp huU₂).2
      have hwW : w ∈ W := (Finset.mem_sdiff.mp hwW₂).1
      have hw_not1 : w ∉ W₁ := (Finset.mem_sdiff.mp hwW₂).2
      have hcu : c u = col₁ := (Finset.mem_filter.mp huU).2
      have hcw : c w ≠ col₁ := (Finset.mem_filter.mp hwW).2
      have hne_u_v1 : u ≠ v₁ := fun h => hu_not1 (h ▸ hv₁_in_U₁)
      have hne_w_mv1 : w ≠ mate hMs v₁ := fun h => hw_not1 (h ▸ (G.mem_neighborFinset v₁ _).mpr (adj_mate hMs v₁))
      let e₀ := pmEdge hMs v₁
      let e₁ := pmEdge hMs u
      let e₂ := pmEdge hMs w
      have hne01 : e₀ ≠ e₁ := by
        intro heq
        have hu_in : u ∈ s(v₁, mate hMs v₁) := by rw [← pmEdge_eq_pair, show pmEdge hMs v₁ = e₀ from rfl, heq]; exact mem_pmEdge hMs u
        rcases Sym2.mem_iff.mp hu_in with h1 | h
        · exact hne_u_v1 h1
        · exact hc v₁ (mate hMs v₁) (adj_mate hMs v₁) (h ▸ hcu.symm)
      have hne02 : e₀ ≠ e₂ := by
        intro heq
        have hw_in : w ∈ s(v₁, mate hMs v₁) := by rw [← pmEdge_eq_pair, show pmEdge hMs v₁ = e₀ from rfl, heq]; exact mem_pmEdge hMs w
        rcases Sym2.mem_iff.mp hw_in with h1 | h
        · exact hcw (h1 ▸ rfl)
        · exact hne_w_mv1 h
      have hne12 : e₁ ≠ e₂ := by
        intro heq
        have hw_in : w ∈ s(u, mate hMs u) := by rw [← pmEdge_eq_pair, show pmEdge hMs u = e₁ from rfl, heq]; exact mem_pmEdge hMs w
        rcases Sym2.mem_iff.mp hw_in with h1 | h
        · exact hcw (h1 ▸ hcu)
        · exact hwm h
      let T : Finset (Sym2 V) := {e₀, e₁, e₂}
      have hTM : T ⊆ Ms := by
        intro e he; simp only [T, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> exact pmEdge_mem hMs _
      have hTcard : 2 + 1 ≤ T.card := by
        rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]
      obtain ⟨M', hM', hsub, hneM'⟩ := exists_alt_pm_of_forcing_ge hMs hn (by omega) hTM hTcard
      -- Show `e₀ ∈ M'` because `v₁` has no neighbor in `e₁` or `e₂`!
      have he0_M' : e₀ ∈ M' := by
        set z := mate hM' v₁
        have hzW₁ : z ∈ W₁ := (G.mem_neighborFinset v₁ z).mpr (adj_mate hM' v₁)
        have hzm : z = mate hMs v₁ := by
          have hz_sat : z ∈ satVerts T := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, pmEdge hMs z, ?_, mem_pmEdge hMs z⟩
            by_contra hnotT
            have hmem' : pmEdge hMs z ∈ M' := hsub (Finset.mem_sdiff.mpr ⟨pmEdge_mem hMs z, hnotT⟩)
            have h1 := pmEdge_eq_of_mem hM' hmem' (mem_pmEdge hMs z)
            have h2 := pmEdge_eq_of_mem hM' (pair_mate_mem hM' v₁) (Sym2.mem_mk_right v₁ z)
            have hv1_in : v₁ ∈ pmEdge hMs z := (h1.trans h2.symm) ▸ Sym2.mem_mk_left v₁ z
            exact hnotT ((pmEdge_eq_of_mem hMs (pmEdge_mem hMs z) hv1_in) ▸ Finset.mem_insert_self e₀ _)
          rcases (Finset.mem_filter.mp hz_sat).2 with ⟨e, heT, hze⟩
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at heT
          rcases heT with rfl | rfl | rfl
          · dsimp only [e₀] at hze; rw [pmEdge_eq_pair] at hze
            rcases Sym2.mem_iff.mp hze with hz1 | hz2
            · exact False.elim (mate_ne hM' v₁ hz1)
            · exact hz2
          · exfalso; dsimp only [e₁] at hze; rw [pmEdge_eq_pair] at hze
            rcases Sym2.mem_iff.mp hze with hz1 | hz2
            · exact hc v₁ u (hz1 ▸ adj_mate hM' v₁) hcu.symm
            · exact hu_not1 (Finset.mem_image.mpr ⟨mate hMs u, hz2 ▸ hzW₁, mate_mate hMs u⟩)
          · exfalso; dsimp only [e₂] at hze; rw [pmEdge_eq_pair] at hze
            rcases Sym2.mem_iff.mp hze with hz1 | hz2
            · exact hw_not1 (hz1 ▸ hzW₁)
            · have h1 : c v₁ ≠ c (mate hMs w) := hc v₁ _ (hz2 ▸ adj_mate hM' v₁)
              have h2 : c w ≠ c (mate hMs w) := hc w _ (adj_mate hMs w)
              dsimp only [col₁] at hcw
              cases hcv1 : c v₁ <;> cases hcw' : c w <;> cases hcmw : c (mate hMs w) <;> simp_all
        dsimp only [e₀]; rw [pmEdge_eq_pair, ← hzm]; exact pair_mate_mem hM' v₁
      -- Now `M'` agrees with `Ms` on `Ms \ {e₁, e₂}` and `M' ≠ Ms`, so `mate hM' u = w`!
      have hsub12 : Ms \ {e₁, e₂} ⊆ M' := by
        intro e he
        rcases Finset.mem_sdiff.mp he with ⟨heMs, hnot12⟩
        by_cases he0 : e = e₀
        · rw [he0]; exact he0_M'
        · exact hsub (Finset.mem_sdiff.mpr ⟨heMs, by simp [T, he0]; simpa using hnot12⟩)
      have hmu_eq : mate hM' u = w := by
        set z := mate hM' u
        have hz_sat : z ∈ satVerts ({e₁, e₂} : Finset (Sym2 V)) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, pmEdge hMs z, ?_, mem_pmEdge hMs z⟩
          by_contra hnot12
          have hmem' : pmEdge hMs z ∈ M' := hsub12 (Finset.mem_sdiff.mpr ⟨pmEdge_mem hMs z, hnot12⟩)
          have h1 := pmEdge_eq_of_mem hM' hmem' (mem_pmEdge hMs z)
          have h2 := pmEdge_eq_of_mem hM' (pair_mate_mem hM' u) (Sym2.mem_mk_right u z)
          have hu_in : u ∈ pmEdge hMs z := (h1.trans h2.symm) ▸ Sym2.mem_mk_left u z
          exact hnot12 ((pmEdge_eq_of_mem hMs (pmEdge_mem hMs z) hu_in) ▸ Finset.mem_insert_self e₁ _)
        rcases (Finset.mem_filter.mp hz_sat).2 with ⟨e, he12, hze⟩
        rcases Finset.mem_insert.mp he12 with rfl | he2
        · dsimp only [e₁] at hze; rw [pmEdge_eq_pair] at hze
          rcases Sym2.mem_iff.mp hze with hzu | hzm
          · exact False.elim (mate_ne hM' u hzu)
          · exfalso
            have he1_M' : e₁ ∈ M' := by dsimp only [e₁]; rw [pmEdge_eq_pair, ← hzm]; exact pair_mate_mem hM' u
            have hsub_er : Ms.erase e₂ ⊆ M' := by
              intro e' he'
              by_cases h1 : e' = e₁
              · rw [h1]; exact he1_M'
              · exact hsub12 (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase he', by simp [h1, Finset.ne_of_mem_erase he']⟩)
            have hmw : mate hM' w = mate hMs w := by
              set y := mate hM' w
              by_contra hy_ne
              have hy_er : pmEdge hMs y ∈ Ms.erase e₂ := by
                refine Finset.mem_erase.mpr ⟨fun heq => ?_, pmEdge_mem hMs y⟩
                have hy_in : y ∈ s(w, mate hMs w) := by rw [← pmEdge_eq_pair, show pmEdge hMs w = e₂ from rfl, ← heq]; exact mem_pmEdge hMs y
                rcases Sym2.mem_iff.mp hy_in with hy1 | hy2
                · exact mate_ne hM' w hy1
                · exact hy_ne hy2
              have h1 := pmEdge_eq_of_mem hM' (hsub_er hy_er) (mem_pmEdge hMs y)
              have h2 := pmEdge_eq_of_mem hM' (pair_mate_mem hM' w) (Sym2.mem_mk_right w y)
              have hw_in : w ∈ pmEdge hMs y := (h1.trans h2.symm) ▸ Sym2.mem_mk_left w y
              exact (Finset.ne_of_mem_erase hy_er) (pmEdge_eq_of_mem hMs (pmEdge_mem hMs y) hw_in)
            have he2_M' : e₂ ∈ M' := by dsimp only [e₂]; rw [pmEdge_eq_pair, ← hmw]; exact pair_mate_mem hM' w
            have hMsub : Ms ⊆ M' := fun e' he' => if h : e' = e₂ then h ▸ he2_M' else hsub_er (Finset.mem_erase.mpr ⟨h, he'⟩)
            have h1 := pm_card_eq hMs; have h2 := pm_card_eq hM'
            exact hneM' (Finset.eq_of_subset_of_card_le hMsub (by omega)).symm
        · rw [Finset.mem_singleton.mp he2] at hze
          dsimp only [e₂] at hze
          rw [pmEdge_eq_pair] at hze
          rcases Sym2.mem_iff.mp hze with hzw | hzmw
          · exact hzw
          · exfalso
            have h1 : c u ≠ c z := hc u z (adj_mate hM' u)
            have h2 : c w ≠ c (mate hMs w) := hc w _ (adj_mate hMs w)
            rw [hzmw] at h1
            have huv : c u ≠ c w := hcu ▸ hcw.symm
            cases hcu' : c u <;> cases hcw' : c w <;> cases hcmw : c (mate hMs w) <;> simp_all
      rw [← hmu_eq]; exact adj_mate hM' u
  -- Now bound `n ≤ 2 * (minForcingNumber G + 1)`!
  obtain ⟨M₀, hM₀, hFM₀⟩ := exists_pm_minForcing hpm
  rw [← hFM₀]
  obtain ⟨S, hS, hScard⟩ := forcingNumber_spec hM₀
  rw [← hScard]
  by_cases hSM : S = M₀
  · have := pm_card_eq hM₀; rw [hSM]; omega
  · have hδ_le : δ ≤ S.card + 1 := min_deg_le_forcing_add_one hc hS hSM δ (fun v => hv₁_min v (Finset.mem_univ v))
    let Hverts : Finset V := Finset.univ \ satVerts S
    let HU : Finset V := U ∩ Hverts
    have hHU_card : HU.card = n - S.card := by
      have hSU_card : (U ∩ satVerts S).card = S.card := by
        have hinj : Set.InjOn (pmEdge hM₀) (((U ∩ satVerts S : Finset V) : Set V)) := by
          intro u₁ hu₁ u₂ hu₂ heq
          have hu₁' : u₁ ∈ U ∩ satVerts S := Finset.mem_coe.mp hu₁
          have hu₂' : u₂ ∈ U ∩ satVerts S := Finset.mem_coe.mp hu₂
          have h1 : c u₁ = col₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hu₁').1).2
          have h2 : c u₂ = col₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hu₂').1).2
          have hu₂_in : u₂ ∈ s(u₁, mate hM₀ u₁) := by rw [← pmEdge_eq_pair, heq]; exact mem_pmEdge hM₀ u₂
          rcases Sym2.mem_iff.mp hu₂_in with h12 | hmate
          · exact h12.symm
          · exfalso; exact hc u₁ (mate hM₀ u₁) (adj_mate hM₀ u₁) (h1.trans (hmate ▸ h2).symm)
        have himg : (U ∩ satVerts S).image (pmEdge hM₀) = S := by
          ext e; constructor
          · intro he
            rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
            rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2 with ⟨e', he'S, hue'⟩
            rwa [← pmEdge_eq_of_mem hM₀ (hS.2.1 he'S) hue']
          · intro heS
            rcases e with ⟨a, b⟩
            have hab : c a ≠ c b := hc a b (G.mem_edgeSet.mp (hM₀.1 _ (hS.2.1 heS)))
            by_cases ha : c a = col₁
            · refine Finset.mem_image.mpr ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ a, s(a, b), heS, Sym2.mem_mk_left a b⟩⟩,
                (pmEdge_eq_of_mem hM₀ (hS.2.1 heS) (Sym2.mem_mk_left a b)).symm⟩
            · have hb : c b = col₁ := by
                dsimp only [col₁] at *
                cases hca : c a <;> cases hcb : c b <;> cases hcv1 : c v₁ <;> simp_all
              refine Finset.mem_image.mpr ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ b, s(a, b), heS, Sym2.mem_mk_right a b⟩⟩,
                (pmEdge_eq_of_mem hM₀ (hS.2.1 heS) (Sym2.mem_mk_right a b)).symm⟩
        rw [← Finset.card_image_of_injOn hinj, himg]
      have hsplit : HU.card + (U ∩ satVerts S).card = U.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext u; simp only [HU, Hverts, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
          tauto
        · rw [Finset.disjoint_left]; intro u h1 h2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h2).2
      omega
    -- Partition `HU` into 4 sets according to `(u ∈ U₁/U₂, mate hM₀ u ∈ W₁/W₂)`
    let HU_11 := HU.filter (fun u => u ∈ U₁ ∧ mate hM₀ u ∈ W₁)
    let HU_21 := HU.filter (fun u => u ∈ U₂ ∧ mate hM₀ u ∈ W₁)
    let HU_12 := HU.filter (fun u => u ∈ U₁ ∧ mate hM₀ u ∈ W₂)
    let HU_22 := HU.filter (fun u => u ∈ U₂ ∧ mate hM₀ u ∈ W₂)
    have hHU_part : HU.card = HU_11.card + HU_21.card + HU_12.card + HU_22.card := by
      have hmateW : ∀ u ∈ HU, mate hM₀ u ∈ W := by
        intro u hu
        have hcu : c u = col₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu ▸ (hc u (mate hM₀ u) (adj_mate hM₀ u)).symm⟩
      have hU_disj : Disjoint U₁ U₂ := Finset.disjoint_sdiff
      have hW_disj : Disjoint W₁ W₂ := Finset.disjoint_sdiff
      have h12 : (HU_11 ∪ HU_21).card = HU_11.card + HU_21.card := Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]; intro u h1 h2
        exact Finset.disjoint_left.mp hU_disj (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1)
      have h34 : (HU_12 ∪ HU_22).card = HU_12.card + HU_22.card := Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]; intro u h1 h2
        exact Finset.disjoint_left.mp hU_disj (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1)
      have hall : HU = (HU_11 ∪ HU_21) ∪ (HU_12 ∪ HU_22) := by
        ext u; constructor
        · intro hu
          have huU : u ∈ U := (Finset.mem_inter.mp hu).1
          have hwW : mate hM₀ u ∈ W := hmateW u hu
          by_cases hu1 : u ∈ U₁ <;> by_cases hw1 : mate hM₀ u ∈ W₁
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hu1, hw1⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hu1, Finset.mem_sdiff.mpr ⟨hwW, hw1⟩⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, Finset.mem_sdiff.mpr ⟨huU, hu1⟩, hw1⟩))
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, Finset.mem_sdiff.mpr ⟨huU, hu1⟩, Finset.mem_sdiff.mpr ⟨hwW, hw1⟩⟩))
        · intro hu
          rcases Finset.mem_union.mp hu with h | h <;> rcases Finset.mem_union.mp h with h | h <;>
            exact (Finset.mem_filter.mp h).1
      have hdisj_all : Disjoint (HU_11 ∪ HU_21) (HU_12 ∪ HU_22) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        have hw1 : mate hM₀ u ∈ W₁ := by
          rcases Finset.mem_union.mp h1 with h | h <;> exact (Finset.mem_filter.mp h).2.2
        have hw2 : mate hM₀ u ∈ W₂ := by
          rcases Finset.mem_union.mp h2 with h | h <;> exact (Finset.mem_filter.mp h).2.2
        exact Finset.disjoint_left.mp hW_disj hw1 hw2
      rw [hall, Finset.card_union_of_disjoint hdisj_all, h12, h34]; omega
    -- Subclaim 2a: `HU_22.card ≤ 1`!
    have h22_le : HU_22.card ≤ 1 := by
      by_contra hgt
      have hlt : 1 < HU_22.card := by omega
      obtain ⟨u₁, hu₁, u₂, hu₂, hne12⟩ := Finset.one_lt_card.mp hlt
      rcases Finset.mem_filter.mp hu₁ with ⟨hu₁H, hu₁U₂, hw₁W₂⟩
      rcases Finset.mem_filter.mp hu₂ with ⟨hu₂H, hu₂U₂, hw₂W₂⟩
      let seq : Fin 2 → V := fun i => if i.1 = 0 then u₁ else u₂
      exact alt_cycle_contradiction hc hS 2 (le_refl 2) seq
        (fun i => by
          fin_cases i
          · rfl
          · have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu₁H).1).2
            have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu₂H).1).2
            exact h2.trans h1.symm)
        (fun i => by
          fin_cases i
          · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu₁H).2).2
          · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hu₂H).2).2)
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> simp only [seq, ↓reduceIte, one_ne_zero] at hij ⊢
          · exact False.elim (hne12 hij)
          · exact False.elim (hne12 hij.symm))
        (fun i => by
          fin_cases i
          · exact (hG2_complete u₂ hu₂U₂ (mate hM₀ u₁) hw₁W₂).symm
          · exact (hG2_complete u₁ hu₁U₂ (mate hM₀ u₂) hw₂W₂).symm)
    -- Subclaim 2b: `HU_11.card + HU_21.card + HU_12.card ≤ δ` via bijection `φ := mate hMs ∘ mate hM₀`!
    let φ : V → V := fun x => mate hMs (mate hM₀ x)
    have hφ_inj : Function.Injective φ := (mate_injective hMs).comp (mate_injective hM₀)
    have hφ_U1 : ∀ x : V, mate hM₀ x ∈ W₁ → φ x ∈ U₁ :=
      fun x hx => Finset.mem_image.mpr ⟨mate hM₀ x, hx, rfl⟩
    have hφ_escape : ∀ y ∈ HU_21, ∃ k : ℕ, 1 ≤ k ∧ φ^[k] y ∉ HU_11 := by
      intro y hy
      by_contra hall
      push Not at hall
      obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => φ^[k] y)
      have hex : ∃ d : ℕ, 1 ≤ d ∧ φ^[d] y = y := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨b - a, by omega, ?_⟩
          have hiter : φ^[a] (φ^[b - a] y) = φ^[a] y := by
            rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]; exact hab.symm
          exact hφ_inj.iterate a hiter
        · refine ⟨a - b, by omega, ?_⟩
          have hiter : φ^[b] (φ^[a - b] y) = φ^[b] y := by
            rw [← Function.iterate_add_apply, show b + (a - b) = a by omega]; exact hab
          exact hφ_inj.iterate b hiter
      rcases hex with ⟨d, hd1, hdy⟩
      have hd_in : φ^[d] y ∈ HU_11 := hall d hd1
      have hy_U1 : y ∈ U₁ := hdy ▸ (Finset.mem_filter.mp hd_in).2.1
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).2.1).2 hy_U1
    -- For each `y ∈ HU_21`, let `k(y)` be the minimal `k ≥ 1` with `φ^[k] y ∉ HU_11`!
    let kOf : { y : V // y ∈ HU_21 } → ℕ := fun y => Nat.find (hφ_escape y.1 y.2)
    let endPt : { y : V // y ∈ HU_21 } → V := fun y => φ^[kOf y] y.1
    have hk_spec : ∀ y : { y : V // y ∈ HU_21 }, 1 ≤ kOf y ∧ φ^[kOf y] y.1 ∉ HU_11 :=
      fun y => Nat.find_spec (hφ_escape y.1 y.2)
    have hk_mid : ∀ (y : { y : V // y ∈ HU_21 }) (i : ℕ), 1 ≤ i → i < kOf y → φ^[i] y.1 ∈ HU_11 := by
      intro y i hi1 hilt
      by_contra hnot
      exact Nat.find_min (hφ_escape y.1 y.2) hilt ⟨hi1, hnot⟩
    have hend_in_U1 : ∀ y : { y : V // y ∈ HU_21 }, endPt y ∈ U₁ := by
      intro y
      have hk1 := (hk_spec y).1
      have heq : endPt y = φ (φ^[kOf y - 1] y.1) := by
        dsimp only [endPt]
        rw [← Function.iterate_succ_apply' φ (kOf y - 1) y.1, show (kOf y - 1).succ = kOf y by omega]
      rw [heq]
      apply hφ_U1
      by_cases h1 : kOf y = 1
      · rw [h1]; exact (Finset.mem_filter.mp y.2).2.2
      · exact (Finset.mem_filter.mp (hk_mid y (kOf y - 1) (by omega) (by omega))).2.2
    have hend_not_HU : ∀ y : { y : V // y ∈ HU_21 }, endPt y ∉ HU_11 ∪ HU_12 := by
      intro y hmem
      rcases Finset.mem_union.mp hmem with h11 | h12
      · exact (hk_spec y).2 h11
      · -- `endPt y ∈ HU_12`: alternating cycle `y, φ y, ..., φ^[k] y` closes via `hG2_complete`!
        let k := kOf y
        have hk1 : 1 ≤ k := (hk_spec y).1
        let seq : Fin (k + 1) → V := fun i => φ^[i.1] y.1
        have hseq_H : ∀ i : Fin (k + 1), seq i ∈ HU := by
          intro i
          by_cases hi0 : i.1 = 0
          · dsimp only [seq]; rw [hi0]; exact (Finset.mem_filter.mp y.2).1
          · by_cases hik : i.1 < k
            · exact (Finset.mem_filter.mp (hk_mid y i.1 (by omega) hik)).1
            · have heq : i.1 = k := by omega
              dsimp only [seq]; rw [heq]; exact (Finset.mem_filter.mp h12).1
        have hseq_inj : Function.Injective seq := by
          intro i j hij
          by_contra hne
          have hne_val : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
          have hcyc : ∃ d : ℕ, 1 ≤ d ∧ d ≤ k ∧ φ^[d] y.1 = y.1 := by
            rcases lt_or_gt_of_ne hne_val with hlt | hgt
            · refine ⟨j.1 - i.1, by omega, by omega, ?_⟩
              have hiter : φ^[i.1] (φ^[j.1 - i.1] y.1) = φ^[i.1] y.1 := by
                rw [← Function.iterate_add_apply, show i.1 + (j.1 - i.1) = j.1 by omega]; exact hij.symm
              exact hφ_inj.iterate i.1 hiter
            · refine ⟨i.1 - j.1, by omega, by omega, ?_⟩
              have hiter : φ^[j.1] (φ^[i.1 - j.1] y.1) = φ^[j.1] y.1 := by
                rw [← Function.iterate_add_apply, show j.1 + (i.1 - j.1) = i.1 by omega]; exact hij
              exact hφ_inj.iterate j.1 hiter
          rcases hcyc with ⟨d, hd1, hdk, hdy⟩
          have hd_U1 : φ^[d] y.1 ∈ U₁ := by
            by_cases hlt : d < k
            · exact (Finset.mem_filter.mp (hk_mid y d hd1 hlt)).2.1
            · have heq : d = k := by omega
              rw [heq]; exact hend_in_U1 y
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp y.2).2.1).2 (hdy ▸ hd_U1)
        exact alt_cycle_contradiction hc hS (k + 1) (by omega) seq
          (fun i => by
            have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp (hseq_H i)).1).2
            have h0 := (Finset.mem_filter.mp (Finset.mem_inter.mp (hseq_H ⟨0, by omega⟩)).1).2
            exact h1.trans h0.symm)
          (fun i => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hseq_H i)).2).2)
          hseq_inj
          (fun i => by
            by_cases hik : i.1 < k
            · have hmod : (i.1 + 1) % (k + 1) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
              dsimp only [seq]; rw [hmod, Function.iterate_succ_apply']
              exact adj_mate hMs (mate hM₀ (φ^[i.1] y.1))
            · have hieq : i.1 = k := by omega
              have hmod : (i.1 + 1) % (k + 1) = 0 := by rw [hieq, Nat.mod_self]
              dsimp only [seq]; rw [hmod, hieq]
              exact (hG2_complete y.1 (Finset.mem_filter.mp y.2).2.1
                (mate hM₀ (endPt y)) (Finset.mem_filter.mp h12).2.2).symm)
    have hend_inj : Function.Injective endPt := by
      intro y₁ y₂ heq
      apply Subtype.ext
      have hk1 : 1 ≤ kOf y₁ := (hk_spec y₁).1
      have hk2 : 1 ≤ kOf y₂ := (hk_spec y₂).1
      dsimp only [endPt] at heq
      by_cases hlt : kOf y₁ < kOf y₂
      · exfalso
        have hiter : φ^[kOf y₁] (φ^[kOf y₂ - kOf y₁] y₂.1) = φ^[kOf y₁] y₁.1 := by
          rw [← Function.iterate_add_apply, show kOf y₁ + (kOf y₂ - kOf y₁) = kOf y₂ by omega]; exact heq.symm
        have hy1_eq : y₁.1 = φ^[kOf y₂ - kOf y₁] y₂.1 := (hφ_inj.iterate (kOf y₁) hiter).symm
        have hU1 : y₁.1 ∈ U₁ := hy1_eq ▸ (Finset.mem_filter.mp (hk_mid y₂ (kOf y₂ - kOf y₁) (by omega) (by omega))).2.1
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp y₁.2).2.1).2 hU1
      · by_cases hgt : kOf y₂ < kOf y₁
        · exfalso
          have hiter : φ^[kOf y₂] (φ^[kOf y₁ - kOf y₂] y₁.1) = φ^[kOf y₂] y₂.1 := by
            rw [← Function.iterate_add_apply, show kOf y₂ + (kOf y₁ - kOf y₂) = kOf y₁ by omega]; exact heq
          have hy2_eq : y₂.1 = φ^[kOf y₁ - kOf y₂] y₁.1 := (hφ_inj.iterate (kOf y₂) hiter).symm
          have hU1 : y₂.1 ∈ U₁ := hy2_eq ▸ (Finset.mem_filter.mp (hk_mid y₁ (kOf y₁ - kOf y₂) (by omega) (by omega))).2.1
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp y₂.2).2.1).2 hU1
        · have hkeq : kOf y₁ = kOf y₂ := by omega
          rw [← hkeq] at heq
          exact hφ_inj.iterate (kOf y₁) heq
    have h21_le_sdiff : HU_21.card ≤ (U₁ \ (HU_11 ∪ HU_12)).card := by
      have hsub : (Finset.univ.image endPt) ⊆ U₁ \ (HU_11 ∪ HU_12) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, _, rfl⟩
        exact Finset.mem_sdiff.mpr ⟨hend_in_U1 y, hend_not_HU y⟩
      have hcard_img : (Finset.univ.image endPt).card = HU_21.card := by
        rw [Finset.card_image_of_injective _ hend_inj, Finset.card_univ, Fintype.card_coe]
      rw [← hcard_img]
      exact Finset.card_le_card hsub
    have h1112_sub : HU_11 ∪ HU_12 ⊆ U₁ := by
      intro u hu
      rcases Finset.mem_union.mp hu with h | h <;> exact (Finset.mem_filter.mp h).2.1
    have h1112_disj : Disjoint HU_11 HU_12 := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).2.2).2 (Finset.mem_filter.mp h1).2.2
    have hcard_sdiff := Finset.card_sdiff_add_card_eq_card h1112_sub
    rw [Finset.card_union_of_disjoint h1112_disj, hU₁_card] at hcard_sdiff
    omega

end OMA.P_arxiv_2512_22761

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_22761.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Theorem 3.1 (`k * e(G) ≥ n^2` when `F(G) ≥ n - k`)
    intro V _ _ G _ n k hn hk1 hkn hpm hF
    have hn1 : 1 ≤ n := by omega
    obtain ⟨M, hM, hFM⟩ := OMA.P_arxiv_2512_22761.exists_pm_maxForcing hn hn1 hpm
    rw [← hFM] at hF
    exact OMA.P_arxiv_2512_22761.thm_edges_ge_n_sq_div_k k hk1 V G n hn hkn M hM hF
  · -- Part 2: Corollary 3.2 (`(n - F(G)) * e(G) ≥ n^2`)
    intro V _ _ G _ n hn hn1 hpm
    obtain ⟨M, hM, hFM⟩ := OMA.P_arxiv_2512_22761.exists_pm_maxForcing hn hn1 hpm
    have hF_le : OMA.S_arxiv_2512_22761.maxForcingNumber G ≤ n - 1 := by
      rw [← hFM]; exact OMA.P_arxiv_2512_22761.forcingNumber_le_pred hM hn hn1
    set k := n - OMA.S_arxiv_2512_22761.maxForcingNumber G
    have hk1 : 1 ≤ k := by omega
    have hkn : k ≤ n := by omega
    have hF : n - k ≤ OMA.S_arxiv_2512_22761.forcingNumber G M := by rw [hFM]; omega
    exact OMA.P_arxiv_2512_22761.thm_edges_ge_n_sq_div_k k hk1 V G n hn hkn M hM hF
  · -- Part 3: Corollary 2.2 (`k = 1`, bipartite)
    intro V _ _ G _ n hn hn1 hbip hpm hF
    exact OMA.P_arxiv_2512_22761.cor2_2_bipartite_k1 G n hn hn1 hbip hpm hF
  · -- Part 4: Theorem 5.1 (`k = 2`, bipartite)
    intro V _ _ G _ n hn hn2 hbip hpm hF
    exact OMA.P_arxiv_2512_22761.thm5_1_bipartite_k2 G n hn hn2 hbip hpm hF
