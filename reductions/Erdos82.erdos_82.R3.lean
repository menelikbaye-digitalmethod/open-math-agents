import FormalConjectures.ErdosProblems.«82»

/-!
# Reduction Erdos82.erdos_82.R3 of Erdős Problem 82

Structural decomposition of Erdős Problem 82 into:
- `H1`: Alon-Krivelevich-Sudakov (2008, Theorem 1.2) polynomial nearly-regular induced subgraph extraction.
- `H2`: Erdős-Szemerédi (1972) sparse-graph Ramsey density bound.
- `H3`: Balanced dense nearly-regular Ramsey graphs contain superlogarithmic regular induced subgraphs.
-/

-- Credit: @FrancoisCharroin

namespace OMA.R_Erdos82_erdos_82_R3

open SimpleGraph Filter
open scoped Classical

/-- H1 (Alon-Krivelevich-Sudakov 2008, Theorem 1.2): for every q >= 1, every sufficiently large
graph on n vertices contains an induced subgraph on at least n ^ alpha vertices whose degrees lie
within a multiplicative factor (q + 1) / q. -/
def H1 : Prop :=
  ∀ q : ℕ, 1 ≤ q →
    ∃ α : ℝ, 0 < α ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : SimpleGraph (Fin n),
        ∃ U : Finset (Fin n),
          (n : ℝ) ^ α ≤ (U.card : ℝ) ∧
          ∀ u ∈ U, ∀ v ∈ U,
            q * (U.filter (fun w => G.Adj u w)).card ≤
              (q + 1) * (U.filter (fun w => G.Adj v w)).card

/-- H2 (Erdős-Szemerédi 1972): sparse graphs with K * sum_u deg(u) <= m ^ 2 contain a clique or
independent set of size at least M * (Nat.log 2 m + 1). -/
def H2 : Prop :=
  ∀ M : ℕ, 1 ≤ M →
    ∃ K : ℕ, 2 ≤ K ∧ ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      ∀ H : SimpleGraph (Fin m),
        K * (∑ u : Fin m, (Finset.univ.filter (fun v => H.Adj u v)).card) ≤ m * m →
        ∃ S : Finset (Fin m),
          M * (Nat.log 2 m + 1) ≤ S.card ∧
          ((∀ u ∈ S, ∀ v ∈ S, u ≠ v → H.Adj u v) ∨
           (∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v))

/-- H3 (Reduced Open Core): there exists q >= 1 such that every sufficiently large balanced dense
(1 + 1/q)-nearly-regular M-Ramsey graph on m vertices contains a regular induced subgraph on at
least M * (Nat.log 2 m + 1) vertices. -/
def H3 : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧
    ∀ M : ℕ, 1 ≤ M → ∀ K : ℕ, 2 ≤ K →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        ∀ H : SimpleGraph (Fin m),
          (∀ u : Fin m, ∀ v : Fin m,
            q * (Finset.univ.filter (fun w => H.Adj u w)).card ≤
              (q + 1) * (Finset.univ.filter (fun w => H.Adj v w)).card) →
          m * m < K * (∑ u : Fin m, (Finset.univ.filter (fun v => H.Adj u v)).card) →
          m * m < K * (∑ u : Fin m, (Finset.univ.filter (fun v => Hᶜ.Adj u v)).card) →
          (∀ C : Finset (Fin m), (∀ u ∈ C, ∀ v ∈ C, u ≠ v → H.Adj u v) →
            C.card < M * (Nat.log 2 m + 1)) →
          (∀ I : Finset (Fin m), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) →
            I.card < M * (Nat.log 2 m + 1)) →
          ∃ S : Finset (Fin m),
            M * (Nat.log 2 m + 1) ≤ S.card ∧
            ∃ d : ℕ, ∀ u ∈ S, (S.filter (fun v => H.Adj u v)).card = d

section Helpers

private lemma regular_of_clique {m : ℕ} (H : SimpleGraph (Fin m)) (S : Finset (Fin m))
    (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → H.Adj u v) :
    ∃ d : ℕ, ∀ u ∈ S, (S.filter (fun v => H.Adj u v)).card = d := by
  refine ⟨S.card - 1, fun u hu => ?_⟩
  have heq : S.filter (fun v => H.Adj u v) = S.erase u := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨hv, huv⟩
      exact ⟨fun h => H.loopless.irrefl u (h ▸ huv), hv⟩
    · rintro ⟨hne, hv⟩
      exact ⟨hv, hS u hu v hv (Ne.symm hne)⟩
  rw [heq, Finset.card_erase_of_mem hu]

private lemma regular_of_indep {m : ℕ} (H : SimpleGraph (Fin m)) (S : Finset (Fin m))
    (hS : ∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v) :
    ∃ d : ℕ, ∀ u ∈ S, (S.filter (fun v => H.Adj u v)).card = d := by
  refine ⟨0, fun u hu => ?_⟩
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv
  exact hS u hu v hv

private lemma clique_or_indep_of_compl {m : ℕ} (H : SimpleGraph (Fin m)) (S : Finset (Fin m))
    (hS : (∀ u ∈ S, ∀ v ∈ S, u ≠ v → Hᶜ.Adj u v) ∨ (∀ u ∈ S, ∀ v ∈ S, ¬ Hᶜ.Adj u v)) :
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → H.Adj u v) ∨ (∀ u ∈ S, ∀ v ∈ S, ¬ H.Adj u v) := by
  rcases hS with hc | hi
  · right
    intro u hu v hv
    by_cases huv : u = v
    · subst huv
      exact H.loopless.irrefl u
    · exact ((H.compl_adj u v).mp (hc u hu v hv huv)).2
  · left
    intro u hu v hv huv
    by_contra hna
    exact hi u hu v hv ((H.compl_adj u v).mpr ⟨huv, hna⟩)

private lemma deg_comap_eq {n m : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (e : Fin m ≃ U) (u : Fin m) :
    (Finset.univ.filter (fun w => (G.comap (fun i => (e i : Fin n))).Adj u w)).card =
      (U.filter (fun w => G.Adj (e u : Fin n) w)).card := by
  let f : Fin m → Fin n := fun i => (e i : Fin n)
  have hf_inj : Function.Injective f := Subtype.coe_injective.comp e.injective
  refine Finset.card_bij (fun w _ => f w) ?_ ?_ ?_
  · intro w hw
    have hadj : (G.comap f).Adj u w := (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨(e w).2, hadj⟩
  · intro w₁ _ w₂ _ h
    exact hf_inj h
  · intro y hy
    obtain ⟨hyU, hyAdj⟩ := Finset.mem_filter.mp hy
    let w : Fin m := e.symm ⟨y, hyU⟩
    have hfw : f w = y := by simp [f, w]
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hfw⟩
    change G.Adj (f u) (f w)
    rw [hfw]
    exact hyAdj

private lemma pull_regular_finset {n m : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (e : Fin m ≃ U) (S : Finset (Fin m)) (d : ℕ)
    (hS : ∀ u ∈ S, (S.filter (fun v => (G.comap (fun i => (e i : Fin n))).Adj u v)).card = d) :
    ∃ T : Finset (Fin n), T.card = S.card ∧
      ∀ x ∈ T, (T.filter (fun y => G.Adj x y)).card = d := by
  let f : Fin m → Fin n := fun i => (e i : Fin n)
  have hf_inj : Function.Injective f := Subtype.coe_injective.comp e.injective
  let T : Finset (Fin n) := S.image f
  refine ⟨T, Finset.card_image_of_injective S hf_inj, fun x hx => ?_⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  have himg : (S.filter (fun v => (G.comap f).Adj u v)).image f =
      T.filter (fun y => G.Adj (f u) y) := by
    ext y
    simp only [T, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨v, ⟨hvS, huv⟩, rfl⟩
      exact ⟨⟨v, hvS, rfl⟩, huv⟩
    · rintro ⟨⟨v, hvS, rfl⟩, huv⟩
      exact ⟨v, ⟨hvS, huv⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ hf_inj]
  exact hS u hu

private lemma subgraph_of_regular_finset {n : ℕ} (G : SimpleGraph (Fin n))
    (T : Finset (Fin n)) (d : ℕ)
    (hT : ∀ u ∈ T, (T.filter (fun v => G.Adj u v)).card = d) :
    ∃ S : Subgraph G, Erdos82.IsRegularInduced S ∧ T.card ≤ S.verts.ncard := by
  let S : Subgraph G := (⊤ : Subgraph G).induce (T : Set (Fin n))
  refine ⟨S, ?_, ?_⟩
  · refine ⟨?_, d, ?_⟩
    · intro u hu v hv hadj
      exact ⟨hu, hv, hadj⟩
    · intro u
      rw [← hT u.1 u.2, SimpleGraph.degree]
      refine Finset.card_bij (fun (v : S.verts) _ => v.1) ?_ ?_ ?_
      · intro v hv
        rw [SimpleGraph.mem_neighborFinset] at hv
        exact Finset.mem_filter.mpr ⟨v.2, hv.2.2⟩
      · intro v₁ _ v₂ _ hEq
        exact Subtype.ext hEq
      · intro w hw
        obtain ⟨hwT, hadj⟩ := Finset.mem_filter.mp hw
        refine ⟨⟨w, hwT⟩, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact ⟨u.2, hwT, hadj⟩
  · have hverts : S.verts = (T : Set (Fin n)) := rfl
    rw [hverts, Set.ncard_coe_finset]

private lemma le_F_of_forall (n k : ℕ)
    (h : ∀ G : SimpleGraph (Fin n),
      ∃ T : Finset (Fin n), k ≤ T.card ∧ ∃ d : ℕ, ∀ u ∈ T, (T.filter (fun v => G.Adj u v)).card = d) :
    k ≤ Erdos82.F n := by
  unfold Erdos82.F
  have hbdd : BddAbove {r : ℕ | ∀ G : SimpleGraph (Fin n),
      ∃ S : Subgraph G, Erdos82.IsRegularInduced S ∧ r ≤ S.verts.ncard} := by
    refine ⟨n, fun r hr => ?_⟩
    obtain ⟨S, _, hS⟩ := hr (⊥ : SimpleGraph (Fin n))
    have hle : S.verts.ncard ≤ n := by
      have h1 : S.verts.ncard ≤ (Set.univ : Set (Fin n)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
      simpa [Set.ncard_univ, Nat.card_fin] using h1
    exact hS.trans hle
  refine le_csSup hbdd ?_
  intro G
  obtain ⟨T, hTk, d, hTd⟩ := h G
  obtain ⟨S, hSreg, hScard⟩ := subgraph_of_regular_finset G T d hTd
  exact ⟨S, hSreg, hTk.trans hScard⟩

private lemma log_scale_bound (α : ℝ) (hα : 0 < α) (n m M : ℕ)
    (hn : 2 ≤ n) (hm : 1 ≤ m) (hnm : (n : ℝ) ^ α ≤ (m : ℝ)) :
    M * (Nat.log 2 n + 1) ≤ (M * (Nat.ceil (2 / α) + 1)) * (Nat.log 2 m + 1) := by
  rw [Nat.mul_assoc]
  refine Nat.mul_le_mul_left M ?_
  let a : ℕ := Nat.log 2 n
  let b : ℕ := Nat.log 2 m
  have ha1 : 1 ≤ a := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hn)
  have h2a : 2 ^ a ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hm2b : m < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (a : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have hpow : (2 : ℝ) ^ a ≤ (n : ℝ) := by exact_mod_cast h2a
    have hl := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at hl
  have h2 : α * Real.log (n : ℝ) ≤ Real.log (m : ℝ) := by
    have hrpow : Real.log ((n : ℝ) ^ α) = α * Real.log (n : ℝ) :=
      Real.log_rpow (by exact_mod_cast (by omega : 0 < n)) α
    rw [← hrpow]
    exact Real.log_le_log (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) α) hnm
  have h3 : Real.log (m : ℝ) < ((b : ℝ) + 1) * Real.log 2 := by
    have hpow : (m : ℝ) < (2 : ℝ) ^ (b + 1) := by exact_mod_cast hm2b
    have hl := Real.log_lt_log (by exact_mod_cast hm) hpow
    rw [Real.log_pow] at hl
    push_cast at hl
    exact hl
  have h4 : α * (a : ℝ) < (b : ℝ) + 1 := by
    have hmul : α * (a : ℝ) * Real.log 2 < ((b : ℝ) + 1) * Real.log 2 := by
      have h1a : α * ((a : ℝ) * Real.log 2) ≤ α * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_left h1 hα.le
      linarith
    exact (mul_lt_mul_iff_left₀ hlog2).mp hmul
  have ha_le : (a : ℝ) < (1 / α) * ((b : ℝ) + 1) := by
    have hdiv := (lt_div_iff₀' hα).mpr h4
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv
  have ha_plus : (a : ℝ) + 1 ≤ (2 / α) * ((b : ℝ) + 1) := by
    have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    calc
      (a : ℝ) + 1 ≤ 2 * (a : ℝ) := by linarith
      _ ≤ 2 * ((1 / α) * ((b : ℝ) + 1)) := by linarith
      _ = (2 / α) * ((b : ℝ) + 1) := by ring
  have hceil : (2 / α : ℝ) ≤ (Nat.ceil (2 / α) + 1 : ℕ) := by
    have hle : (2 / α : ℝ) ≤ (Nat.ceil (2 / α) : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  have hfin : ((a + 1 : ℕ) : ℝ) ≤ ((Nat.ceil (2 / α) + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) := by
    have hbpos : (0 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hceil hbpos
    push_cast at hmul ⊢
    linarith
  exact_mod_cast hfin

private lemma tendsto_of_log_mul
    (h : ∀ M : ℕ, 1 ≤ M → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M * (Nat.log 2 n + 1) ≤ Erdos82.F n) :
    Tendsto (fun n : ℕ => (Erdos82.F n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro A
  let M : ℕ := Nat.ceil (max A 0) + 1
  have hM1 : 1 ≤ M := by omega
  obtain ⟨N₀, hN₀⟩ := h M hM1
  refine ⟨max N₀ 2, fun n hn => ?_⟩
  have hnN0 : N₀ ≤ n := le_trans (le_max_left N₀ 2) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right N₀ 2) hn
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogn_le : Real.log (n : ℝ) ≤ (Nat.log 2 n + 1 : ℕ) := by
    have hn_lt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hl := Real.log_lt_log (by exact_mod_cast (by omega : 0 < n)) hn_lt
    rw [Real.log_pow] at hl
    have hk_nonneg : (0 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlog2_le hk_nonneg
    push_cast at hl hmul ⊢
    linarith
  have hMF : (M : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (Erdos82.F n : ℝ) := by
    exact_mod_cast hN₀ n hnN0
  have hAM : A ≤ (M : ℝ) := by
    have hAmax : A ≤ max A 0 := le_max_left A 0
    have hceil : max A 0 ≤ (Nat.ceil (max A 0) : ℝ) := Nat.le_ceil _
    have hMcast : (Nat.ceil (max A 0) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (show Nat.ceil (max A 0) ≤ M by omega)
    linarith
  have hM_nonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  rw [le_div_iff₀ hlogn_pos]
  calc
    A * Real.log (n : ℝ) ≤ (M : ℝ) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right hAM hlogn_pos.le
    _ ≤ (M : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hlogn_le hM_nonneg
    _ ≤ (Erdos82.F n : ℝ) := hMF

end Helpers

theorem main : H1 → H2 → H3 → type_of% @Erdos82.erdos_82 := by
  intro h1 h2 h3
  obtain ⟨q, hq, h3'⟩ := h3
  obtain ⟨α, hα, N₁, h1'⟩ := h1 q hq
  apply tendsto_of_log_mul
  intro M hM
  let C : ℕ := Nat.ceil (2 / α) + 1
  let M' : ℕ := M * C
  have hM' : 1 ≤ M' := Nat.mul_pos hM (by omega)
  obtain ⟨K, hK, N₂, h2'⟩ := h2 M' hM'
  obtain ⟨N₃, h3''⟩ := h3' M' hM' K hK
  let Tgt : ℕ := max 1 (max N₂ N₃)
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₄, hN₄⟩ := Filter.eventually_atTop.mp (hpow.eventually_ge_atTop (Tgt : ℝ))
  refine ⟨max (max N₁ N₄) 2, fun n hn => ?_⟩
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₄ : N₄ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  apply le_F_of_forall
  intro G
  obtain ⟨U, hUcard, hUdeg⟩ := h1' n hnN₁ G
  let m : ℕ := U.card
  have hm_ge_Tgt : Tgt ≤ m := by
    have hT : (Tgt : ℝ) ≤ (m : ℝ) := le_trans (hN₄ n hnN₄) hUcard
    exact_mod_cast hT
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm_ge_Tgt
  have hmN₂ : N₂ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_ge_Tgt
  have hmN₃ : N₃ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm_ge_Tgt
  let e : Fin m ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let H : SimpleGraph (Fin m) := G.comap (fun i => (e i : Fin n))
  have hHreg_deg : ∀ u v : Fin m,
      q * (Finset.univ.filter (fun w => H.Adj u w)).card ≤
        (q + 1) * (Finset.univ.filter (fun w => H.Adj v w)).card := by
    intro u v
    rw [deg_comap_eq G U e u, deg_comap_eq G U e v]
    exact hUdeg (e u : Fin n) (e u).2 (e v : Fin n) (e v).2
  have hpull : (∃ S : Finset (Fin m), M' * (Nat.log 2 m + 1) ≤ S.card ∧
      ∃ d : ℕ, ∀ u ∈ S, (S.filter (fun v => H.Adj u v)).card = d) →
      ∃ T : Finset (Fin n), M * (Nat.log 2 n + 1) ≤ T.card ∧
        ∃ d : ℕ, ∀ u ∈ T, (T.filter (fun v => G.Adj u v)).card = d := by
    rintro ⟨S, hScard, d, hSd⟩
    obtain ⟨T, hTcard, hTd⟩ := pull_regular_finset G U e S d hSd
    have hn_le_m : (n : ℝ) ^ α ≤ (m : ℝ) := hUcard
    have hscale : M * (Nat.log 2 n + 1) ≤ M' * (Nat.log 2 m + 1) :=
      log_scale_bound α hα n m M hn2 hm1 hn_le_m
    exact ⟨T, hscale.trans (hScard.trans hTcard.symm.le), d, hTd⟩
  apply hpull
  by_cases hsparse :
      K * (∑ u : Fin m, (Finset.univ.filter (fun v => H.Adj u v)).card) ≤ m * m
  · obtain ⟨S, hScard, hSci⟩ := h2' m hmN₂ H hsparse
    rcases hSci with hc | hi
    · exact ⟨S, hScard, regular_of_clique H S hc⟩
    · exact ⟨S, hScard, regular_of_indep H S hi⟩
  · push Not at hsparse
    by_cases hdense :
        K * (∑ u : Fin m, (Finset.univ.filter (fun v => Hᶜ.Adj u v)).card) ≤ m * m
    · obtain ⟨S, hScard, hSci⟩ := h2' m hmN₂ Hᶜ (by convert hdense)
      rcases clique_or_indep_of_compl H S hSci with hc | hi
      · exact ⟨S, hScard, regular_of_clique H S hc⟩
      · exact ⟨S, hScard, regular_of_indep H S hi⟩
    · push Not at hdense
      by_cases hclique :
          ∃ Cset : Finset (Fin m), (∀ u ∈ Cset, ∀ v ∈ Cset, u ≠ v → H.Adj u v) ∧
            M' * (Nat.log 2 m + 1) ≤ Cset.card
      · obtain ⟨Cset, hc, hCcard⟩ := hclique
        exact ⟨Cset, hCcard, regular_of_clique H Cset hc⟩
      · push Not at hclique
        by_cases hindep :
            ∃ Iset : Finset (Fin m), (∀ u ∈ Iset, ∀ v ∈ Iset, ¬ H.Adj u v) ∧
              M' * (Nat.log 2 m + 1) ≤ Iset.card
        · obtain ⟨Iset, hi, hIcard⟩ := hindep
          exact ⟨Iset, hIcard, regular_of_indep H Iset hi⟩
        · push Not at hindep
          exact h3'' m hmN₃ H hHreg_deg hsparse hdense hclique hindep

end OMA.R_Erdos82_erdos_82_R3
