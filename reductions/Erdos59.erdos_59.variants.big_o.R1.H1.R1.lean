import OMAReductions.R_Erdos59_erdos_59_variants_big_o_R1

-- Reduction Erdos59.erdos_59.variants.big_o.R1.H1.R1 of step Erdos59.erdos_59.variants.big_o.R1.H1
-- Credit: @chunter18

/-!
# Ferber–McKinley–Samotij, Theorem 2, from containers and balanced supersaturation

The step says: if `H` contains a cycle and `ex(n; H) ≤ A * n ^ α` for all `n`, then there are at
most `2 ^ (C * n ^ α)` `H`-free graphs on `n` vertices, for all `n`. This is Theorem 2 of
A. Ferber, G. McKinley and W. Samotij, *Supersaturated sparse graphs and hypergraphs*,
IMRN 2020, arXiv:1710.04517. Its proof combines three published results:

* `H1`: the hypergraph container lemma of J. Balogh, R. Morris and W. Samotij,
  *Independent sets in hypergraphs*, JAMS 28 (2015), Proposition 3.1, in fingerprint form.
  We state a slightly weaker form: fingerprints of size at most `k τ v(𝓗)` in place of
  `(k - 1) τ v(𝓗)`, and the extra assumptions `k ≥ 2` and `e(𝓗) > 0`.
* `H2`: `α > 2 - 1 / m₂(H)`, written as `(2 - α) (e_F - 1) < v_F - 2` for every set `F` of at
  least two edges of `H`, where `v_F` counts the vertices covered by `F`. Every `F`-free graph
  is `H`-free, so `ex(n; F) ≤ ex(n; H) ≤ A n ^ α`. A strictly 2-balanced subgraph `F'` of `H`
  with `m₂(F') = m₂(H) > 1` contains a cycle, and the `F'`-free process of T. Bohman and
  P. Keevash (Invent. Math. 181 (2010)) gives
  `ex(n; F') ≥ c n ^ (2 - 1/m₂(H)) (log n) ^ (1/(e_{F'} - 1))`. Hence `α > 2 - 1/m₂(H)`.
  This is equation (22) and the paragraph after it in Ferber–McKinley–Samotij.
* `H3`: the balanced supersaturation theorem, Ferber–McKinley–Samotij Theorem 13 with `r = 2`,
  for `M = A n ^ α`. For `γ > 1` and every large level `t`, a graph `G` with
  `γ ^ t M < e(G) ≤ γ ^ (t+1) M` carries a nonempty family of copies of `H` with
  `Δ_ℓ ≤ 2 ^ (2 e_H + 3) (b_t / e(G)) ^ (ℓ - 1) * |family| / e(G)` for `b_t = M / (t + 1) ^ 3`.
  The proof in the paper needs `n` large in its last step (it reads `t` large as `n` large),
  so we also require `n ≥ n₀`. That is enough here, since the bound `2 ^ (n choose 2)`
  handles every `n < n₀`.

`main` is Lemma 12 of the paper together with the final counting. Apply `H1` at each level to
the family given by `H3`. Every `H`-free graph inside a set `G` of edges lies in a container
of size at most `γ ^ t M`, where `γ = 1 / (1 - δ)`. The fingerprints have at most
`e_H M / (t + 1) ^ 3` elements, so there are at most `(e γ ^ (t+1) (t+1) ^ 3 / e_H) ^ (e_H M / (t+1)^3)`
containers. Induction on the level gives `2 ^ (γ ^ t₁ M) ∏ B_t` graphs, and `∑ 1/(t+1)^2 ≤ 2`
bounds the product by `exp (2 e_H (4 + log γ) M)`.
-/

namespace OMA.R_Erdos59_erdos_59_variants_big_o_R1_H1_R1

open Finset SimpleGraph

/-- The hypergraph container lemma (Balogh–Morris–Samotij 2015, Proposition 3.1), weakened:
fingerprints `T ⊆ I` of size at most `k τ |X|` determine containers of size at most
`(1 - δ) |X|`. -/
def H1 : Prop :=
  ∀ (k : ℕ) (c : ℝ), 2 ≤ k → 0 < c → ∃ δ : ℝ, 0 < δ ∧
    ∀ (β : Type) [DecidableEq β] (X : Finset β) (Hy : Finset (Finset β)) (τ : ℝ),
      Hy.Nonempty → (∀ e ∈ Hy, e ⊆ X ∧ e.card = k) → 0 < τ → τ < 1 →
      (∀ S : Finset β, 1 ≤ S.card → S.card ≤ k →
        ((Hy.filter (fun e => S ⊆ e)).card : ℝ) ≤ c * τ ^ (S.card - 1) * Hy.card / X.card) →
      ∃ f : Finset β → Finset β, (∀ T, f T ⊆ X ∧ ((f T).card : ℝ) ≤ (1 - δ) * X.card) ∧
        ∀ I ⊆ X, (∀ e ∈ Hy, ¬ e ⊆ I) → ∃ T ⊆ I, (T.card : ℝ) ≤ k * τ * X.card ∧ I ⊆ f T

/-- `α > 2 - 1 / m₂(H)` whenever `ex(n; H) ≤ A n ^ α` for all `n` (Bohman–Keevash 2010). -/
def H2 : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)), ¬ H.IsAcyclic → ∀ α A : ℝ, 0 < A →
    (∀ n : ℕ, (extremalNumber n H : ℝ) ≤ A * (n : ℝ) ^ α) →
    ∀ E : Finset (Sym2 (Fin k)), (↑E : Set (Sym2 (Fin k))) ⊆ H.edgeSet → 2 ≤ E.card →
      (2 - α) * ((E.card : ℝ) - 1) < ({v : Fin k | ∃ e ∈ E, v ∈ e}.ncard : ℝ) - 2

/-- Balanced supersaturation (Ferber–McKinley–Samotij, Theorem 13, `r = 2`, `M = A n ^ α`). -/
def H3 : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)), ¬ H.IsAcyclic → ∀ α A γ : ℝ, 0 < α → 0 < A → 1 < γ →
    (∀ s : ℕ, (extremalNumber s H : ℝ) ≤ A * (s : ℝ) ^ α) →
    (∀ E : Finset (Sym2 (Fin k)), (↑E : Set (Sym2 (Fin k))) ⊆ H.edgeSet → 2 ≤ E.card →
      (2 - α) * ((E.card : ℝ) - 1) < ({v : Fin k | ∃ e ∈ E, v ∈ e}.ncard : ℝ) - 2) →
    ∃ t₀ n₀ : ℕ, ∀ n t : ℕ, n₀ ≤ n → t₀ ≤ t → ∀ G : Finset (Sym2 (Fin n)), (∀ e ∈ G, ¬ e.IsDiag) →
      γ ^ t * (A * (n : ℝ) ^ α) < G.card → (G.card : ℝ) ≤ γ ^ (t + 1) * (A * (n : ℝ) ^ α) →
      ∃ C : Finset (Finset (Sym2 (Fin n))), C.Nonempty ∧
        (∀ E ∈ C, E ⊆ G ∧ ∃ φ : Fin k → Fin n, Function.Injective φ ∧
          ∀ e, e ∈ E ↔ ∃ a b, H.Adj a b ∧ e = s(φ a, φ b)) ∧
        ∀ S : Finset (Sym2 (Fin n)), 1 ≤ S.card → S.card ≤ H.edgeSet.ncard →
          ((C.filter (fun E => S ⊆ E)).card : ℝ) ≤
            2 ^ (2 * H.edgeSet.ncard + 3) *
              (A * (n : ℝ) ^ α / ((t : ℝ) + 1) ^ 3 / G.card) ^ (S.card - 1) * C.card / G.card

/-- A graph with a cycle has at least two edges (in fact three). -/
lemma two_le_ncard_edgeSet {k : ℕ} {H : SimpleGraph (Fin k)} (h : ¬ H.IsAcyclic) :
    2 ≤ H.edgeSet.ncard := by
  classical
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at h
  obtain ⟨v, c, hc⟩ := h
  have h3 := hc.isCircuit.three_le_length
  have hnd := hc.isCircuit.isTrail.edges_nodup
  have hcard : c.edges.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hnd, Walk.length_edges]
  have hsub : (c.edges.toFinset : Set (Sym2 (Fin k))) ⊆ H.edgeSet := fun e he =>
    c.edges_subset_edgeSet (List.mem_toFinset.mp he)
  calc 2 ≤ c.length := by omega
    _ = (c.edges.toFinset : Set (Sym2 (Fin k))).ncard := by rw [Set.ncard_coe_finset, hcard]
    _ ≤ H.edgeSet.ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

/-- A copy of `H` has `e(H)` edges. -/
lemma copy_card {k n : ℕ} (H : SimpleGraph (Fin k)) (E : Finset (Sym2 (Fin n)))
    (φ : Fin k → Fin n) (hφ : Function.Injective φ)
    (hE : ∀ e, e ∈ E ↔ ∃ a b, H.Adj a b ∧ e = s(φ a, φ b)) :
    E.card = H.edgeSet.ncard := by
  have hset : (E : Set (Sym2 (Fin n))) = Sym2.map φ '' H.edgeSet := by
    ext e
    simp only [Finset.mem_coe, hE, Set.mem_image]
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      exact ⟨s(a, b), hab, rfl⟩
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | h a b => exact ⟨a, b, he', rfl⟩
  rw [← Set.ncard_coe_finset, hset, Set.ncard_image_of_injective _ (Sym2.map.injective hφ)]

/-- `H`-free graphs on `Fin n` inject into the edge sets containing no copy of `H`. -/
lemma numFree_le_count {k n : ℕ} (H : SimpleGraph (Fin k)) (P : Finset (Sym2 (Fin n)) → Prop)
    [DecidablePred P]
    (hP : ∀ I, P I ↔ ¬ ∃ φ : Fin k → Fin n, Function.Injective φ ∧
      ∀ a b, H.Adj a b → s(φ a, φ b) ∈ I) :
    (Erdos59.numFree H n : ℝ) ≤
      (((⊤ : SimpleGraph (Fin n)).edgeFinset.powerset.filter P).card : ℝ) := by
  classical
  let S : Set (SimpleGraph (Fin n)) := {G | H.Free G}
  change ((S.ncard : ℕ) : ℝ) ≤ _
  rw [Set.ncard_eq_toFinset_card']
  norm_cast
  apply Finset.card_le_card_of_injOn (fun G : SimpleGraph (Fin n) => G.edgeFinset)
  · intro G hG
    rw [Finset.mem_coe, Set.mem_toFinset] at hG
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨edgeFinset_mono le_top, (hP _).mpr ?_⟩
    rintro ⟨φ, hφ, hadj⟩
    apply hG
    refine ⟨⟨⟨φ, fun {a b} hab => ?_⟩, hφ⟩⟩
    have := hadj a b hab
    rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this
  · intro G _ G' _ h
    exact edgeFinset_inj.mp h

/-- The number of subsets of size at most `x` of an `N`-set is at most `(e N / x) ^ x`. -/
lemma card_small_subsets_le {β : Type*} [DecidableEq β] (G : Finset β) (x : ℝ) (hx : 0 < x)
    (hxG : x ≤ G.card) :
    ((G.powerset.filter (fun T => (T.card : ℝ) ≤ x)).card : ℝ) ≤ (Real.exp 1 * G.card / x) ^ x := by
  set N : ℝ := (G.card : ℝ) with hN_def
  have hN : 0 < N := lt_of_lt_of_le hx hxG
  set q := x / N with hq_def
  have hq0 : 0 < q := div_pos hx hN
  have hq1 : q ≤ 1 := (div_le_one hN).mpr hxG
  have key : ((G.powerset.filter (fun T => (T.card : ℝ) ≤ x)).card : ℝ) * q ^ x ≤
      (1 + q) ^ G.card := by
    calc ((G.powerset.filter (fun T => (T.card : ℝ) ≤ x)).card : ℝ) * q ^ x
        = ∑ T ∈ G.powerset.filter (fun T => (T.card : ℝ) ≤ x), q ^ x := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ T ∈ G.powerset.filter (fun T => (T.card : ℝ) ≤ x), q ^ T.card := by
          apply Finset.sum_le_sum
          intro T hT
          rw [Finset.mem_filter] at hT
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1 hT.2
      _ ≤ ∑ T ∈ G.powerset, q ^ T.card := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro _ _ _
          positivity
      _ = (q + 1) ^ G.card := by
          rw [← Finset.sum_pow_mul_eq_add_pow q 1 G]
          simp
      _ = (1 + q) ^ G.card := by rw [add_comm]
  have hexp : (1 + q) ^ G.card ≤ Real.exp x := by
    calc (1 + q) ^ G.card ≤ (Real.exp q) ^ G.card := by
          apply pow_le_pow_left₀ (by positivity)
          linarith [Real.add_one_le_exp q]
      _ = Real.exp (G.card * q) := by rw [← Real.exp_nat_mul]
      _ = Real.exp x := by
          congr 1
          rw [hq_def, ← hN_def]
          field_simp
  have hqx : 0 < q ^ x := Real.rpow_pos_of_pos hq0 x
  have hform : (Real.exp 1 * N / x) ^ x = Real.exp x / q ^ x := by
    rw [show Real.exp 1 * N / x = Real.exp 1 / q by rw [hq_def]; field_simp]
    rw [Real.div_rpow (Real.exp_pos 1).le hq0.le, ← Real.exp_mul, one_mul]
  rw [hform, le_div_iff₀ hqx]
  linarith

/-- Iterated containers (Ferber–McKinley–Samotij, Lemma 12): a level-by-level bound on the number
of free sets. -/
lemma tree_count {β : Type*} [DecidableEq β] (U : Finset β) (Free : Finset β → Prop)
    [DecidablePred Free] (γ M : ℝ) (hγ : 1 < γ) (hM : 0 < M) (t₀ : ℕ) (B : ℕ → ℝ)
    (hB : ∀ s, t₀ ≤ s → 1 ≤ B s)
    (split : ∀ (G : Finset β) (s : ℕ), G ⊆ U → t₀ ≤ s → γ ^ s * M < G.card →
      (G.card : ℝ) ≤ γ ^ (s + 1) * M →
      ∃ F : Finset (Finset β), (F.card : ℝ) ≤ B s ∧ (∀ C ∈ F, C ⊆ G ∧ (C.card : ℝ) ≤ γ ^ s * M) ∧
        ∀ I ⊆ G, Free I → ∃ C ∈ F, I ⊆ C) :
    ∀ (t : ℕ) (G : Finset β), G ⊆ U → (G.card : ℝ) ≤ γ ^ t * M →
      ((G.powerset.filter Free).card : ℝ) ≤ (2 : ℝ) ^ (γ ^ t₀ * M) * ∏ s ∈ Ico t₀ t, B s := by
  have hprod : ∀ t, 1 ≤ ∏ s ∈ Ico t₀ t, B s := fun t =>
    Finset.one_le_prod (fun s hs => hB s (Finset.mem_Ico.mp hs).1)
  have triv : ∀ (G : Finset β) (t : ℕ), (G.card : ℝ) ≤ γ ^ t₀ * M →
      ((G.powerset.filter Free).card : ℝ) ≤ (2 : ℝ) ^ (γ ^ t₀ * M) * ∏ s ∈ Ico t₀ t, B s := by
    intro G t hG
    have h1 : ((G.powerset.filter Free).card : ℝ) ≤ (2 : ℝ) ^ (G.card : ℝ) := by
      rw [Real.rpow_natCast]
      have := (Finset.card_filter_le G.powerset Free).trans (Finset.card_powerset G).le
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ (G.card : ℝ) ≤ (2 : ℝ) ^ (γ ^ t₀ * M) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hG
    calc _ ≤ (2 : ℝ) ^ (γ ^ t₀ * M) := h1.trans h2
      _ = (2 : ℝ) ^ (γ ^ t₀ * M) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hprod t) (by positivity)
  intro t
  induction t with
  | zero =>
    intro G _ hG
    apply triv G 0
    calc (G.card : ℝ) ≤ γ ^ 0 * M := hG
      _ ≤ γ ^ t₀ * M := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hγ.le (Nat.zero_le _)) hM.le
  | succ t ih =>
    intro G hGU hG
    by_cases hle : (G.card : ℝ) ≤ γ ^ t * M
    · calc _ ≤ (2 : ℝ) ^ (γ ^ t₀ * M) * ∏ s ∈ Ico t₀ t, B s := ih G hGU hle
        _ ≤ (2 : ℝ) ^ (γ ^ t₀ * M) * ∏ s ∈ Ico t₀ (t + 1), B s := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rcases le_or_gt t₀ t with h | h
          · rw [Finset.prod_Ico_succ_top h]
            exact le_mul_of_one_le_right (zero_le_one.trans (hprod t)) (hB t h)
          · rw [Finset.Ico_eq_empty_of_le h.le, Finset.Ico_eq_empty_of_le (by omega)]
    push Not at hle
    rcases lt_or_ge t t₀ with h | h
    · apply triv G (t + 1)
      exact hG.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hγ.le (by omega)) hM.le)
    obtain ⟨F, hFcard, hFC, hcover⟩ := split G t hGU h hle hG
    have hsub : G.powerset.filter Free ⊆ F.biUnion (fun C => C.powerset.filter Free) := by
      intro I hI
      rw [Finset.mem_filter, Finset.mem_powerset] at hI
      obtain ⟨C, hC, hIC⟩ := hcover I hI.1 hI.2
      exact Finset.mem_biUnion.mpr
        ⟨C, hC, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIC, hI.2⟩⟩
    set P := (2 : ℝ) ^ (γ ^ t₀ * M) * ∏ s ∈ Ico t₀ t, B s with hP_def
    have hP : 0 ≤ P := mul_nonneg (by positivity) (zero_le_one.trans (hprod t))
    calc ((G.powerset.filter Free).card : ℝ)
        ≤ ∑ C ∈ F, ((C.powerset.filter Free).card : ℝ) := by
          have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
          exact_mod_cast this
      _ ≤ ∑ C ∈ F, P := Finset.sum_le_sum (fun C hC =>
          ih C ((hFC C hC).1.trans hGU) (hFC C hC).2)
      _ = F.card * P := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ B t * P := mul_le_mul_of_nonneg_right hFcard hP
      _ = _ := by rw [Finset.prod_Ico_succ_top h, hP_def]; ring

/-- `∑_{s < T} 1 / (s + 1) ^ 2 ≤ 2 - 2 / (T + 1)`. -/
lemma sum_inv_sq_le (T : ℕ) :
    ∑ s ∈ range T, (((s : ℝ) + 1) ^ 2)⁻¹ ≤ 2 - 2 / ((T : ℝ) + 1) := by
  induction T with
  | zero => norm_num
  | succ T ih =>
    rw [Finset.sum_range_succ]
    have hT : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    have key : (((T : ℝ) + 1) ^ 2)⁻¹ ≤ 2 / ((T : ℝ) + 1) - 2 / (((T + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_sub_div _ _ hT.ne' (by positivity), inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast at key ⊢
    linarith

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos59_erdos_59_variants_big_o_R1.H1 := by
  classical
  intro h1 h2 h3 k H hcyc α A hα hA hex
  set eH := H.edgeSet.ncard with heH_def
  have heH : 2 ≤ eH := two_le_ncard_edgeSet hcyc
  have heHpos : (0 : ℝ) < eH := by exact_mod_cast (show 0 < eH by omega)
  have heH1 : (1 : ℝ) ≤ eH := by exact_mod_cast (show 1 ≤ eH by omega)
  obtain ⟨δ₀, hδ₀, hcont⟩ := h1 eH (2 ^ (2 * eH + 3)) heH (by positivity)
  set δ := min δ₀ (1 / 2) with hδ_def
  have hδpos : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδhalf : δ ≤ 1 / 2 := min_le_right _ _
  have hδle : δ ≤ δ₀ := min_le_left _ _
  have h1δ : 0 < 1 - δ := by linarith
  set γ := 1 / (1 - δ) with hγ_def
  have hγ : 1 < γ := by rw [hγ_def, lt_div_iff₀ h1δ]; linarith
  have hγδ : (1 - δ) * γ = 1 := by rw [hγ_def]; field_simp
  have hlogγ : 0 < Real.log γ := Real.log_pos hγ
  have hcond := h2 k H hcyc α A hA hex
  obtain ⟨t₀, n₀, hss⟩ := h3 k H hcyc α A γ hα hA hγ hex hcond
  set t₁ := max t₀ eH with ht₁_def
  set n₁ := max n₀ 1 with hn₁_def
  set L : ℝ := 2 * eH * (4 + Real.log γ) with hL_def
  have hL : 0 ≤ L := by positivity
  set D : ℝ := γ ^ t₁ + L / Real.log 2 with hD_def
  have hD : 0 < D := by
    have : 0 ≤ L / Real.log 2 := div_nonneg hL (Real.log_pos (by norm_num)).le
    have : 0 < γ ^ t₁ := pow_pos (by linarith) _
    linarith
  set Cst : ℝ := D * A + (n₁ : ℝ) ^ 2 + 1 with hCst_def
  have hCst : 0 < Cst := by positivity
  refine ⟨Cst, hCst, fun n => ?_⟩
  have hnpow : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg n) α
  by_cases hn : n₁ ≤ n
  swap
  · -- small `n`: at most `2 ^ (n choose 2)` graphs
    push Not at hn
    have hchoose : ((n.choose 2 : ℕ) : ℝ) ≤ Cst * (n : ℝ) ^ α := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · have h0 : Nat.choose 0 2 = 0 := rfl
        rw [h0, Nat.cast_zero]
        exact mul_nonneg hCst.le (Real.rpow_nonneg le_rfl α)
      · have hone : (1 : ℝ) ≤ (n : ℝ) ^ α :=
          Real.one_le_rpow (by exact_mod_cast hpos) hα.le
        have h1 : ((n.choose 2 : ℕ) : ℝ) ≤ (n₁ : ℝ) ^ 2 := by
          have := OMA.R_Erdos59_erdos_59_variants_big_o_R1.choose_two_le_sq n
          have h2 : n ^ 2 ≤ n₁ ^ 2 := Nat.pow_le_pow_left hn.le 2
          exact_mod_cast this.trans h2
        have h3 : (n₁ : ℝ) ^ 2 ≤ Cst := by
          have : 0 ≤ D * A := (mul_pos hD hA).le
          linarith
        calc ((n.choose 2 : ℕ) : ℝ) ≤ Cst := h1.trans h3
          _ = Cst * 1 := (mul_one _).symm
          _ ≤ Cst * (n : ℝ) ^ α := mul_le_mul_of_nonneg_left hone hCst.le
    calc (Erdos59.numFree H n : ℝ) ≤ (2 : ℝ) ^ (n.choose 2 : ℕ) := by
          exact_mod_cast OMA.R_Erdos59_erdos_59_variants_big_o_R1.numFree_le H n
      _ = (2 : ℝ) ^ ((n.choose 2 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hchoose
  -- large `n`
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  set M : ℝ := A * (n : ℝ) ^ α with hM_def
  have hM : 0 < M := mul_pos hA (Real.rpow_pos_of_pos hnpos α)
  set U := (⊤ : SimpleGraph (Fin n)).edgeFinset with hU_def
  set P : Finset (Sym2 (Fin n)) → Prop := fun I => ¬ ∃ φ : Fin k → Fin n,
    Function.Injective φ ∧ ∀ a b, H.Adj a b → s(φ a, φ b) ∈ I with hP_def
  set base : ℕ → ℝ := fun s => Real.exp 1 * γ ^ (s + 1) * ((s : ℝ) + 1) ^ 3 / eH with hbase_def
  have hbase_pos : ∀ s, 0 < base s := fun s => by
    simp only [hbase_def]
    have : 0 < γ := by linarith
    positivity
  set B : ℕ → ℝ := fun s => base s ^ ((eH : ℝ) * M / ((s : ℝ) + 1) ^ 3) with hB_def
  have hs3 : ∀ s : ℕ, eH ≤ s → (eH : ℝ) ≤ ((s : ℝ) + 1) ^ 3 := by
    intro s hs
    have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
    calc (eH : ℝ) ≤ (s : ℝ) + 1 := by
          have : (eH : ℝ) ≤ s := by exact_mod_cast hs
          linarith
      _ ≤ ((s : ℝ) + 1) ^ 3 := le_self_pow₀ hs1 (by norm_num)
  have hB : ∀ s, t₁ ≤ s → 1 ≤ B s := by
    intro s hs
    have hsE : eH ≤ s := le_trans (le_max_right _ _) hs
    apply Real.one_le_rpow _ (by positivity)
    have hdiv : 1 ≤ ((s : ℝ) + 1) ^ 3 / eH := (one_le_div heHpos).mpr (hs3 s hsE)
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hg : 1 ≤ γ ^ (s + 1) := one_le_pow₀ hγ.le
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ Real.exp 1 * γ ^ (s + 1) * (((s : ℝ) + 1) ^ 3 / eH) := by gcongr
      _ = base s := by simp only [hbase_def]; ring
  have hsplit : ∀ (G : Finset (Sym2 (Fin n))) (s : ℕ), G ⊆ U → t₁ ≤ s → γ ^ s * M < G.card →
      (G.card : ℝ) ≤ γ ^ (s + 1) * M →
      ∃ F : Finset (Finset (Sym2 (Fin n))), (F.card : ℝ) ≤ B s ∧
        (∀ C ∈ F, C ⊆ G ∧ (C.card : ℝ) ≤ γ ^ s * M) ∧ ∀ I ⊆ G, P I → ∃ C ∈ F, I ⊆ C := by
    intro G s hGU hs hlo hhi
    have hs0 : t₀ ≤ s := le_trans (le_max_left _ _) hs
    have hsE : eH ≤ s := le_trans (le_max_right _ _) hs
    have hdiag : ∀ e ∈ G, ¬ e.IsDiag := fun e he => by
      have := hGU he
      rw [SimpleGraph.mem_edgeFinset] at this
      exact SimpleGraph.not_isDiag_of_mem_edgeSet _ this
    obtain ⟨Cs, hne, hcopies, hdeg⟩ := hss n s hn0 hs0 G hdiag hlo hhi
    set τ : ℝ := M / ((s : ℝ) + 1) ^ 3 / G.card with hτ_def
    have hγs : 1 ≤ γ ^ s := one_le_pow₀ hγ.le
    have hGpos : (0 : ℝ) < G.card := lt_of_le_of_lt (by positivity) hlo
    have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
    have hMle : M / ((s : ℝ) + 1) ^ 3 ≤ M := div_le_self hM.le (one_le_pow₀ hs1)
    have hτpos : 0 < τ := by positivity
    have hτlt : τ < 1 := by
      rw [hτ_def, div_lt_one hGpos]
      calc M / ((s : ℝ) + 1) ^ 3 ≤ M := hMle
        _ ≤ γ ^ s * M := le_mul_of_one_le_left hM.le hγs
        _ < G.card := hlo
    obtain ⟨f, hf, hfcov⟩ := hcont (Sym2 (Fin n)) G Cs τ hne
      (fun E hE => ⟨(hcopies E hE).1, by
        obtain ⟨φ, hφ, hEφ⟩ := (hcopies E hE).2
        exact copy_card H E φ hφ hEφ⟩)
      hτpos hτlt (fun S hS1 hS2 => hdeg S hS1 hS2)
    set x : ℝ := (eH : ℝ) * τ * G.card with hx_def
    have hx : x = (eH : ℝ) * M / ((s : ℝ) + 1) ^ 3 := by
      rw [hx_def, hτ_def]
      field_simp
    have hxpos : 0 < x := by rw [hx]; positivity
    have hxG : x ≤ G.card := by
      rw [hx]
      calc (eH : ℝ) * M / ((s : ℝ) + 1) ^ 3 ≤ M := by
            rw [div_le_iff₀ (by positivity)]
            have := mul_le_mul_of_nonneg_right (hs3 s hsE) hM.le
            linarith
        _ ≤ γ ^ s * M := le_mul_of_one_le_left hM.le hγs
        _ ≤ G.card := hlo.le
    refine ⟨(G.powerset.filter (fun T => (T.card : ℝ) ≤ x)).image f, ?_, ?_, ?_⟩
    · calc (((G.powerset.filter (fun T => (T.card : ℝ) ≤ x)).image f).card : ℝ)
          ≤ ((G.powerset.filter (fun T => (T.card : ℝ) ≤ x)).card : ℝ) := by
            exact_mod_cast Finset.card_image_le
        _ ≤ (Real.exp 1 * G.card / x) ^ x := card_small_subsets_le G x hxpos hxG
        _ ≤ B s := by
            simp only [hB_def]
            rw [← hx]
            apply Real.rpow_le_rpow (by positivity) _ hxpos.le
            have e1 : Real.exp 1 * G.card / x =
                (Real.exp 1 * ((s : ℝ) + 1) ^ 3 / (eH * M)) * G.card := by
              rw [hx]; field_simp
            have e2 : base s = (Real.exp 1 * ((s : ℝ) + 1) ^ 3 / (eH * M)) * (γ ^ (s + 1) * M) := by
              simp only [hbase_def]; field_simp
            rw [e1, e2]
            exact mul_le_mul_of_nonneg_left hhi (by positivity)
    · intro C hC
      obtain ⟨T, -, rfl⟩ := Finset.mem_image.mp hC
      refine ⟨(hf T).1, ?_⟩
      calc ((f T).card : ℝ) ≤ (1 - δ₀) * G.card := (hf T).2
        _ ≤ (1 - δ) * G.card := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        _ ≤ (1 - δ) * (γ ^ (s + 1) * M) := mul_le_mul_of_nonneg_left hhi h1δ.le
        _ = γ ^ s * M := by rw [pow_succ]; linear_combination (γ ^ s * M) * hγδ
    · intro I hIG hPI
      have hind : ∀ e ∈ Cs, ¬ e ⊆ I := by
        intro E hE hEI
        obtain ⟨φ, hφ, hEφ⟩ := (hcopies E hE).2
        exact hPI ⟨φ, hφ, fun a b hab => hEI ((hEφ _).mpr ⟨a, b, hab, rfl⟩)⟩
      obtain ⟨T, hTI, hTcard, hIf⟩ := hfcov I hIG hind
      exact ⟨f T, Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (hTI.trans hIG), hTcard⟩, rfl⟩, hIf⟩
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt ((U.card : ℝ) / M) hγ
  have hUT : (U.card : ℝ) ≤ γ ^ T * M := ((div_lt_iff₀ hM).mp hT).le
  have hcount := tree_count U P γ M hγ hM t₁ B hB hsplit T U subset_rfl hUT
  have hprodB : ∏ s ∈ Ico t₁ T, B s ≤ Real.exp (L * M) := by
    have hBexp : ∀ s ∈ Ico t₁ T, B s =
        Real.exp ((eH : ℝ) * M / ((s : ℝ) + 1) ^ 3 * Real.log (base s)) := by
      intro s _
      simp only [hB_def]
      rw [Real.rpow_def_of_pos (hbase_pos s), mul_comm]
    rw [Finset.prod_congr rfl hBexp, ← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hterm : ∀ s ∈ Ico t₁ T, (eH : ℝ) * M / ((s : ℝ) + 1) ^ 3 * Real.log (base s) ≤
        (eH : ℝ) * M * (4 + Real.log γ) * (((s : ℝ) + 1) ^ 2)⁻¹ := by
      intro s _
      have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
      have hs0 : (0 : ℝ) < (s : ℝ) + 1 := by linarith
      have hlog : Real.log (base s) ≤ ((s : ℝ) + 1) * (4 + Real.log γ) := by
        have hb : base s ≤ Real.exp 1 * γ ^ (s + 1) * ((s : ℝ) + 1) ^ 3 := by
          simp only [hbase_def]
          have : 0 < γ := by linarith
          exact div_le_self (by positivity) heH1
        have hγ0 : 0 < γ := by linarith
        calc Real.log (base s) ≤ Real.log (Real.exp 1 * γ ^ (s + 1) * ((s : ℝ) + 1) ^ 3) :=
              Real.log_le_log (hbase_pos s) hb
          _ = 1 + ((s + 1 : ℕ) : ℝ) * Real.log γ + 3 * Real.log ((s : ℝ) + 1) := by
              rw [Real.log_mul (by positivity) (by positivity),
                Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow,
                Real.log_pow]
              push_cast
              ring
          _ ≤ ((s : ℝ) + 1) * (4 + Real.log γ) := by
              have := Real.log_le_sub_one_of_pos hs0
              push_cast
              nlinarith
      calc (eH : ℝ) * M / ((s : ℝ) + 1) ^ 3 * Real.log (base s)
          ≤ (eH : ℝ) * M / ((s : ℝ) + 1) ^ 3 * (((s : ℝ) + 1) * (4 + Real.log γ)) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = (eH : ℝ) * M * (4 + Real.log γ) * (((s : ℝ) + 1) ^ 2)⁻¹ := by
            field_simp
    calc ∑ s ∈ Ico t₁ T, (eH : ℝ) * M / ((s : ℝ) + 1) ^ 3 * Real.log (base s)
        ≤ ∑ s ∈ Ico t₁ T, (eH : ℝ) * M * (4 + Real.log γ) * (((s : ℝ) + 1) ^ 2)⁻¹ :=
          Finset.sum_le_sum hterm
      _ = (eH : ℝ) * M * (4 + Real.log γ) * ∑ s ∈ Ico t₁ T, (((s : ℝ) + 1) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]
      _ ≤ (eH : ℝ) * M * (4 + Real.log γ) * 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc ∑ s ∈ Ico t₁ T, (((s : ℝ) + 1) ^ 2)⁻¹
              ≤ ∑ s ∈ range T, (((s : ℝ) + 1) ^ 2)⁻¹ := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro s hs
                  exact Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2
                · intro _ _ _; positivity
            _ ≤ 2 - 2 / ((T : ℝ) + 1) := sum_inv_sq_le T
            _ ≤ 2 := by
                have : 0 ≤ 2 / ((T : ℝ) + 1) := by positivity
                linarith
      _ = L * M := by rw [hL_def]; ring
  have hfinal : (2 : ℝ) ^ (γ ^ t₁ * M) * Real.exp (L * M) = (2 : ℝ) ^ (D * M) := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos, ← Real.exp_add, hD_def]
    congr 1
    field_simp
  calc (Erdos59.numFree H n : ℝ)
      ≤ ((U.powerset.filter P).card : ℝ) := numFree_le_count H P (fun I => Iff.rfl)
    _ ≤ (2 : ℝ) ^ (γ ^ t₁ * M) * ∏ s ∈ Ico t₁ T, B s := hcount
    _ ≤ (2 : ℝ) ^ (γ ^ t₁ * M) * Real.exp (L * M) :=
        mul_le_mul_of_nonneg_left hprodB (by positivity)
    _ = (2 : ℝ) ^ (D * M) := hfinal
    _ ≤ (2 : ℝ) ^ (Cst * (n : ℝ) ^ α) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [hM_def, hCst_def]
        have : 0 ≤ ((n₁ : ℝ) ^ 2 + 1) * (n : ℝ) ^ α := by positivity
        have e : (D * A + (n₁ : ℝ) ^ 2 + 1) * (n : ℝ) ^ α =
            D * (A * (n : ℝ) ^ α) + ((n₁ : ℝ) ^ 2 + 1) * (n : ℝ) ^ α := by ring
        linarith

end OMA.R_Erdos59_erdos_59_variants_big_o_R1_H1_R1
