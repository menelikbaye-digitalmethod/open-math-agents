import OMAStatements.S_mo_508336
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.R_mo_508336_R1

open OMA.S_mo_508336

/-!
# Reduction of `mo-508336` (1-Dimension Reduction of Erdős Problem 86)

We prove an exact reduction (`main ↔ H1 ∧ H2`) of the cyclic three-layer `C_4`-free density
conjecture by:
1. Computing the exact ambient edge count `(cyclicGraph A).edgeSet.ncard = 2 * N * A.card`
   for `0 < N`.
2. Proving the unconditional bipartite Kővári–Sós–Turán `C_4`-free inequality
   `E^2 ≤ 2 * N * (N * (N - 1) + E)` for every `C_4`-free subgraph `H ≤ cyclicGraph A`.
3. Unconditionally resolving the entire dense regime `2 * N ≤ n^2` for `n ≥ ⌈1 / ε⌉ + 1`
   (the exact sharp Kővári–Sós–Turán threshold).
4. Proving that for Sidon offset sets `A`, each individual bipartite layer pair is `C_4`-free
   with exact density `1 / 2` (formalizing the observation of `@perturbedmuffin` in note #576143),
   and splitting the remaining sparse regime `n^2 < 2 * N` into Sidon offset sets (`H1`) and
   non-Sidon offset sets (`H2`).
-/

/-- Adjacency between layer 2 and layer 1 in `cyclicGraph A`. -/
lemma cyclicGraph_adj_layer2 {N : ℕ} (A : Finset (ZMod N)) (y x : ZMod N) :
    (cyclicGraph A).Adj (2, y) (1, x) ↔ ∃ a ∈ A, x = y - a := by
  simp [cyclicGraph, SimpleGraph.fromRel_adj]

/-- Adjacency between layer 0 and layer 1 in `cyclicGraph A`. -/
lemma cyclicGraph_adj_layer0 {N : ℕ} (A : Finset (ZMod N)) (y x : ZMod N) :
    (cyclicGraph A).Adj (0, y) (1, x) ↔ ∃ a ∈ A, x = y + a := by
  simp [cyclicGraph, SimpleGraph.fromRel_adj]

/-- Every edge of `cyclicGraph A` connects layer 1 to layer 0 or layer 2. -/
lemma cyclicGraph_adj_bipartite {N : ℕ} {A : Finset (ZMod N)} {u v : Fin 3 × ZMod N}
    (h : (cyclicGraph A).Adj u v) :
    (u.1 = 1 ∧ (v.1 = 0 ∨ v.1 = 2)) ∨ ((u.1 = 0 ∨ u.1 = 2) ∧ v.1 = 1) := by
  rw [cyclicGraph, SimpleGraph.fromRel_adj] at h
  rcases h with ⟨_, ⟨hv, ⟨hu, _⟩ | ⟨hu, _⟩⟩ | ⟨hu, ⟨hv, _⟩ | ⟨hv, _⟩⟩⟩
  · exact Or.inr ⟨Or.inr hu, hv⟩
  · exact Or.inr ⟨Or.inl hu, hv⟩
  · exact Or.inl ⟨hu, Or.inr hv⟩
  · exact Or.inl ⟨hu, Or.inl hv⟩

/-- Canonical encoding of edges between `{0, 2} × ZMod N` and `{1} × ZMod N` is injective. -/
lemma edgeMap_injective {N : ℕ} :
    Function.Injective (fun q : (Bool × ZMod N) × ZMod N =>
      s(((if q.1.1 then (2 : Fin 3) else 0), q.1.2), ((1 : Fin 3), q.2))) := by
  rintro ⟨⟨b₁, y₁⟩, x₁⟩ ⟨⟨b₂, y₂⟩, x₂⟩ h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
  · simp only [Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨hb, hy⟩
    rcases h2 with ⟨_, hx⟩
    have hb' : b₁ = b₂ := by
      cases b₁ <;> cases b₂ <;> simp_all
    subst hb' hy hx
    rfl
  · simp only [Prod.mk.injEq] at h1
    cases b₁ <;> simp at h1

/-- Edge set of any subgraph `H ≤ cyclicGraph A` as an injective image of ordered pairs. -/
lemma edgeSet_eq_image {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    {H : SimpleGraph (Fin 3 × ZMod N)} (hH : H ≤ cyclicGraph A) :
    letI := Classical.decRel H.Adj
    H.edgeSet =
      (fun q : (Bool × ZMod N) × ZMod N =>
        s(((if q.1.1 then (2 : Fin 3) else 0), q.1.2), ((1 : Fin 3), q.2))) ''
      (↑(Finset.univ.filter (fun q : (Bool × ZMod N) × ZMod N =>
        H.Adj ((if q.1.1 then (2 : Fin 3) else 0), q.1.2) ((1 : Fin 3), q.2))) : Set _) := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    constructor
    · intro he
      rw [SimpleGraph.mem_edgeSet] at he
      rcases cyclicGraph_adj_bipartite (hH he) with ⟨hu1, hv0 | hv2⟩ | ⟨hu0 | hu2, hv1⟩
      · refine ⟨((false, v.2), u.2), ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true,
            ↓reduceIte]
          have hv : (0, v.2) = v := Prod.ext hv0.symm rfl
          have hu : (1, u.2) = u := Prod.ext hu1.symm rfl
          rw [hv, hu]
          exact he.symm
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hv : (0, v.2) = v := Prod.ext hv0.symm rfl
          have hu : (1, u.2) = u := Prod.ext hu1.symm rfl
          rw [hv, hu, Sym2.eq_swap]
      · refine ⟨((true, v.2), u.2), ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte]
          have hv : (2, v.2) = v := Prod.ext hv2.symm rfl
          have hu : (1, u.2) = u := Prod.ext hu1.symm rfl
          rw [hv, hu]
          exact he.symm
        · simp only [↓reduceIte]
          have hv : (2, v.2) = v := Prod.ext hv2.symm rfl
          have hu : (1, u.2) = u := Prod.ext hu1.symm rfl
          rw [hv, hu, Sym2.eq_swap]
      · refine ⟨((false, u.2), v.2), ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Bool.false_eq_true,
            ↓reduceIte]
          have hu : (0, u.2) = u := Prod.ext hu0.symm rfl
          have hv : (1, v.2) = v := Prod.ext hv1.symm rfl
          rw [hu, hv]
          exact he
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hu : (0, u.2) = u := Prod.ext hu0.symm rfl
          have hv : (1, v.2) = v := Prod.ext hv1.symm rfl
          rw [hu, hv]
      · refine ⟨((true, u.2), v.2), ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, ↓reduceIte]
          have hu : (2, u.2) = u := Prod.ext hu2.symm rfl
          have hv : (1, v.2) = v := Prod.ext hv1.symm rfl
          rw [hu, hv]
          exact he
        · simp only [↓reduceIte]
          have hu : (2, u.2) = u := Prod.ext hu2.symm rfl
          have hv : (1, v.2) = v := Prod.ext hv1.symm rfl
          rw [hu, hv]
    · rintro ⟨⟨⟨b, y⟩, x⟩, hmem, heq⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rw [← heq]
      exact hmem

/-- Edge count of any subgraph `H ≤ cyclicGraph A` equals the sum of degrees in `{0, 2} × ZMod N`. -/
lemma edgeSet_ncard_eq_sum_deg {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    {H : SimpleGraph (Fin 3 × ZMod N)} (hH : H ≤ cyclicGraph A) :
    letI := Classical.decRel H.Adj
    H.edgeSet.ncard =
      ∑ p : Bool × ZMod N,
        (Finset.univ.filter (fun x : ZMod N =>
          H.Adj ((if p.1 then (2 : Fin 3) else 0), p.2) ((1 : Fin 3), x))).card := by
  classical
  rw [edgeSet_eq_image hH, Set.ncard_image_of_injective _ edgeMap_injective, Set.ncard_coe_finset]
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.card_filter]

/-- Exact ambient edge count: `(cyclicGraph A).edgeSet.ncard = 2 * N * A.card` for `0 < N`. -/
lemma cyclicGraph_edgeSet_ncard {N : ℕ} [NeZero N] (A : Finset (ZMod N)) :
    (cyclicGraph A).edgeSet.ncard = 2 * N * A.card := by
  classical
  rw [edgeSet_ncard_eq_sum_deg (le_refl _)]
  have hdeg : ∀ p : Bool × ZMod N,
      (Finset.univ.filter (fun x : ZMod N =>
        (cyclicGraph A).Adj ((if p.1 then (2 : Fin 3) else 0), p.2) ((1 : Fin 3), x))).card =
      A.card := by
    rintro ⟨b, y⟩
    cases b
    · have hset :
          Finset.univ.filter (fun x : ZMod N => (cyclicGraph A).Adj (0, y) (1, x)) =
          A.image (fun a => y + a) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          cyclicGraph_adj_layer0, eq_comm]
      simpa [hset] using Finset.card_image_of_injective A (add_right_injective y)
    · have hset :
          Finset.univ.filter (fun x : ZMod N => (cyclicGraph A).Adj (2, y) (1, x)) =
          A.image (fun a => y - a) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          cyclicGraph_adj_layer2, eq_comm]
      simpa [hset] using Finset.card_image_of_injective A (sub_right_injective (b := y))
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
    ZMod.card, smul_eq_mul]

/-- In a `C_4`-free graph `H`, two distinct vertices in `{0, 2} × ZMod N` cannot share two distinct
neighbors in `{1} × ZMod N`. -/
lemma no_two_common_neighbors {N : ℕ} {H : SimpleGraph (Fin 3 × ZMod N)}
    (hfree : (SimpleGraph.cycleGraph 4).Free H)
    {p₁ p₂ : Bool × ZMod N} {x₁ x₂ : ZMod N} (hp : p₁ ≠ p₂) (hx : x₁ ≠ x₂)
    (h11 : H.Adj ((if p₁.1 then (2 : Fin 3) else 0), p₁.2) (1, x₁))
    (h12 : H.Adj ((if p₁.1 then (2 : Fin 3) else 0), p₁.2) (1, x₂))
    (h21 : H.Adj ((if p₂.1 then (2 : Fin 3) else 0), p₂.2) (1, x₁))
    (h22 : H.Adj ((if p₂.1 then (2 : Fin 3) else 0), p₂.2) (1, x₂)) : False := by
  let f : Fin 4 → Fin 3 × ZMod N := fun i =>
    match i with
    | ⟨0, _⟩ => (1, x₁)
    | ⟨1, _⟩ => ((if p₁.1 then (2 : Fin 3) else 0), p₁.2)
    | ⟨2, _⟩ => (1, x₂)
    | ⟨3, _⟩ => ((if p₂.1 then (2 : Fin 3) else 0), p₂.2)
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [f, Prod.mk.injEq] at hij ⊢
    · cases hb : p₁.1 <;> simp [hb] at hij
    · exact absurd hij.2 hx
    · cases hb : p₂.1 <;> simp [hb] at hij
    · cases hb : p₁.1 <;> simp [hb] at hij
    · cases hb : p₁.1 <;> simp [hb] at hij
    · rcases p₁ with ⟨b₁, y₁⟩
      rcases p₂ with ⟨b₂, y₂⟩
      rcases hij with ⟨hb, hy⟩
      have hb' : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all
      exact absurd (Prod.ext hb' hy) hp
    · exact absurd hij.2.symm hx
    · cases hb : p₁.1 <;> simp [hb] at hij
    · cases hb : p₂.1 <;> simp [hb] at hij
    · cases hb : p₂.1 <;> simp [hb] at hij
    · rcases p₁ with ⟨b₁, y₁⟩
      rcases p₂ with ⟨b₂, y₂⟩
      rcases hij with ⟨hb, hy⟩
      have hb' : b₂ = b₁ := by cases b₁ <;> cases b₂ <;> simp_all
      exact absurd (Prod.ext hb'.symm hy.symm) hp
    · cases hb : p₂.1 <;> simp [hb] at hij
  have hf_adj : ∀ {i j : Fin 4}, (SimpleGraph.cycleGraph 4).Adj i j → H.Adj (f i) (f j) := by
    intro i j hadj
    fin_cases i <;> fin_cases j
    all_goals
      try (exfalso; revert hadj; decide)
    · exact h11.symm
    · exact h21.symm
    · exact h11
    · exact h12
    · exact h12.symm
    · exact h22.symm
    · exact h21
    · exact h22
  exact hfree ⟨⟨⟨f, hf_adj⟩, hf_inj⟩⟩

/-- Cherry double-counting bound for `C_4`-free subgraphs of `cyclicGraph A`. -/
lemma sum_deg_mul_sub_one_le {N : ℕ} [NeZero N] {H : SimpleGraph (Fin 3 × ZMod N)}
    (hfree : (SimpleGraph.cycleGraph 4).Free H) :
    letI := Classical.decRel H.Adj
    ∑ p : Bool × ZMod N,
      (Finset.univ.filter (fun x : ZMod N =>
        H.Adj ((if p.1 then (2 : Fin 3) else 0), p.2) (1, x))).card *
      ((Finset.univ.filter (fun x : ZMod N =>
        H.Adj ((if p.1 then (2 : Fin 3) else 0), p.2) (1, x))).card - 1) ≤
      N * (N - 1) := by
  classical
  let nbhd : Bool × ZMod N → Finset (ZMod N) := fun p =>
    Finset.univ.filter (fun x : ZMod N =>
      H.Adj ((if p.1 then (2 : Fin 3) else 0), p.2) (1, x))
  have hoff_card : ∀ p : Bool × ZMod N,
      (nbhd p).card * ((nbhd p).card - 1) = (nbhd p).offDiag.card := by
    intro p
    rw [Finset.offDiag_card, Nat.mul_sub_one]
  calc
    ∑ p : Bool × ZMod N, (nbhd p).card * ((nbhd p).card - 1)
        = ∑ p : Bool × ZMod N, (nbhd p).offDiag.card := by
          refine Finset.sum_congr rfl fun p _ => hoff_card p
    _ = ∑ p : Bool × ZMod N,
          ∑ q ∈ (Finset.univ : Finset (ZMod N)).offDiag,
            if q ∈ (nbhd p).offDiag then 1 else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.card_filter]
          congr 1
          ext q
          simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and]
          tauto
    _ = ∑ q ∈ (Finset.univ : Finset (ZMod N)).offDiag,
          ∑ p : Bool × ZMod N, if q ∈ (nbhd p).offDiag then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ q ∈ (Finset.univ : Finset (ZMod N)).offDiag, 1 := by
          refine Finset.sum_le_sum fun q hq => ?_
          rw [← Finset.card_filter]
          refine Finset.card_le_one.mpr ?_
          intro p₁ hp₁ p₂ hp₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag, nbhd] at hp₁ hp₂
          by_contra hpne
          exact no_two_common_neighbors hfree hpne hp₁.2.2 hp₁.1 hp₁.2.1 hp₂.1 hp₂.2.1
    _ = (Finset.univ : Finset (ZMod N)).offDiag.card := by simp
    _ = N * (N - 1) := by
          rw [Finset.offDiag_card, Finset.card_univ, ZMod.card, Nat.mul_sub_one]

/-- Real Cauchy–Schwarz inequality on a finite set. -/
lemma sq_sum_le_card_mul_sum_sq_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- Unconditional bipartite Kővári–Sós–Turán bound for `C_4`-free subgraphs of `cyclicGraph A`. -/
lemma kst_bound {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    {H : SimpleGraph (Fin 3 × ZMod N)} (hH : H ≤ cyclicGraph A)
    (hfree : (SimpleGraph.cycleGraph 4).Free H) :
    (H.edgeSet.ncard : ℝ) ^ 2 ≤
      2 * (N : ℝ) * ((N : ℝ) ^ 2 + (H.edgeSet.ncard : ℝ)) := by
  classical
  let deg : Bool × ZMod N → ℕ := fun p =>
    (Finset.univ.filter (fun x : ZMod N =>
      H.Adj ((if p.1 then (2 : Fin 3) else 0), p.2) (1, x))).card
  have hE : H.edgeSet.ncard = ∑ p : Bool × ZMod N, deg p := edgeSet_ncard_eq_sum_deg hH
  have hcs := sq_sum_le_card_mul_sum_sq_real (Finset.univ : Finset (Bool × ZMod N))
    (fun p => (deg p : ℝ))
  have hcard : ((Finset.univ : Finset (Bool × ZMod N)).card : ℝ) = 2 * (N : ℝ) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, ZMod.card]
    push_cast
    rfl
  have hsq_nat : ∑ p : Bool × ZMod N, deg p ^ 2 ≤ N * (N - 1) + H.edgeSet.ncard := by
    have hsplit : ∑ p : Bool × ZMod N, deg p ^ 2 =
        (∑ p : Bool × ZMod N, deg p * (deg p - 1)) + ∑ p : Bool × ZMod N, deg p := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      cases hd : deg p with
      | zero => simp
      | succ k => simp [sq]; ring
    rw [hsplit, ← hE]
    exact Nat.add_le_add_right (sum_deg_mul_sub_one_le hfree) _
  have hNsq : (N * (N - 1) : ℕ) ≤ N ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left N (Nat.sub_le N 1)
  have hsq_real : ∑ p : Bool × ZMod N, (deg p : ℝ) ^ 2 ≤
      (N : ℝ) ^ 2 + (H.edgeSet.ncard : ℝ) := by
    have h1 : (∑ p : Bool × ZMod N, deg p ^ 2 : ℕ) ≤ N ^ 2 + H.edgeSet.ncard :=
      hsq_nat.trans (Nat.add_le_add_right hNsq _)
    have h2 : ((∑ p : Bool × ZMod N, deg p ^ 2 : ℕ) : ℝ) ≤
        ((N ^ 2 + H.edgeSet.ncard : ℕ) : ℝ) := Nat.cast_le.mpr h1
    simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_add] using h2
  have hE_real : (H.edgeSet.ncard : ℝ) = ∑ p : Bool × ZMod N, (deg p : ℝ) := by
    rw [hE, Nat.cast_sum]
  calc
    (H.edgeSet.ncard : ℝ) ^ 2
        = (∑ p : Bool × ZMod N, (deg p : ℝ)) ^ 2 := by rw [hE_real]
    _ ≤ ((Finset.univ : Finset (Bool × ZMod N)).card : ℝ) *
            ∑ p : Bool × ZMod N, (deg p : ℝ) ^ 2 := hcs
    _ = 2 * (N : ℝ) * ∑ p : Bool × ZMod N, (deg p : ℝ) ^ 2 := by rw [hcard]
    _ ≤ 2 * (N : ℝ) * ((N : ℝ) ^ 2 + (H.edgeSet.ncard : ℝ)) := by
          have h2N : (0 : ℝ) ≤ 2 * (N : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left hsq_real h2N

/-- Unconditional resolution of the entire dense regime `2 * N ≤ n^2` for `n ≥ ⌈1 / ε⌉ + 1`. -/
lemma dense_regime_bound {ε : ℝ} (hε : 0 < ε) {n N : ℕ}
    (hn : Nat.ceil (1 / ε) + 1 ≤ n) (hnN : n < N) (hdense : 2 * N ≤ n ^ 2)
    (A : Finset (ZMod N)) (hA : A.card = n)
    (H : SimpleGraph (Fin 3 × ZMod N)) (hH : H ≤ cyclicGraph A)
    (hfree : (SimpleGraph.cycleGraph 4).Free H) :
    (H.edgeSet.ncard : ℝ) ≤ (1 / 2 + ε) * ((cyclicGraph A).edgeSet.ncard : ℝ) := by
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le n) hnN
  have : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) hn
    exact Nat.cast_pos.mpr this
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have h_amb : ((cyclicGraph A).edgeSet.ncard : ℝ) = 2 * (N : ℝ) * (n : ℝ) := by
    rw [cyclicGraph_edgeSet_ncard, hA]
    push_cast
    rfl
  rw [h_amb]
  by_contra hlt
  push Not at hlt
  have hceil : 1 / ε < (n : ℝ) := by
    have h1 : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil (1 / ε)
    have h2 : (Nat.ceil (1 / ε) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hεn : 1 < ε * (n : ℝ) := by
    have h1 := mul_lt_mul_of_pos_left hceil hε
    rwa [mul_one_div_cancel (ne_of_gt hε)] at h1
  have hE_lb : (N : ℝ) * (n : ℝ) + 2 * (N : ℝ) < (H.edgeSet.ncard : ℝ) := by
    have h1 : 2 * (N : ℝ) < 2 * ε * (n : ℝ) * (N : ℝ) := by
      have : 2 * (1 : ℝ) < 2 * (ε * (n : ℝ)) := by linarith
      have := mul_lt_mul_of_pos_right this hN_pos
      linarith
    have h2 : (1 / 2 + ε) * (2 * (N : ℝ) * (n : ℝ)) =
        (N : ℝ) * (n : ℝ) + 2 * ε * (n : ℝ) * (N : ℝ) := by ring
    linarith
  have hNn_pos : 0 < (N : ℝ) * (n : ℝ) := mul_pos hN_pos hn_pos
  have hE_gt1 : (N : ℝ) * (n : ℝ) < (H.edgeSet.ncard : ℝ) := by linarith
  have hE_gt2 : (N : ℝ) * (n : ℝ) < (H.edgeSet.ncard : ℝ) - 2 * (N : ℝ) := by linarith
  have hprod : ((N : ℝ) * (n : ℝ)) * ((N : ℝ) * (n : ℝ)) <
      (H.edgeSet.ncard : ℝ) * ((H.edgeSet.ncard : ℝ) - 2 * (N : ℝ)) :=
    mul_lt_mul'' hE_gt1 hE_gt2 (le_of_lt hNn_pos) (le_of_lt hNn_pos)
  have hdense_real : 2 * (N : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hdense
  have hN3_le : 2 * (N : ℝ) ^ 3 ≤ ((N : ℝ) * (n : ℝ)) * ((N : ℝ) * (n : ℝ)) := by
    have hN2_nonneg : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg _
    have h := mul_le_mul_of_nonneg_left hdense_real hN2_nonneg
    linarith
  have hkst := kst_bound hH hfree
  linarith

/-- Structural justification of the Sidon split (`@perturbedmuffin`, note #576143):
for a Sidon set `A ⊆ ZMod N`, keeping only the edges between layer 0 and layer 1 yields a
`C_4`-free subgraph of `cyclicGraph A` with exact edge density `1 / 2`. -/
lemma sidon_single_layer_c4_free {N : ℕ} [NeZero N] (A : Finset (ZMod N))
    (hSidon : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ a₃ ∈ A, ∀ a₄ ∈ A,
      a₁ + a₂ = a₃ + a₄ → a₁ = a₃ ∨ a₁ = a₄) :
    ∃ H : SimpleGraph (Fin 3 × ZMod N),
      H ≤ cyclicGraph A ∧
      (SimpleGraph.cycleGraph 4).Free H ∧
      2 * H.edgeSet.ncard = (cyclicGraph A).edgeSet.ncard := by
  classical
  let H : SimpleGraph (Fin 3 × ZMod N) :=
    SimpleGraph.fromRel (fun u v => v.1 = 1 ∧ u.1 = 0 ∧ ∃ a ∈ A, v.2 = u.2 + a)
  have hH_le : H ≤ cyclicGraph A := by
    intro u v h
    rw [SimpleGraph.fromRel_adj] at h
    rw [cyclicGraph, SimpleGraph.fromRel_adj]
    refine ⟨h.1, ?_⟩
    rcases h.2 with ⟨hv, hu, ha⟩ | ⟨hu, hv, ha⟩
    · exact Or.inl ⟨hv, Or.inr ⟨hu, ha⟩⟩
    · exact Or.inr ⟨hu, Or.inr ⟨hv, ha⟩⟩
  have hH_adj : ∀ u v : Fin 3 × ZMod N, H.Adj u v →
      (u.1 = 0 ∧ v.1 = 1 ∧ ∃ a ∈ A, v.2 = u.2 + a) ∨
      (v.1 = 0 ∧ u.1 = 1 ∧ ∃ a ∈ A, u.2 = v.2 + a) := by
    intro u v h
    rw [SimpleGraph.fromRel_adj] at h
    rcases h.2 with ⟨hv, hu, ha⟩ | ⟨hu, hv, ha⟩
    · exact Or.inl ⟨hu, hv, ha⟩
    · exact Or.inr ⟨hv, hu, ha⟩
  have hH_free : (SimpleGraph.cycleGraph 4).Free H := by
    rintro ⟨f⟩
    have h01 := hH_adj (f 0) (f 1) (f.toHom.map_rel (by decide : (SimpleGraph.cycleGraph 4).Adj 0 1))
    have h12 := hH_adj (f 1) (f 2) (f.toHom.map_rel (by decide : (SimpleGraph.cycleGraph 4).Adj 1 2))
    have h23 := hH_adj (f 2) (f 3) (f.toHom.map_rel (by decide : (SimpleGraph.cycleGraph 4).Adj 2 3))
    have h30 := hH_adj (f 3) (f 0) (f.toHom.map_rel (by decide : (SimpleGraph.cycleGraph 4).Adj 3 0))
    have h02 : f 0 ≠ f 2 := fun h => by have := f.injective h; contradiction
    have h13 : f 1 ≠ f 3 := fun h => by have := f.injective h; contradiction
    rcases h01 with ⟨h0, h1, a₁, ha₁, he1⟩ | ⟨h1, h0, a₁, ha₁, he1⟩
    · rcases h12 with ⟨h1', _, _⟩ | ⟨h2, _, a₂, ha₂, he2⟩
      · omega
      · rcases h23 with ⟨_, h3, a₃, ha₃, he3⟩ | ⟨h3, _, _⟩
        · rcases h30 with ⟨h3', _, _⟩ | ⟨_, _, a₄, ha₄, he4⟩
          · omega
          · have hsum : a₁ + a₃ = a₂ + a₄ := by
              have h1' : a₁ = (f 1).2 - (f 0).2 := eq_sub_of_add_eq' he1.symm
              have h2' : a₂ = (f 1).2 - (f 2).2 := eq_sub_of_add_eq' he2.symm
              have h3' : a₃ = (f 3).2 - (f 2).2 := eq_sub_of_add_eq' he3.symm
              have h4' : a₄ = (f 3).2 - (f 0).2 := eq_sub_of_add_eq' he4.symm
              rw [h1', h2', h3', h4']
              ring
            rcases hSidon a₁ ha₁ a₃ ha₃ a₂ ha₂ a₄ ha₄ hsum with rfl | rfl
            · have hf2 : (f 0).2 = (f 2).2 := by
                have : (f 0).2 + a₁ = (f 2).2 + a₁ := by rw [← he1, ← he2]
                exact add_right_cancel this
              exact h02 (Prod.ext (by rw [h0, h2]) hf2)
            · have hf2 : (f 1).2 = (f 3).2 := by rw [he1, he4]
              exact h13 (Prod.ext (by rw [h1, h3]) hf2)
        · omega
    · rcases h12 with ⟨_, h2, a₂, ha₂, he2⟩ | ⟨h2, _, _⟩
      · rcases h23 with ⟨h2', _, _⟩ | ⟨h3, _, a₃, ha₃, he3⟩
        · omega
        · rcases h30 with ⟨_, _, a₄, ha₄, he4⟩ | ⟨_, h3', _⟩
          · have hsum : a₁ + a₃ = a₂ + a₄ := by
              have h1' : a₁ = (f 0).2 - (f 1).2 := eq_sub_of_add_eq' he1.symm
              have h2' : a₂ = (f 2).2 - (f 1).2 := eq_sub_of_add_eq' he2.symm
              have h3' : a₃ = (f 2).2 - (f 3).2 := eq_sub_of_add_eq' he3.symm
              have h4' : a₄ = (f 0).2 - (f 3).2 := eq_sub_of_add_eq' he4.symm
              rw [h1', h2', h3', h4']
              ring
            rcases hSidon a₁ ha₁ a₃ ha₃ a₂ ha₂ a₄ ha₄ hsum with rfl | rfl
            · have hf2 : (f 0).2 = (f 2).2 := by rw [he1, he2]
              exact h02 (Prod.ext (by rw [h0, h2]) hf2)
            · have hf2 : (f 1).2 = (f 3).2 := by
                have : (f 1).2 + a₁ = (f 3).2 + a₁ := by rw [← he1, ← he4]
                exact add_right_cancel this
              exact h13 (Prod.ext (by rw [h1, h3]) hf2)
          · omega
      · omega
  have hH_card : H.edgeSet.ncard = N * A.card := by
    rw [edgeSet_ncard_eq_sum_deg hH_le, Fintype.sum_prod_type]
    have hfalse : ∀ y : ZMod N,
        (Finset.univ.filter (fun x : ZMod N => H.Adj (0, y) (1, x))).card = A.card := by
      intro y
      have hset :
          Finset.univ.filter (fun x : ZMod N => H.Adj (0, y) (1, x)) =
          A.image (fun a => y + a) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hx
          rcases hH_adj (0, y) (1, x) hx with ⟨_, _, a, ha, heq⟩ | ⟨h10, _⟩
          · exact ⟨a, ha, heq.symm⟩
          · simp at h10
        · rintro ⟨a, ha, heq⟩
          rw [SimpleGraph.fromRel_adj]
          refine ⟨fun h => by simpa using congrArg Prod.fst h, ?_⟩
          exact Or.inl ⟨rfl, rfl, a, ha, heq.symm⟩
      simpa [hset] using Finset.card_image_of_injective A (add_right_injective y)
    have htrue : ∀ y : ZMod N,
        (Finset.univ.filter (fun x : ZMod N => H.Adj (2, y) (1, x))).card = 0 := by
      intro y
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ h
      rcases hH_adj (2, y) (1, x) h with ⟨h20, _⟩ | ⟨_, h21, _⟩
      · simp at h20
      · simp at h21
    simp [hfalse, htrue]
  refine ⟨H, hH_le, hH_free, ?_⟩
  rw [hH_card, cyclicGraph_edgeSet_ncard]
  ring

/-- Sparse Sidon case (`n^2 < 2 * N`): offset set `A` has no nontrivial additive quadruples,
so each individual bipartite layer pair is `C_4`-free and only cross-layer 4-cycles obstruct. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, 0 < n₀ ∧
    ∀ (n N : ℕ), n₀ ≤ n → n < N → n ^ 2 < 2 * N →
    ∀ A : Finset (ZMod N), A.card = n →
    (∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ a₃ ∈ A, ∀ a₄ ∈ A,
      a₁ + a₂ = a₃ + a₄ → a₁ = a₃ ∨ a₁ = a₄) →
    ∀ H : SimpleGraph (Fin 3 × ZMod N), H ≤ cyclicGraph A →
      (SimpleGraph.cycleGraph 4).Free H →
      (H.edgeSet.ncard : ℝ) ≤ (1 / 2 + ε) * ((cyclicGraph A).edgeSet.ncard : ℝ)

/-- Sparse non-Sidon case (`n^2 < 2 * N`): offset set `A` contains a nontrivial additive
quadruple `a₁ + a₂ = a₃ + a₄` (`a₁ ≠ a₃, a₁ ≠ a₄`), so each layer pair already contains `C_4`s. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, 0 < n₀ ∧
    ∀ (n N : ℕ), n₀ ≤ n → n < N → n ^ 2 < 2 * N →
    ∀ A : Finset (ZMod N), A.card = n →
    (∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A, ∃ a₄ ∈ A,
      a₁ + a₂ = a₃ + a₄ ∧ a₁ ≠ a₃ ∧ a₁ ≠ a₄) →
    ∀ H : SimpleGraph (Fin 3 × ZMod N), H ≤ cyclicGraph A →
      (SimpleGraph.cycleGraph 4).Free H →
      (H.edgeSet.ncard : ℝ) ≤ (1 / 2 + ε) * ((cyclicGraph A).edgeSet.ncard : ℝ)

/-- Forward direction: `main` implies both `H1` and `H2` (exact equivalence). -/
lemma reduction_mp (h : type_of% @OMA.S_mo_508336.main) : H1 ∧ H2 := by
  refine ⟨?_, ?_⟩
  · intro ε hε
    obtain ⟨n₀, hn₀, hmain⟩ := h ε hε
    exact ⟨n₀, hn₀, fun n N hn hnN _ A hA _ H hH hfree => hmain n N hn hnN A hA H hH hfree⟩
  · intro ε hε
    obtain ⟨n₀, hn₀, hmain⟩ := h ε hε
    exact ⟨n₀, hn₀, fun n N hn hnN _ A hA _ H hH hfree => hmain n N hn hnN A hA H hH hfree⟩

/-- Main reduction theorem: `H1` and `H2` together imply `OMA.S_mo_508336.main`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_508336.main := by
  intro h1 h2 ε hε
  obtain ⟨n₁, _, hn1⟩ := h1 ε hε
  obtain ⟨n₂, _, hn2⟩ := h2 ε hε
  refine ⟨max (max n₁ n₂) (Nat.ceil (1 / ε) + 1), ?_, ?_⟩
  · exact lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
  · intro n N hn hnN A hA H hH hfree
    by_cases hdense : 2 * N ≤ n ^ 2
    · exact dense_regime_bound hε (le_trans (le_max_right _ _) hn) hnN hdense A hA H hH hfree
    · have hsparse : n ^ 2 < 2 * N := Nat.lt_of_not_le hdense
      by_cases hSidon :
          ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ a₃ ∈ A, ∀ a₄ ∈ A,
            a₁ + a₂ = a₃ + a₄ → a₁ = a₃ ∨ a₁ = a₄
      · exact hn1 n N
          (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
          hnN hsparse A hA hSidon H hH hfree
      · push Not at hSidon
        exact hn2 n N
          (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
          hnN hsparse A hA hSidon H hH hfree

end OMA.R_mo_508336_R1
