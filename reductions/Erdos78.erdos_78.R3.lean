import FormalConjectures.ErdosProblems.«78»
import Mathlib

/-!
# Erdős 78 from explicit subspace-evasive vector sequences (Pudlák–Rödl 2004, Prop. 1)

H1 (the core): an explicit (polynomial time, the vertex count given in unary) sequence of `N` vectors
`v 0, …, v (N-1)` in `F₂^m` such that every linear subspace of dimension at most `(m + 1) / 2`
contains fewer than `c · log N` of them. A random sequence with `m ≈ 4 log₂ N` has this property with a
constant `c`; the open part is explicitness. This is the regime of Problem 1 in
P. Pudlák, V. Rödl, *Pseudorandom sets and explicit constructions of Ramsey graphs* (2004).

H2 (plumbing): the parity of the AND of two outputs of a polynomial-time map is polynomial-time.

Graph: `u ~ v` iff `⟪v u, v v⟫ = 1`. A homogeneous set of size `2 r` splits into halves `X, Y` with all
cross inner products equal to one constant `ε`. Then `span (X - x₀)` is orthogonal to `span Y`, so
`X` or `Y` lies in a subspace of dimension at most `(m + 1) / 2`, contradicting H1.
H1 is stronger than the target: it also gives a bipartite Ramsey graph.
-/

namespace OMA.R_Erdos78_erdos_78_R3

open Filter Real ComplexityTheory Erdos78 Module

def H1 : Prop :=
  ∃ c > (0 : ℝ), ∃ f : List Bool × ℕ → List Bool, IsPolyTime f ∧
    ∀ᶠ N : ℕ in atTop, ∃ m : ℕ, (∀ x < N, (f (List.replicate N true, x)).length = m) ∧
      ∀ U : Submodule (ZMod 2) (Fin m → ZMod 2), finrank (ZMod 2) U ≤ (m + 1) / 2 →
        ((Set.ncard {x : ℕ | x < N ∧ (fun i : Fin m =>
          if (f (List.replicate N true, x)).getD i false then (1 : ZMod 2) else 0) ∈ U} : ℕ) : ℝ) <
          c * log N

def H2 : Prop :=
  ∀ f : List Bool × ℕ → List Bool, IsPolyTime f →
    IsPolyTime (fun p : List Bool × ℕ × ℕ =>
      (List.zipWith (fun a b => a && b) (f (p.1, p.2.1)) (f (p.1, p.2.2))).count true % 2 == 1)

/- ## Linear algebra -/

lemma finrank_add_le_of_ortho {m : ℕ} (P Q : Submodule (ZMod 2) (Fin m → ZMod 2))
    (h : ∀ p ∈ P, ∀ q ∈ Q, p ⬝ᵥ q = 0) :
    finrank (ZMod 2) P + finrank (ZMod 2) Q ≤ m := by
  let e := dotProductEquiv (ZMod 2) (Fin m)
  have hle : Q.map (e : (Fin m → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin m → ZMod 2)) ≤
      P.dualAnnihilator := by
    rintro _ ⟨q, hq, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro p hp
    change q ⬝ᵥ p = 0
    rw [dotProduct_comm]
    exact h p hp q hq
  have h2 : finrank (ZMod 2)
      (Q.map (e : (Fin m → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin m → ZMod 2))) =
      finrank (ZMod 2) Q := LinearEquiv.finrank_map_eq e Q
  calc finrank (ZMod 2) P + finrank (ZMod 2) Q
      ≤ finrank (ZMod 2) P + finrank (ZMod 2) P.dualAnnihilator := by
        gcongr
        rw [← h2]
        exact Submodule.finrank_mono hle
    _ = m := by
        rw [Subspace.finrank_add_finrank_dualAnnihilator_eq, Module.finrank_fin_fun]

lemma span_ortho {m : ℕ} (A B : Set (Fin m → ZMod 2)) (h : ∀ a ∈ A, ∀ b ∈ B, a ⬝ᵥ b = 0) :
    ∀ p ∈ Submodule.span (ZMod 2) A, ∀ q ∈ Submodule.span (ZMod 2) B, p ⬝ᵥ q = 0 := by
  intro p hp q hq
  induction hp using Submodule.span_induction with
  | mem x hx =>
    induction hq using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => simp
    | add y z _ _ hy hz => rw [dotProduct_add, hy, hz, add_zero]
    | smul t y _ hy => rw [dotProduct_smul, hy, smul_zero]
  | zero => simp
  | add x z _ _ hx hz => rw [add_dotProduct, hx, hz, add_zero]
  | smul t x _ hx => rw [smul_dotProduct, hx, smul_zero]

/-- Pudlák–Rödl, Prop. 1: if all cross inner products between `A` and `B` equal `ε`, then `A` or
`B` lies in a subspace of dimension at most `(m + 1) / 2`. -/
lemma key {m : ℕ} (A B : Set (Fin m → ZMod 2)) (ε : ZMod 2)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a ⬝ᵥ b = ε) :
    ∃ W : Submodule (ZMod 2) (Fin m → ZMod 2), finrank (ZMod 2) W ≤ (m + 1) / 2 ∧
      (A ⊆ W ∨ B ⊆ W) := by
  rcases A.eq_empty_or_nonempty with hA | ⟨a₀, ha₀⟩
  · exact ⟨⊥, by simp, Or.inl (by simp [hA])⟩
  set P := Submodule.span (ZMod 2) ((fun a => a - a₀) '' A) with hP
  set Q := Submodule.span (ZMod 2) B with hQ
  have hPQ : finrank (ZMod 2) P + finrank (ZMod 2) Q ≤ m := by
    apply finrank_add_le_of_ortho
    apply span_ortho
    rintro _ ⟨a, ha, rfl⟩ b hb
    rw [sub_dotProduct, hAB a ha b hb, hAB a₀ ha₀ b hb, sub_self]
  set W₁ := P ⊔ Submodule.span (ZMod 2) {a₀} with hW₁def
  have hW₁ : finrank (ZMod 2) W₁ ≤ finrank (ZMod 2) P + 1 := by
    calc finrank (ZMod 2) W₁
        ≤ finrank (ZMod 2) P + finrank (ZMod 2) (Submodule.span (ZMod 2) {a₀}) :=
          Submodule.finrank_add_le_finrank_add_finrank P _
      _ ≤ finrank (ZMod 2) P + 1 := by
          gcongr
          simpa using finrank_span_le_card (R := ZMod 2) ({a₀} : Set (Fin m → ZMod 2))
  have hA : A ⊆ W₁ := by
    intro a ha
    have : a = (a - a₀) + a₀ := (sub_add_cancel a a₀).symm
    rw [this]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, rfl⟩)
      (Submodule.mem_span_singleton_self a₀)
  have hB : B ⊆ Q := Submodule.subset_span
  by_cases hc : finrank (ZMod 2) W₁ ≤ (m + 1) / 2
  · exact ⟨W₁, hc, Or.inl hA⟩
  · exact ⟨Q, by omega, Or.inr hB⟩

/- ## Inner products of bit strings -/

lemma dot_bits (a b : List Bool) (m : ℕ) (ha : a.length = m) (hb : b.length = m) :
    (fun i : Fin m => if a.getD i false then (1 : ZMod 2) else 0) ⬝ᵥ
      (fun i : Fin m => if b.getD i false then (1 : ZMod 2) else 0) =
      (((List.zipWith (fun x y => x && y) a b).count true : ℕ) : ZMod 2) := by
  induction a generalizing b m with
  | nil =>
    subst ha
    simp [dotProduct]
  | cons x a ih =>
    cases b with
    | nil => simp only [List.length_nil, List.length_cons] at ha hb; omega
    | cons y b =>
      cases m with
      | zero => simp at ha
      | succ k =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at ha hb
        have hih := ih b k ha hb
        simp only [dotProduct] at hih ⊢
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
        rw [hih, List.zipWith_cons_cons, List.count_cons]
        cases x <;> cases y <;> simp [add_comm]

lemma parity_iff (n : ℕ) : (n % 2 == 1) = true ↔ ((n : ℕ) : ZMod 2) = 1 := by
  rw [beq_iff_eq, ZMod.natCast_eq_one_iff_odd, Nat.odd_iff]

/- ## Homogeneous sets -/

lemma no_split {N m r : ℕ} (v : ℕ → Fin m → ZMod 2)
    (hev : ∀ U : Submodule (ZMod 2) (Fin m → ZMod 2), finrank (ZMod 2) U ≤ (m + 1) / 2 →
      Set.ncard {x : ℕ | x < N ∧ v x ∈ U} < r)
    (ε : ZMod 2) (s : Finset (Fin N)) (hs : 2 * r ≤ s.card)
    (hpair : ∀ u ∈ s, ∀ w ∈ s, u ≠ w → v u ⬝ᵥ v w = ε) : False := by
  obtain ⟨X, hXs, hX⟩ := Finset.exists_subset_card_eq (show r ≤ s.card by omega)
  set Y := s \ X with hYdef
  have hY : r ≤ Y.card := by
    rw [hYdef, Finset.card_sdiff_of_subset hXs]
    omega
  have hXY : ∀ x ∈ X, ∀ y ∈ Y, v x ⬝ᵥ v y = ε := by
    intro x hx y hy
    rw [Finset.mem_sdiff] at hy
    exact hpair x (hXs hx) y hy.1 (fun hxy => hy.2 (hxy ▸ hx))
  obtain ⟨W, hW, hAB⟩ := key ((fun x : Fin N => v x) '' X) ((fun y : Fin N => v y) '' Y) ε
    (by rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact hXY x hx y hy)
  have count : ∀ Z : Finset (Fin N), (∀ z ∈ Z, v z ∈ W) →
      Z.card ≤ Set.ncard {x : ℕ | x < N ∧ v x ∈ W} := by
    intro Z hZ
    rw [← Finset.card_map Fin.valEmbedding, ← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard _ ((Set.finite_Iio N).subset (fun x hx => hx.1))
    intro x hx
    simp only [Finset.coe_map, Fin.valEmbedding_apply, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨z.isLt, hZ z hz⟩
  have hlt := hev W hW
  rcases hAB with hA | hB
  · have := count X (fun x hx => hA ⟨x, hx, rfl⟩)
    omega
  · have := count Y (fun y hy => hB ⟨y, hy, rfl⟩)
    omega

lemma zmod2_eq_zero_of_ne_one : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide

lemma noHom {N m r : ℕ} (v : ℕ → Fin m → ZMod 2)
    (hev : ∀ U : Submodule (ZMod 2) (Fin m → ZMod 2), finrank (ZMod 2) U ≤ (m + 1) / 2 →
      Set.ncard {x : ℕ | x < N ∧ v x ∈ U} < r)
    (G : SimpleGraph (Fin N)) (hG : ∀ u w : Fin N, u ≠ w → (G.Adj u w ↔ v u ⬝ᵥ v w = 1))
    (M : ℕ) (hM : 2 * r ≤ M) : NoHomogeneousSet G M := by
  constructor
  · intro s hs
    refine no_split v hev 1 s (hs.card_eq ▸ hM) ?_
    intro u hu w hw huw
    exact (hG u w huw).1 (hs.isClique hu hw huw)
  · intro s hs
    refine no_split v hev 0 s (hs.card_eq ▸ hM) ?_
    intro u hu w hw huw
    have hadj := hs.isClique hu hw huw
    rw [SimpleGraph.compl_adj] at hadj
    exact zmod2_eq_zero_of_ne_one _ (fun h1 => hadj.2 ((hG u w huw).2 h1))

lemma two_ceil_le (a : ℝ) (ha : 2 ≤ a) : 2 * ⌈a⌉₊ ≤ ⌈3 * a⌉₊ := by
  have h1 : (⌈a⌉₊ : ℝ) < a + 1 := Nat.ceil_lt_add_one (by linarith)
  have h2 : 3 * a ≤ (⌈3 * a⌉₊ : ℝ) := Nat.le_ceil _
  have h3 : ((2 * ⌈a⌉₊ : ℕ) : ℝ) < ⌈3 * a⌉₊ := by push_cast; linarith
  exact_mod_cast h3.le

/- ## The reduction -/

theorem main : H1 → H2 → type_of% @Erdos78.erdos_78 := by
  rintro ⟨c, hc, f, hf, hev⟩ h2
  refine ⟨3 * c, by positivity, _, h2 f hf, ?_⟩
  have hlog : ∀ᶠ N : ℕ in atTop, 2 ≤ c * log N :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc).eventually_ge_atTop 2
  filter_upwards [hev, hlog] with N hN hN2
  obtain ⟨m, hlen, hU⟩ := hN
  have hM : 2 * ⌈c * log N⌉₊ ≤ ⌈3 * c * log N⌉₊ := by
    have := two_ceil_le (c * log N) hN2
    rwa [← mul_assoc] at this
  refine noHom (fun x : ℕ => fun i : Fin m =>
      if (f (List.replicate N true, x)).getD i false then (1 : ZMod 2) else 0)
    ?_ (explicitGraph _ N) ?_ _ hM
  · intro U hdim
    have := hU U hdim
    exact_mod_cast this.trans_le (Nat.le_ceil _)
  · intro u w huw
    rw [explicitGraph, SimpleGraph.fromRel_adj]
    simp only [ne_eq, huw, not_false_eq_true, true_and]
    rw [parity_iff, parity_iff, ← dot_bits _ _ m (hlen u u.isLt) (hlen w w.isLt),
      ← dot_bits _ _ m (hlen w w.isLt) (hlen u u.isLt), dotProduct_comm _ (fun i : Fin m => _),
      or_self]

end OMA.R_Erdos78_erdos_78_R3
