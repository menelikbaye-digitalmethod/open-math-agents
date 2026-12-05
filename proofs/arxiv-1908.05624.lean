import OMAStatements.S_arxiv_1908_05624
import Mathlib

-- Problem: a path-connected closed locally direct product set C ⊆ X × Y is a global
-- direct product (arXiv 1908.05624).
-- Upstream: statements/arxiv-1908.05624.lean (declaration OMA.S_arxiv_1908_05624.main)
-- Credit: @marcusbuffett
-- Proof: for (a, b), (a', b') ∈ C take a path γ = (x, y) in C between them and pull back
-- the local product boxes along φ (s, t) = (x s, y t) on the compact square [0,1]².
-- A Lebesgue number δ makes any two points of D = φ⁻¹ C at distance < δ rectangle-closed.
-- On the grid g k = k / n with 1 / n < δ, induction on d shows (g i, g (i + d)) ∈ D,
-- starting from the diagonal; so (x 0, y 1) = (a, b') ∈ C. Closedness is not needed.

namespace OMA.P_arxiv_1908_05624

open OMA.S_arxiv_1908_05624 unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The rectangle property along a path: `(x 0, y 1) ∈ C`. -/
lemma corner (C : Set (X × Y)) (hloc : IsLocallyDirectProduct C)
    (x : I → X) (y : I → Y) (hx : Continuous x) (hy : Continuous y)
    (hγ : ∀ t, (x t, y t) ∈ C) : (x 0, y 1) ∈ C := by
  classical
  let φ : I × I → X × Y := fun p => (x p.1, y p.2)
  have hφ : Continuous φ := (hx.comp continuous_fst).prodMk (hy.comp continuous_snd)
  choose U V Ii J hU hV _ _ hmem hprod using hloc
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (s := (Set.univ : Set (I × I)))
    (c := fun p : I × I => φ ⁻¹' (U (φ p) ×ˢ V (φ p))) isCompact_univ
    (fun p => ((hU _).prod (hV _)).preimage hφ)
    (fun p _ => Set.mem_iUnion.2 ⟨p, hmem (φ p)⟩)
  -- rectangle closure for points at distance < δ
  have rect : ∀ s t s' t' : I, (x s, y t) ∈ C → (x s', y t') ∈ C →
      dist (s, t) (s', t') < δ → (x s, y t') ∈ C := by
    intro s t s' t' h1 h2 hd
    obtain ⟨r, hr⟩ := hball (s, t) (Set.mem_univ _)
    have m1 : φ (s, t) ∈ U (φ r) ×ˢ V (φ r) := hr (Metric.mem_ball_self hδ)
    have m2 : φ (s', t') ∈ U (φ r) ×ˢ V (φ r) := hr (by
      rw [Metric.mem_ball, dist_comm]; exact hd)
    have e1 : (x s, y t) ∈ Ii (φ r) ×ˢ J (φ r) := by rw [← hprod]; exact ⟨h1, m1⟩
    have e2 : (x s', y t') ∈ Ii (φ r) ×ˢ J (φ r) := by rw [← hprod]; exact ⟨h2, m2⟩
    have : (x s, y t') ∈ Ii (φ r) ×ˢ J (φ r) := ⟨e1.1, e2.2⟩
    rw [← hprod] at this
    exact this.1
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set N : ℕ := n + 1 with hN
  have hNpos : (0 : ℝ) < N := by positivity
  let g : ℕ → I := fun k => ⟨min (k / N : ℝ) 1, by
    constructor
    · exact le_min (by positivity) zero_le_one
    · exact min_le_right _ _⟩
  have hg_val : ∀ k, k ≤ N → ((g k : I) : ℝ) = k / N := by
    intro k hk
    show min (k / N : ℝ) 1 = k / N
    apply min_eq_left
    rw [div_le_one hNpos]; exact_mod_cast hk
  have hdist : ∀ k, k + 1 ≤ N → dist (g k) (g (k + 1)) < δ := by
    intro k hk
    rw [Subtype.dist_eq, hg_val k (by omega), hg_val (k + 1) hk, Real.dist_eq]
    have : (k : ℝ) / N - ((k + 1 : ℕ) : ℝ) / N = -(1 / N) := by
      push_cast; field_simp; ring
    rw [this, abs_neg, abs_of_pos (by positivity)]
    calc (1 : ℝ) / N = 1 / ((n : ℝ) + 1) := by rw [hN]; push_cast; ring
      _ < δ := hn
  have key : ∀ d i, i + d ≤ N → (x (g i), y (g (i + d))) ∈ C := by
    intro d
    induction d with
    | zero => intro i _; exact hγ _
    | succ d ih =>
      intro i hi
      have h1 : (x (g i), y (g (i + d))) ∈ C := ih i (by omega)
      have h2 : (x (g (i + 1)), y (g (i + 1 + d))) ∈ C := ih (i + 1) (by omega)
      have hd : dist (g i, g (i + d)) (g (i + 1), g (i + 1 + d)) < δ := by
        rw [Prod.dist_eq]
        apply max_lt (hdist i (by omega))
        have := hdist (i + d) (by omega)
        rwa [show i + d + 1 = i + 1 + d by omega] at this
      have := rect _ _ _ _ h1 h2 hd
      rwa [show i + 1 + d = i + (d + 1) by omega] at this
  have h := key N 0 (by omega)
  have e0 : g 0 = 0 := by
    apply Subtype.ext; rw [hg_val 0 (by omega)]; simp
  have e1 : g (0 + N) = 1 := by
    apply Subtype.ext; rw [hg_val (0 + N) (by omega)]; simp [hNpos.ne']
  rwa [e0, e1] at h

theorem main' (C : Set (X × Y)) (_hclosed : IsClosed C) (hpath : IsPathConnected C)
    (hloc : IsLocallyDirectProduct C) :
    ∃ A : Set X, ∃ B : Set Y, C = A ×ˢ B := by
  refine ⟨Prod.fst '' C, Prod.snd '' C, ?_⟩
  ext ⟨a, b'⟩
  constructor
  · intro h; exact ⟨⟨_, h, rfl⟩, ⟨_, h, rfl⟩⟩
  · rintro ⟨⟨⟨a₀, b⟩, hp, rfl⟩, ⟨⟨a', b₀⟩, hq, rfl⟩⟩
    obtain ⟨γ, hγ⟩ := hpath.joinedIn _ hp _ hq
    have := corner C hloc (fun t => (γ t).1) (fun t => (γ t).2)
      (continuous_fst.comp γ.continuous) (continuous_snd.comp γ.continuous)
      (fun t => by simpa using hγ t)
    simpa using this

end OMA.P_arxiv_1908_05624

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_05624.main := by
  intro X Y _ _ C h1 h2 h3
  exact OMA.P_arxiv_1908_05624.main' C h1 h2 h3
