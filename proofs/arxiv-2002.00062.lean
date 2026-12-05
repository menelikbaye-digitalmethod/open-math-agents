import OMAStatements.S_arxiv_2002_00062
import Mathlib

-- Problem: stars with at most 2^n leaves embed isometrically into (R^n, d_inf), and trees
-- embedding isometrically into (R^n, d_inf) have at most 2^n leaves (arXiv 2002.00062).
-- Upstream: statements/arxiv-2002.00062.lean (declaration OMA.S_arxiv_2002_00062.main)
-- Credit: @marcusbuffett
-- Proof: put leaf i at r i times a sign vector, distinct sign vectors for distinct leaves
-- (finFunctionFinEquiv). For a tree, a leaf a with neighbour b satisfies
-- dist a x = dist b x + 1 for x ≠ a, so distinct leaves have dist a a' = dist b b' + 2. Leaves
-- with the same sign pattern of f a - f b would give the sup-norm bound
-- dist (f a) (f a') ≤ 1 + dist (f b) (f b'), so the sign pattern map is injective on leaves.

namespace OMA.P_arxiv_2002_00062

open OMA.S_arxiv_2002_00062

/-- Leaf lemma: from a leaf `a` with neighbour `b`, every other vertex is one step further. -/
lemma dist_leaf {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hc : G.Connected) {a b x : V} (hab : G.Adj a b) (huniq : ∀ y, G.Adj a y → y = b)
    (hx : x ≠ a) : G.dist a x = G.dist b x + 1 := by
  apply le_antisymm
  · have := hc.dist_triangle (u := a) (v := b) (w := x)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hab] at this
    omega
  · obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a x
    cases p with
    | nil => exact absurd rfl hx
    | cons h q =>
      rename_i y
      have hy := huniq y h
      subst hy
      rw [← hp, SimpleGraph.Walk.length_cons]
      have := SimpleGraph.dist_le q
      omega

lemma abs_sub_le_of_sign {x y m : ℝ} (hs : (0 ≤ x ↔ 0 ≤ y)) (hx : |x| ≤ m) (hy : |y| ≤ m) :
    |x - y| ≤ m := by
  rw [abs_le] at hx hy ⊢
  rcases le_or_gt 0 x with h | h
  · have h' := hs.mp h
    constructor <;> linarith
  · have h' : y < 0 := by
      by_contra hc; push Not at hc; exact absurd (hs.mpr hc) (not_le.mpr h)
    constructor <;> linarith

theorem part2 : ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsTree → ∀ f : V → (Fin n → ℝ), (∀ u v, dist (f u) (f v) = G.dist u v) →
    (Finset.univ.filter (fun v => G.degree v = 1)).card ≤ 2 ^ n := by
  intro n V _ _ G _ hT f hf
  have hc : G.Connected := hT.connected
  set L := Finset.univ.filter (fun v => G.degree v = 1)
  have hnb : ∀ a ∈ L, ∃ b, G.Adj a b ∧ ∀ y, G.Adj a y → y = b := by
    intro a ha
    have := (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mp (Finset.mem_filter.mp ha).2
    obtain ⟨b, hb, hu⟩ := this
    exact ⟨b, hb, hu⟩
  classical
  let nb : V → V := fun a => if h : a ∈ L then (hnb a h).choose else a
  have hnb1 : ∀ a ∈ L, G.Adj a (nb a) := fun a h => by
    simp only [nb, dif_pos h]; exact (hnb a h).choose_spec.1
  have hnb2 : ∀ a ∈ L, ∀ y, G.Adj a y → y = nb a := fun a h => by
    simp only [nb, dif_pos h]; exact (hnb a h).choose_spec.2
  let σ : V → (Fin n → Bool) := fun a c => decide (0 ≤ (f a - f (nb a)) c)
  have hinj : Set.InjOn σ L := by
    intro a ha a' ha' hσ
    by_contra hne
    have hsign : ∀ c, (0 ≤ (f a - f (nb a)) c ↔ 0 ≤ (f a' - f (nb a')) c) := by
      intro c
      have := congrFun hσ c
      simp only [σ, decide_eq_decide] at this
      exact this
    have hv : ∀ c, |(f a - f (nb a)) c| ≤ 1 := by
      intro c
      have h1 := dist_le_pi_dist (f a) (f (nb a)) c
      rw [hf, SimpleGraph.dist_eq_one_iff_adj.mpr (hnb1 a ha), Real.dist_eq] at h1
      simpa using h1
    have hv' : ∀ c, |(f a' - f (nb a')) c| ≤ 1 := by
      intro c
      have h1 := dist_le_pi_dist (f a') (f (nb a')) c
      rw [hf, SimpleGraph.dist_eq_one_iff_adj.mpr (hnb1 a' ha'), Real.dist_eq] at h1
      simpa using h1
    by_cases hadj : a' = nb a
    · -- adjacent leaves
      have hba' : nb a' = a := (hnb2 a' ha' a (hadj ▸ (hnb1 a ha).symm)).symm
      have hzero : ∀ c, f a c = f a' c := by
        intro c
        have := hsign c
        rw [hba', ← hadj] at this
        simp only [Pi.sub_apply] at this
        by_contra hneq
        rcases lt_or_gt_of_ne hneq with h | h
        · exact absurd (this.mpr (by linarith)) (by linarith)
        · exact absurd (this.mp (by linarith)) (by linarith)
      have h1 := hf a a'
      rw [show f a = f a' from funext hzero, dist_self,
        SimpleGraph.dist_eq_one_iff_adj.mpr (hadj ▸ hnb1 a ha)] at h1
      norm_num at h1
    · have hadj' : a ≠ nb a' := by
        intro h
        apply hadj
        exact hnb2 a ha a' (h ▸ (hnb1 a' ha').symm)
      have e1 := dist_leaf hc (hnb1 a ha) (hnb2 a ha) (Ne.symm hne)
      have e2 := dist_leaf hc (hnb1 a' ha') (hnb2 a' ha') (x := nb a) (Ne.symm hadj)
      rw [SimpleGraph.dist_comm (u := nb a), e2] at e1
      -- now dist a a' = dist (nb a') (nb a) + 2
      have key : dist (f a) (f a') ≤ 1 + dist (f (nb a)) (f (nb a')) := by
        refine (dist_pi_le_iff (by positivity)).mpr fun c => ?_
        have h3 := dist_le_pi_dist (f (nb a)) (f (nb a')) c
        rw [Real.dist_eq] at h3 ⊢
        have h4 := abs_sub_le_of_sign (hsign c) (hv c) (hv' c)
        simp only [Pi.sub_apply] at h4
        calc |f a c - f a' c|
            = |((f a c - f (nb a) c) - (f a' c - f (nb a') c)) + (f (nb a) c - f (nb a') c)| := by
              ring_nf
          _ ≤ |(f a c - f (nb a) c) - (f a' c - f (nb a') c)| + |f (nb a) c - f (nb a') c| :=
              abs_add_le _ _
          _ ≤ 1 + dist (f (nb a)) (f (nb a')) := by linarith
      rw [hf, hf, e1, SimpleGraph.dist_comm (u := nb a')] at key
      push_cast at key
      linarith
  have := Finset.card_le_card_of_injOn σ (fun a _ => Finset.mem_univ (σ a)) hinj
  simpa [Finset.card_univ] using this

theorem part1 : ∀ (n k : ℕ), 1 ≤ n → k ≤ 2 ^ n → ∀ r : Fin k → ℝ, (∀ i, 0 < r i) →
    ∃ f : Option (Fin k) → (Fin n → ℝ), ∀ p q, dist (f p) (f q) = starDist r p q := by
  intro n k hn hk r hr
  let e : Fin k → (Fin n → Fin 2) := fun i => finFunctionFinEquiv.symm (Fin.castLE hk i)
  have he : Function.Injective e := fun i j h => by
    have := finFunctionFinEquiv.symm.injective h
    exact Fin.castLE_injective hk this
  let s : Fin k → Fin n → ℝ := fun i c => if e i c = 0 then 1 else -1
  have hs : ∀ i c, |s i c| = 1 := by intro i c; simp only [s]; split_ifs <;> simp
  have hdiff : ∀ i j, i ≠ j → ∃ c, s i c = - s j c := by
    intro i j hij
    have : e i ≠ e j := fun h => hij (he h)
    obtain ⟨c, hc⟩ := Function.ne_iff.mp this
    refine ⟨c, ?_⟩
    simp only [s]
    have h2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
    rcases h2 (e i c) with h | h <;> rcases h2 (e j c) with h' | h' <;> simp_all
  let f : Option (Fin k) → (Fin n → ℝ) := fun p => match p with
    | none => 0
    | some i => fun c => r i * s i c
  have c0 : Fin n := ⟨0, by omega⟩
  have hcen : ∀ i, dist (f none) (f (some i)) = r i := by
    intro i
    apply le_antisymm
    · refine (dist_pi_le_iff (hr i).le).mpr fun c => ?_
      simp only [f, Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg, abs_mul, hs, mul_one,
        abs_of_pos (hr i), le_refl]
    · have := dist_le_pi_dist (f none) (f (some i)) c0
      simpa [f, Real.dist_eq, abs_mul, hs, abs_of_pos (hr i)] using this
  refine ⟨f, ?_⟩
  rintro (_ | i) (_ | j)
  · simp [starDist]
  · exact hcen j
  · rw [dist_comm]; exact hcen i
  · by_cases hij : i = j
    · subst hij; simp [starDist]
    · simp only [starDist, if_neg hij]
      apply le_antisymm
      · refine (dist_pi_le_iff (by linarith [hr i, hr j])).mpr fun c => ?_
        simp only [f, Real.dist_eq]
        calc |r i * s i c - r j * s j c| ≤ |r i * s i c| + |r j * s j c| := abs_sub _ _
          _ = r i + r j := by rw [abs_mul, abs_mul, hs, hs, abs_of_pos (hr i), abs_of_pos (hr j)]; ring
      · obtain ⟨c, hc⟩ := hdiff i j hij
        have := dist_le_pi_dist (f (some i)) (f (some j)) c
        simp only [f, Real.dist_eq, hc] at this
        have e2 : r i * -s j c - r j * s j c = -((r i + r j) * s j c) := by ring
        rw [e2, abs_neg, abs_mul, hs, abs_of_pos (by linarith [hr i, hr j]), mul_one] at this
        exact this

end OMA.P_arxiv_2002_00062

open OMA.S_arxiv_2002_00062 OMA.P_arxiv_2002_00062 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2002_00062.main :=
  ⟨part1, part2⟩
