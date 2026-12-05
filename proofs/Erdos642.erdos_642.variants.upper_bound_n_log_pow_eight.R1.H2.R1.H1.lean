import OMAReductions.R_Erdos642_erdos_642_variants_upper_bound_n_log_pow_eight_R1_H2_R1
import Mathlib
/-!
The finite walk, coarea, reversible-kernel contraction, and conductance proof
are adapted from @jackpohladai's accepted PR #66908, with original provenance
retained: https://github.com/lefttosolve2/open-math-agents/pull/66908 .
That proof follows Draganic, Methuku, Munha Correia, and Sudakov,
arXiv:2306.09157, and retains @justusklocke-cloud's extraction attribution.
Here the internal pointwise error bound is exposed without coarsening it.
The new adapters identify the recursive kernel with matrix powers, translate
the two-color parity, and prove graph connectedness from positive walk weights.
The target is the exact registered mixing hypothesis in reduction PR #17209.
Reused code is Apache-2.0; no original solver attribution is claimed.
-/

section Erdos642RandomWalkKernelFile

/- The finite nearest-neighbor walk and its transition identities. -/

namespace Erdos642RandomWalkKernel

open Finset SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Uniform mass on the neighbors of the starting vertex. -/
noncomputable def step (u v : V) : ℝ :=
  if G.Adj u v then (G.degree u : ℝ)⁻¹ else 0

/-- Transition weights after a given number of steps. -/
noncomputable def walkWeight : ℕ → V → V → ℝ
  | 0, u, v => if u = v then 1 else 0
  | n + 1, u, v => ∑ x : V, step G u x * walkWeight n x v

@[simp] theorem walkWeight_zero (u v : V) :
    walkWeight G 0 u v = if u = v then 1 else 0 := rfl

theorem walkWeight_succ (n : ℕ) (u v : V) :
    walkWeight G (n + 1) u v = ∑ x : V, step G u x * walkWeight G n x v := rfl

omit [DecidableEq V] in
theorem step_nonneg (u v : V) : 0 ≤ step G u v := by
  unfold step
  split
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

omit [DecidableEq V] in
theorem sum_step (hPos : ∀ u, 0 < G.degree u) (u : V) :
    ∑ v : V, step G u v = 1 := by
  have hne : (G.degree u : ℝ) ≠ 0 := by exact_mod_cast (hPos u).ne'
  unfold step
  simp only [← Finset.sum_filter, ← G.neighborFinset_eq_filter,
    Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree, mul_inv_cancel₀ hne]

theorem walkWeight_nonneg (n : ℕ) (u v : V) : 0 ≤ walkWeight G n u v := by
  induction n generalizing u v with
  | zero =>
    rw [walkWeight_zero]
    split <;> positivity
  | succ n ih =>
    rw [walkWeight_succ]
    exact sum_nonneg fun _ _ => mul_nonneg (step_nonneg G _ _) (ih _ _)

@[simp] theorem walkWeight_one (u v : V) : walkWeight G 1 u v = step G u v := by
  simp [walkWeight_succ, mul_ite]

/-- Chapman–Kolmogorov for the finite homogeneous walk. -/
theorem walkWeight_add (a b : ℕ) (u v : V) :
    walkWeight G (a + b) u v = ∑ x : V, walkWeight G a u x * walkWeight G b x v := by
  induction a generalizing u with
  | zero => simp [ite_mul]
  | succ a ih =>
    simp only [Nat.succ_add, walkWeight_succ, ih, mul_sum, sum_mul, mul_assoc]
    exact sum_comm

theorem walkWeight_succ_right (n : ℕ) (u v : V) :
    walkWeight G (n + 1) u v = ∑ x : V, walkWeight G n u x * step G x v := by
  rw [walkWeight_add]
  simp only [walkWeight_one]

omit [DecidableEq V] in
private theorem step_balance (hPos : ∀ u, 0 < G.degree u) (u v : V) :
    (G.degree u : ℝ) * step G u v = (G.degree v : ℝ) * step G v u := by
  have hu : (G.degree u : ℝ) ≠ 0 := by exact_mod_cast (hPos u).ne'
  have hv : (G.degree v : ℝ) ≠ 0 := by exact_mod_cast (hPos v).ne'
  by_cases h : G.Adj u v
  · simp [step, h, h.symm, hu, hv]
  · have hn : ¬ G.Adj v u := fun hRev => h hRev.symm
    simp [step, h, hn]

/-- Detailed balance with the degree measure at every time. -/
theorem walkWeight_balance (hPos : ∀ u, 0 < G.degree u)
    (n : ℕ) (u v : V) :
    (G.degree u : ℝ) * walkWeight G n u v =
      (G.degree v : ℝ) * walkWeight G n v u := by
  induction n generalizing u v with
  | zero =>
    by_cases h : u = v
    · subst v
      rfl
    · simp [h,Ne.symm h]
  | succ n ih =>
    rw [walkWeight_succ, walkWeight_succ_right]
    simp only [mul_sum]
    apply sum_congr rfl
    intro x _
    rw [← mul_assoc, step_balance G hPos, mul_right_comm, ih, mul_assoc]
omit [DecidableEq V] in
theorem step_pos_iff_adj (u v : V) : 0 < step G u v ↔ G.Adj u v := by
  by_cases hadj : G.Adj u v
  · have hp : 0 < G.degree u := (G.degree_pos_iff_exists_adj u).mpr ⟨v, hadj⟩
    have hp' : 0 < (G.degree u : ℝ) := by exact_mod_cast hp
    simp [step, hadj, hp']
  · simp [step, hadj]

/-- Positive transition weight exactly detects an admissible walk of the
prescribed length. -/
theorem walkWeight_pos_iff_exists_walk (n : ℕ) (u v : V) :
    0 < walkWeight G n u v ↔ ∃ p : G.Walk u v, p.length = n := by
  induction n generalizing u v with
  | zero =>
    rw [Walk.exists_length_eq_zero_iff, walkWeight_zero]
    by_cases h : u = v <;> simp [h]
  | succ n ih =>
    rw [walkWeight_succ, Finset.sum_pos_iff_of_nonneg (fun x _ =>
      mul_nonneg (step_nonneg G u x) (walkWeight_nonneg G n x v))]
    simp only [mem_univ, true_and]
    constructor
    · rintro ⟨x, hx⟩
      rcases mul_pos_iff.mp hx with ⟨ha, hp⟩ | ⟨ha, hp⟩
      · obtain ⟨p, hp'⟩ := (ih x v).mp hp
        exact ⟨Walk.cons ((step_pos_iff_adj G u x).mp ha) p, by simp [hp']⟩
      · exact (not_lt_of_ge (step_nonneg G u x) ha).elim
    · rintro ⟨p, hp⟩
      cases p with
      | nil => simp at hp
      | cons ha p =>
        have hLen : p.length = n := by simpa using hp
        exact ⟨_, mul_pos ((step_pos_iff_adj G _ _).mpr ha) ((ih _ _).mpr ⟨p, hLen⟩)⟩

/-- A bipartite walk cannot arrive in the wrong color class for the elapsed parity. -/
theorem walkWeight_zero_of_wrong_parity (C : G.Coloring (Fin 2))
    (n : ℕ) (u v : V) (h : (C u).val + (C v).val + n ≡ 1 [MOD 2]) :
    walkWeight G n u v = 0 := by
  induction n generalizing u v with
  | zero =>
    have huv : u ≠ v := by
      intro he
      subst v
      change ((C u).val + (C u).val + 0) % 2 = 1 % 2 at h
      omega
    simp [huv]
  | succ n ih =>
    rw [walkWeight_succ]
    apply sum_eq_zero
    intro x _
    by_cases ha : G.Adj u x
    · have hne : C u ≠ C x := C.map_adj ha
      have hval : (C u).val ≠ (C x).val := fun he => hne (Fin.ext he)
      have hu := (C u).isLt
      have hx := (C x).isLt
      have hNext : (C x).val + (C v).val + n ≡ 1 [MOD 2] := by
        change ((C u).val + (C v).val + (n + 1)) % 2 = 1 % 2 at h
        change ((C x).val + (C v).val + n) % 2 = 1 % 2
        omega
      rw [ih x v hNext, mul_zero]
    · simp [step, ha]


end Erdos642RandomWalkKernel
end Erdos642RandomWalkKernelFile

section Erdos642FiniteCoareaFile

/- Finite coarea for the variational mixing bound in Erdős Problem 642. -/

namespace Erdos642FiniteCoarea

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Oriented boundary of a finite set in a weighted graph or kernel. -/
def cut (w : V → V → ℝ) (S : Finset V) : ℝ := ∑ x ∈ S, ∑ y ∈ Sᶜ, w x y

/-- Nonnegative oriented variation evaluated on all ordered pairs. -/
noncomputable def variation (w : V → V → ℝ) (f : V → ℝ) : ℝ :=
  ∑ x : V, ∑ y : V, w x y * max (f x - f y) 0

private theorem sum_ite_cut (w : V → V → ℝ) (S : Finset V) (a : ℝ) :
    (∑ x : V, ∑ y : V, w x y * (if x ∈ S ∧ y ∉ S then a else 0)) = a * cut w S := by
  classical
  calc
    _ = ∑ x : V, if x ∈ S then ∑ y : V, if y ∉ S then w x y * a else 0 else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases hx : x ∈ S <;> simp [hx, mul_ite]
    _ = ∑ x ∈ S, ∑ y ∈ Sᶜ, w x y * a := by
      rw [← sum_filter]
      simp_rw [← sum_filter]
      have hc : (univ.filter fun y => y ∉ S) = Sᶜ := by ext y; simp
      rw [hc]
      simp
    _ = _ := by
      simp only [cut, mul_comm a, sum_mul]

private theorem variation_sub_min (w : V → V → ℝ) (f : V → ℝ)
    (hf : ∀ x, 0 ≤ f x) {a : ℝ}
    (ha : 0 ≤ a) (hmin : ∀ x, 0 < f x → a ≤ f x) :
    variation w f =
      variation w (fun x => max (f x - a) 0) +
        a * cut w (univ.filter fun x => 0 < f x) := by
  classical
  let S := univ.filter fun x => 0 < f x
  let g (x : V) := max (f x - a) 0
  have hterm (x y : V) : max (f x - f y) 0 =
      max (g x - g y) 0 + if x ∈ S ∧ y ∉ S then a else 0 := by
    have hS {z : V} : z ∈ S ↔ 0 < f z := by simp [S]
    have hg_pos {z : V} (hz : z ∈ S) : g z = f z - a :=
      max_eq_left (sub_nonneg.mpr (hmin z (hS.mp hz)))
    have hf_zero {z : V} (hz : z ∉ S) : f z = 0 :=
      le_antisymm (le_of_not_gt (hS.not.mp hz)) (hf z)
    have hg_zero {z : V} (hz : z ∉ S) : g z = 0 := by
      simpa only [g, hf_zero hz, zero_sub] using max_eq_right (neg_nonpos.mpr ha)
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp only [hg_pos hx, hg_pos hy, hx, hy, not_true_eq_false, and_false, if_false,
        add_zero]
      congr 1
      ring
    · rw [hg_pos hx, hg_zero hy, hf_zero hy, sub_zero, sub_zero,
        max_eq_left (hf x), max_eq_left (sub_nonneg.mpr (hmin x (hS.mp hx)))]
      simp [hx, hy]
    · rw [hg_zero hx, hg_pos hy, hf_zero hx, zero_sub, zero_sub,
        max_eq_right (neg_nonpos.mpr (hf y)),
        max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr (hmin y (hS.mp hy))))]
      simp [hx]
    · simp [hg_zero hx, hg_zero hy, hf_zero hx, hf_zero hy, hx]
  change variation w f = variation w g + a * cut w S
  simp only [variation, hterm, mul_add, sum_add_distrib, sum_ite_cut]

/-- Layer-cake inequality when each subset of the positive support satisfies
a common cut lower bound. This proof removes the smallest positive value at
each step, avoiding integration or a real-valued ordering enumeration. -/
theorem weighted_sum_le_variation (w : V → V → ℝ) (d : V → ℝ)
    (A : Finset V) (h : ℝ)
    (hcut : ∀ T : Finset V, T ⊆ A → h * (∑ x ∈ T, d x) ≤ cut w T)
    (f : V → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hA : ∀ x, 0 < f x → x ∈ A) :
    h * (∑ x : V, d x * f x) ≤ variation w f := by
  classical
  let support (g : V → ℝ) := univ.filter (fun x => 0 < g x)
  have hsupport (g : V → ℝ) (x : V) : x ∈ support g ↔ 0 < g x := by simp [support]
  generalize hn : (support f).card = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases he : (support f).Nonempty
    · obtain ⟨x, hx, hx_min⟩ := Finset.exists_min_image (support f) f he
      let a := f x
      let g (y : V) := max (f y - a) 0
      have ha : 0 < a := (hsupport f x).mp hx
      have hg (y : V) : 0 ≤ g y := le_max_right _ _
      have hmin (y : V) (hy : 0 < f y) : a ≤ f y := hx_min y ((hsupport f y).mpr hy)
      have hg_subset : support g ⊆ support f := by
        intro y hy
        have hyp := (hsupport g y).mp hy
        simp only [g, lt_max_iff, lt_self_iff_false, or_false] at hyp
        exact (hsupport f y).mpr (by linarith)
      have hgn : (support g).card < n := by
        rw [← hn]
        apply card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hg_subset, fun heq => ?_⟩
        have hnot : x ∉ support g := by simp [support, g, a]
        exact hnot (heq ▸ hx)
      have hgA (y : V) (hy : 0 < g y) : y ∈ A :=
        hA y ((hsupport f y).mp (hg_subset ((hsupport g y).mpr hy)))
      have hbelow := ih (support g).card hgn g hg hgA rfl
      have hS := hcut (support f) (fun y hy => hA y ((hsupport f y).mp hy))
      have hsplit (y : V) : f y = g y + if y ∈ support f then a else 0 := by
        by_cases hy : y ∈ support f
        · simp [g, hy, max_eq_left (sub_nonneg.mpr (hmin y ((hsupport f y).mp hy)))]
        · have hzero : f y = 0 := le_antisymm (le_of_not_gt ((hsupport f y).not.mp hy)) (hf y)
          simp [g, hy, hzero, ha.le]
      have hsum : (∑ y : V, d y * f y) =
          (∑ y : V, d y * g y) + a * (∑ y ∈ support f, d y) := by
        simp_rw [hsplit, mul_add, mul_ite, mul_zero, sum_add_distrib]
        rw [← sum_filter]
        simp [← sum_mul, mul_comm]
      rw [hsum, mul_add, variation_sub_min w f hf ha.le hmin]
      exact add_le_add hbelow (by
        rw [← mul_assoc, mul_comm h a, mul_assoc]
        exact mul_le_mul_of_nonneg_left hS ha.le)
    · have hzero : f = fun _ => 0 := by
        funext y
        apply le_antisymm _ (hf y)
        by_contra! hy
        exact he ⟨y, (hsupport f y).mpr hy⟩
      simp [hzero, variation]

/-- Ordered-pair Dirichlet energy, twice the unoriented graph convention. -/
def energy (w : V → V → ℝ) (f : V → ℝ) : ℝ :=
  ∑ x : V, ∑ y : V, w x y * (f x - f y)^2

/-- The finite one-sided Cheeger estimate on a nonnegative function whose
positive support satisfies a common cut lower bound. -/
theorem support_poincare (w : V → V → ℝ) (d : V → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hsym : ∀ x y, w x y = w y x)
    (hd : ∀ x, (∑ y : V, w x y) = d x)
    (A : Finset V) {h : ℝ} (hh : 0 ≤ h)
    (hcut : ∀ T : Finset V, T ⊆ A → h * (∑ x ∈ T, d x) ≤ cut w T)
    (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) (hA : ∀ x, 0 < f x → x ∈ A) :
    h^2 * (∑ x : V, d x * (f x)^2) ≤ 4 * energy w f := by
  classical
  let D := ∑ x : V, d x * (f x)^2
  have hdpos (x : V) : 0 ≤ d x := by rw [← hd]; exact sum_nonneg fun _ _ => hw _ _
  have hD : 0 ≤ D := sum_nonneg fun x _ => mul_nonneg (hdpos x) (sq_nonneg _)
  have hE : 0 ≤ energy w f := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (hw _ _) (sq_nonneg _)
  by_cases hzero : D = 0
  · change h^2 * D ≤ _
    rw [hzero, mul_zero]
    positivity
  have hDpos : 0 < D := lt_of_le_of_ne hD (Ne.symm hzero)
  let g (p : V × V) := Real.sqrt (w p.1 p.2) * max (f p.1 - f p.2) 0
  let j (p : V × V) := Real.sqrt (w p.1 p.2) * (f p.1 + f p.2)
  have hprod (x y : V) :
      g (x,y) * j (x,y) = w x y * max ((f x)^2 - (f y)^2) 0 := by
    have hfactor : max ((f x)^2 - (f y)^2) 0 =
        max (f x - f y) 0 * (f x + f y) := by
      by_cases hxy : f y ≤ f x
      · rw [max_eq_left (sub_nonneg.mpr (pow_le_pow_left₀ (hf y) hxy 2)),
          max_eq_left (sub_nonneg.mpr hxy)]
        ring
      · have hyx := le_of_not_ge hxy
        rw [max_eq_right (sub_nonpos.mpr (pow_le_pow_left₀ (hf x) hyx 2)),
          max_eq_right (sub_nonpos.mpr hyx), zero_mul]
    rw [hfactor]
    calc
      _ = (Real.sqrt (w x y))^2 * (max (f x - f y) 0 * (f x + f y)) := by
        dsimp only [g, j]
        ring
      _ = _ := by rw [Real.sq_sqrt (hw x y)]
  have hg (x y : V) : (g (x,y))^2 ≤ w x y * (f x - f y)^2 := by
    have hs : (max (f x - f y) 0)^2 ≤ (f x - f y)^2 := by
      by_cases hxy : 0 ≤ f x - f y
      · simp [max_eq_left hxy]
      · simpa only [max_eq_right (le_of_not_ge hxy), zero_pow (by decide : (2 : ℕ) ≠ 0)]
          using sq_nonneg (f x - f y)
    simp only [g, mul_pow, Real.sq_sqrt (hw x y)]
    exact mul_le_mul_of_nonneg_left hs (hw x y)
  have hj (x y : V) : (j (x,y))^2 ≤ w x y * (2 * (f x)^2 + 2 * (f y)^2) := by
    simp only [j, mul_pow, Real.sq_sqrt (hw x y)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (f x - f y)]) (hw x y)
  have hsum (a : V × V → ℝ) :
      (∑ p : V × V, a p) = ∑ x : V, ∑ y : V, a (x,y) := by
    rw [← univ_product_univ, sum_product]
  have hV : (∑ p : V × V, g p * j p) = variation w (fun x => (f x)^2) := by
    rw [hsum]
    simp only [variation, hprod]
  have hG : (∑ p : V × V, (g p)^2) ≤ energy w f := by
    rw [hsum]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => hg x y
  have hJ : (∑ p : V × V, (j p)^2) ≤ 4 * D := by
    rw [hsum]
    calc
      _ ≤ ∑ x : V, ∑ y : V, w x y * (2 * (f x)^2 + 2 * (f y)^2) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => hj x y
      _ = _ := by
        simp only [mul_add, sum_add_distrib]
        have left : (∑ x : V, ∑ y : V, w x y * (2 * (f x)^2)) = 2 * D := by
          simp_rw [← sum_mul, hd]
          unfold D
          rw [mul_sum]
          exact sum_congr rfl fun x _ => by ring
        have right : (∑ x : V, ∑ y : V, w x y * (2 * (f y)^2)) = 2 * D := by
          rw [sum_comm]
          refine Eq.trans (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_) left
          rw [hsym y x]
        rw [left, right]
        ring
  have hC := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × V)) g j
  rw [hV] at hC
  have hco := weighted_sum_le_variation w d A h hcut (fun x => (f x)^2)
    (fun x => sq_nonneg _) (fun x hx => hA x (lt_of_le_of_ne (hf x) (by
      intro hz
      simp [← hz] at hx)))
  change h * D ≤ _ at hco
  have hCV : (h*D)^2 ≤ (variation w (fun x => (f x)^2))^2 :=
    pow_le_pow_left₀ (mul_nonneg hh hD) hco 2
  have hAll : (h*D)^2 ≤ energy w f * (4*D) :=
    (hCV.trans hC).trans (mul_le_mul hG hJ
      (sum_nonneg fun _ _ => sq_nonneg _) hE)
  change h^2 * D ≤ 4 * energy w f
  apply (mul_le_mul_iff_right₀ hDpos).mp
  calc
    D * (h^2 * D) = (h*D)^2 := by ring
    _ ≤ energy w f * (4*D) := hAll
    _ = D * (4 * energy w f) := by ring

omit [DecidableEq V] in
/-- A finite weighted median leaves at most half of the total weight strictly on either side. -/
theorem exists_weighted_median [Nonempty V] (d f : V → ℝ) (hd : ∀ x, 0 ≤ d x) :
    ∃ m : ℝ, 2 * (∑ x with f x < m, d x) ≤ ∑ x : V, d x ∧
      2 * (∑ x with m < f x, d x) ≤ ∑ x : V, d x := by
  classical
  let D := ∑ x : V, d x
  let Q (m : ℝ) := (univ : Finset V).filter (fun x => f x ≤ m)
  let U := ((univ : Finset V).image f).filter (fun m => D ≤ 2 * (∑ x ∈ Q m, d x))
  have hD : 0 ≤ D := sum_nonneg fun x _ => hd x
  have hU : U.Nonempty := by
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (univ : Finset V) f univ_nonempty
    have hpQ : Q (f p) = univ := by
      ext x
      simp [Q, hmax x (mem_univ _)]
    exact ⟨f p, mem_filter.mpr ⟨mem_image.mpr ⟨p, hp, rfl⟩, by rw [hpQ]; linarith⟩⟩
  obtain ⟨m, hm, hm_min⟩ := Finset.exists_min_image U id hU
  have hbelow := (mem_filter.mp hm).2
  refine ⟨m, ?_, ?_⟩
  · let R := (univ : Finset V).filter (fun x => f x < m)
    change 2 * (∑ x ∈ R, d x) ≤ D
    by_cases hR : R.Nonempty
    · obtain ⟨q, hq, hRq⟩ := Finset.exists_max_image R f hR
      have hqm : f q < m := (mem_filter.mp hq).2
      have hqQ : Q (f q) = R := by
        ext x
        simp only [Q, R, mem_filter_univ]
        exact ⟨fun h => h.trans_lt hqm, fun h => hRq x (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
      by_contra! hgt
      have hqU : f q ∈ U :=
        mem_filter.mpr ⟨mem_image.mpr ⟨q, mem_univ _, rfl⟩, by rw [hqQ]; exact hgt.le⟩
      exact (not_lt_of_ge (hm_min _ hqU)) hqm
    · simp only [not_nonempty_iff_eq_empty.mp hR, sum_empty, mul_zero]
      exact hD
  · have hsum : (∑ x ∈ Q m, d x) + (∑ x with m < f x, d x) = D := by
      simpa only [Q, not_le] using
        (sum_filter_add_sum_filter_not (univ : Finset V) (fun x => f x ≤ m) d)
    change 2 * (∑ x with m < f x, d x) ≤ D
    linarith

/-- Conductance controls weighted variance on a finite symmetric kernel.
This form uses only real sums, so it can be applied to graph Laplacians or
to reversible Markov kernels without a spectral definition. -/
theorem conductance_imp_poincare [Nonempty V] (w : V → V → ℝ) (d : V → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hsym : ∀ x y, w x y = w y x)
    (hd : ∀ x, (∑ y : V, w x y) = d x) {h : ℝ} (hh : 0 ≤ h)
    (hcut : ∀ S : Finset V, h * min (∑ x ∈ S, d x) (∑ x ∈ Sᶜ, d x) ≤ cut w S)
    (f : V → ℝ) (hmean : ∑ x : V, d x * f x = 0) :
    h^2 * (∑ x : V, d x * (f x)^2) ≤ 4 * energy w f := by
  classical
  have hdpos (x : V) : 0 ≤ d x := by rw [← hd]; exact sum_nonneg fun _ _ => hw _ _
  obtain ⟨m, hmedLower, hmedUpper⟩ := exists_weighted_median d f hdpos
  let P := (univ : Finset V).filter fun x => m < f x
  let Q := (univ : Finset V).filter fun x => f x < m
  let p (x : V) := max (f x - m) 0
  let q (x : V) := max (m - f x) 0
  have hsmall (A : Finset V) (hA : 2 * (∑ x ∈ A, d x) ≤ ∑ x : V, d x)
      (T : Finset V) (hTA : T ⊆ A) : h * (∑ x ∈ T, d x) ≤ cut w T := by
    have hle := sum_le_sum_of_subset_of_nonneg hTA (fun x _ _ => hdpos x)
    have hsplit := sum_add_sum_compl T d
    have hmin : (∑ x ∈ T, d x) ≤ ∑ x ∈ Tᶜ, d x := by linarith
    simpa only [min_eq_left hmin] using hcut T
  have hpA (x : V) (hx : 0 < p x) : x ∈ P := by
    simpa only [p, P, lt_max_iff, lt_self_iff_false, or_false, sub_pos, mem_filter_univ] using hx
  have hqA (x : V) (hx : 0 < q x) : x ∈ Q := by
    simpa only [q, Q, lt_max_iff, lt_self_iff_false, or_false, sub_pos, mem_filter_univ] using hx
  have hp := support_poincare w d hw hsym hd P hh (hsmall P hmedUpper) p
    (fun _ => le_max_right _ _) hpA
  have hq := support_poincare w d hw hsym hd Q hh (hsmall Q hmedLower) q
    (fun _ => le_max_right _ _) hqA
  have hparts (x : V) :
      p x - q x = f x - m ∧ (p x)^2 + (q x)^2 = (f x - m)^2 := by
    by_cases hx : m ≤ f x
    · simp only [p, q, max_eq_left (sub_nonneg.mpr hx), max_eq_right (sub_nonpos.mpr hx),
        sub_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, and_self]
    · have hx' := le_of_not_ge hx
      simp only [p, q, max_eq_left (sub_nonneg.mpr hx'), max_eq_right (sub_nonpos.mpr hx'),
        zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
      constructor <;> ring
  have hmass : (∑ x : V, d x * (f x)^2) ≤
      (∑ x : V, d x * (p x)^2) + ∑ x : V, d x * (q x)^2 := by
    rw [← sum_add_distrib]
    simp only [← mul_add, fun x => (hparts x).2]
    have hrewrite : (∑ x : V, d x * (f x - m)^2) =
        (∑ x : V, d x * (f x)^2) - (2*m) * (∑ x : V, d x * f x) +
          m^2 * (∑ x : V, d x) := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [hrewrite, hmean, mul_zero, sub_zero]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sum_nonneg fun x _ => hdpos x))
  have hterm (x y : V) : (p x - p y)^2 + (q x - q y)^2 ≤ (f x - f y)^2 := by
    have hprod : (p x - p y) * (q x - q y) ≤ 0 := by
      rcases le_total (f x) (f y) with hxy | hyx
      · exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (max_le_max (sub_le_sub_right hxy _) le_rfl))
          (sub_nonneg.mpr (max_le_max (sub_le_sub_left hxy _) le_rfl))
      · exact mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (max_le_max (sub_le_sub_right hyx _) le_rfl))
          (sub_nonpos.mpr (max_le_max (sub_le_sub_left hyx _) le_rfl))
    have heq : f x - f y = (p x - p y) - (q x - q y) := by
      linarith only [(hparts x).1, (hparts y).1]
    rw [heq]
    nlinarith only [hprod]
  have henergy : energy w p + energy w q ≤ energy w f := by
    simp only [energy, ← sum_add_distrib, ← mul_add]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hterm x y) (hw x y)
  calc
    _ ≤ h^2 * ((∑ x : V, d x * (p x)^2) + ∑ x : V, d x * (q x)^2) :=
      mul_le_mul_of_nonneg_left hmass (sq_nonneg h)
    _ ≤ 4 * (energy w p + energy w q) := by linarith only [hp, hq]
    _ ≤ _ := mul_le_mul_of_nonneg_left henergy (by norm_num)

end Erdos642FiniteCoarea

end Erdos642FiniteCoareaFile

section Erdos642BipartiteContractionFile

/- Variational contraction of a reversible bipartite finite Markov kernel. -/

namespace Erdos642BipartiteContraction

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V]

def scalar (d f g : V → ℝ) : ℝ := ∑ x : V, d x * f x * g x

def squareMass (d f : V → ℝ) : ℝ := ∑ x : V, d x * (f x)^2

def applyKernel (K : V → V → ℝ) (f : V → ℝ) (x : V) : ℝ :=
  ∑ y : V, K x y * f y

def centered (d sign f : V → ℝ) : Prop :=
  (∑ x : V, d x * f x) = 0 ∧ (∑ x : V, d x * (sign x * f x)) = 0

theorem applyKernel_add (K : V → V → ℝ) (f g : V → ℝ) (x : V) :
    applyKernel K (fun y => f y + g y) x = applyKernel K f x + applyKernel K g x := by
  simp only [applyKernel, mul_add, sum_add_distrib]

theorem applyKernel_sub (K : V → V → ℝ) (f g : V → ℝ) (x : V) :
    applyKernel K (fun y => f y - g y) x = applyKernel K f x - applyKernel K g x := by
  simp only [applyKernel, mul_sub, sum_sub_distrib]

theorem scalar_self (d f : V → ℝ) : scalar d f f = squareMass d f := by
  apply sum_congr rfl
  intro x _
  ring

theorem scalar_applyKernel_symm (d : V → ℝ) (K : V → V → ℝ)
    (hrev : ∀ x y, d x * K x y = d y * K y x) (f g : V → ℝ) :
    scalar d f (applyKernel K g) = scalar d (applyKernel K f) g := by
  simp only [scalar, applyKernel, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  calc
    d y * f y * (K y x * g x) = (d y * K y x) * (f y * g x) := by ring
    _ = (d x * K x y) * (f y * g x) := by rw [hrev y x]
    _ = d x * (K x y * f y) * g x := by ring

theorem weighted_sum_applyKernel (d : V → ℝ) (K : V → V → ℝ)
    (hrev : ∀ x y, d x * K x y = d y * K y x) (hrow : ∀ x, ∑ y : V, K x y = 1)
    (f : V → ℝ) : (∑ x : V, d x * applyKernel K f x) = ∑ x : V, d x * f x := by
  simp only [applyKernel, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  calc
    _ = ∑ y : V, (d x * f x) * K x y := by
      apply sum_congr rfl
      intro y _
      calc
        d y * (K y x * f x) = (d y * K y x) * f x := by ring
        _ = (d x * f x) * K x y := by rw [hrev y x]; ring
    _ = _ := by rw [← mul_sum, hrow, mul_one]

theorem applyKernel_signed (K : V → V → ℝ) (sign f : V → ℝ)
    (hflip : ∀ x y, K x y ≠ 0 → sign y = -sign x) (x : V) :
    applyKernel K (fun y => sign y * f y) x = -sign x * applyKernel K f x := by
  simp only [applyKernel, mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases he : K x y = 0
  · simp [he]
  · rw [hflip x y he]
    ring

theorem centered_applyKernel (d : V → ℝ) (K : V → V → ℝ) (sign f : V → ℝ)
    (hrev : ∀ x y, d x * K x y = d y * K y x) (hrow : ∀ x, ∑ y : V, K x y = 1)
    (hflip : ∀ x y, K x y ≠ 0 → sign y = -sign x)
    (hf : centered d sign f) : centered d sign (applyKernel K f) := by
  refine ⟨(weighted_sum_applyKernel d K hrev hrow f).trans hf.1, ?_⟩
  have he := weighted_sum_applyKernel d K hrev hrow (fun y => sign y * f y)
  simp only [applyKernel_signed K sign f hflip, neg_mul, mul_neg, sum_neg_distrib] at he
  linarith only [he, hf.2]

theorem energy_as_quadratic (d : V → ℝ) (K : V → V → ℝ)
    (hrev : ∀ x y, d x * K x y = d y * K y x) (hrow : ∀ x, ∑ y : V, K x y = 1) (f : V → ℝ) :
    Erdos642FiniteCoarea.energy (fun x y => d x * K x y) f =
      2 * squareMass d f - 2 * scalar d f (applyKernel K f) := by
  unfold Erdos642FiniteCoarea.energy
  have hterm (x y : V) : (d x * K x y) * (f x - f y)^2 =
      (d x * K x y) * (f x)^2 + (d x * K x y) * (f y)^2 -
        2 * (d x * f x * (K x y * f y)) := by ring
  have hleft : (∑ x : V, ∑ y : V, (d x * K x y) * (f x)^2) = squareMass d f := by
    unfold squareMass
    apply sum_congr rfl
    intro x _
    calc
      _ = ∑ y : V, (d x * (f x)^2) * K x y := by
        exact sum_congr rfl fun y _ => by ring
      _ = _ := by rw [← mul_sum, hrow, mul_one]
  have hright : (∑ x : V, ∑ y : V, (d x * K x y) * (f y)^2) = squareMass d f := by
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_) hleft
    rw [hrev y x]
  simp only [hterm, sum_sub_distrib, sum_add_distrib, hleft, hright, ← mul_sum]
  change squareMass d f + squareMass d f - 2 * scalar d f (applyKernel K f) =
    2 * squareMass d f - 2 * scalar d f (applyKernel K f)
  ring

theorem signed_squareMass (d sign f : V → ℝ) (hsign : ∀ x, (sign x)^2 = 1) :
    squareMass d (fun x => sign x * f x) = squareMass d f := by
  unfold squareMass
  simp only [mul_pow, hsign, one_mul]

theorem signed_scalar_applyKernel (d : V → ℝ) (K : V → V → ℝ) (sign f : V → ℝ)
    (hsign : ∀ x, (sign x)^2 = 1) (hflip : ∀ x y, K x y ≠ 0 → sign y = -sign x) :
    scalar d (fun x => sign x * f x) (applyKernel K (fun x => sign x * f x)) =
      -scalar d f (applyKernel K f) := by
  simp only [scalar, applyKernel_signed K sign f hflip, ← sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  calc
    _ = -((sign x)^2 * (d x * f x * applyKernel K f x)) := by ring
    _ = _ := by rw [hsign, one_mul]

variable [DecidableEq V] [Nonempty V]

/-- The quadratic form of a bipartite kernel on vectors whose mean is zero
on each side is bounded in both signs by its conductance. -/
theorem rayleigh_abs_le (d : V → ℝ) (K : V → V → ℝ) (sign : V → ℝ)
    (hd : ∀ x, 0 ≤ d x) (hK : ∀ x y, 0 ≤ K x y)
    (hrev : ∀ x y, d x * K x y = d y * K y x) (hrow : ∀ x, ∑ y : V, K x y = 1)
    (hsign : ∀ x, (sign x)^2 = 1) (hflip : ∀ x y, K x y ≠ 0 → sign y = -sign x)
    {h : ℝ} (hh : 0 ≤ h)
    (hcut : ∀ S : Finset V, h * min (∑ x ∈ S, d x) (∑ x ∈ Sᶜ, d x) ≤
      Erdos642FiniteCoarea.cut (fun x y => d x * K x y) S)
    (f : V → ℝ) (hf : centered d sign f) :
    |scalar d f (applyKernel K f)| ≤ (1 - h^2/8) * squareMass d f := by
  have one_sided (g : V → ℝ) (hg : ∑ x : V, d x * g x = 0) :
      scalar d g (applyKernel K g) ≤ (1 - h^2/8) * squareMass d g := by
    have he := Erdos642FiniteCoarea.conductance_imp_poincare (fun x y => d x * K x y) d
      (fun x y => mul_nonneg (hd x) (hK x y)) hrev
      (fun x => by rw [← mul_sum, hrow, mul_one]) hh hcut g hg
    change h^2 * squareMass d g ≤ _ at he
    rw [energy_as_quadratic d K hrev hrow] at he
    linarith only [he]
  refine abs_le.mpr ⟨?_, one_sided f hf.1⟩
  have hneg := one_sided (fun x => sign x * f x) hf.2
  rw [signed_squareMass d sign f hsign, signed_scalar_applyKernel d K sign f hsign hflip] at hneg
  linarith only [hneg]

omit [DecidableEq V] [Nonempty V] in
/-- Polarization yields squared-norm contraction using only finite real sums. -/
theorem squared_norm_contraction (d : V → ℝ) (K : V → V → ℝ) (sign : V → ℝ)
    (hd : ∀ x, 0 ≤ d x) (hrev : ∀ x y, d x * K x y = d y * K y x)
    (hrow : ∀ x, ∑ y : V, K x y = 1)
    (hflip : ∀ x y, K x y ≠ 0 → sign y = -sign x)
    {a : ℝ} (ha : a ≤ 1)
    (hbound : ∀ f, centered d sign f →
      |scalar d f (applyKernel K f)| ≤ a * squareMass d f)
    (f : V → ℝ) (hf : centered d sign f) :
    squareMass d (applyKernel K f) ≤ a * squareMass d f := by
  let g := applyKernel K f
  have hg : centered d sign g := centered_applyKernel d K sign f hrev hrow hflip hf
  have hadd : centered d sign (fun x => f x + g x) := by
    constructor <;> simp only [mul_add, sum_add_distrib, hf.1, hf.2, hg.1, hg.2, zero_add]
  have hsub : centered d sign (fun x => f x - g x) := by
    constructor <;> simp only [mul_sub, sum_sub_distrib, hf.1, hf.2, hg.1, hg.2, sub_zero]
  have hsym : scalar d f (applyKernel K g) = squareMass d g := by
    rw [scalar_applyKernel_symm d K hrev, scalar_self]
  have hquad :
      scalar d (fun x => f x + g x) (applyKernel K (fun x => f x + g x)) -
        scalar d (fun x => f x - g x) (applyKernel K (fun x => f x - g x)) =
      4 * squareMass d g := by
    simp only [applyKernel_add, applyKernel_sub, scalar, ← sum_sub_distrib]
    calc
      _ = 2 * (scalar d f (applyKernel K g) + scalar d g g) := by
        simp only [scalar, mul_add, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => by dsimp only [g]; ring
      _ = _ := by rw [hsym, scalar_self]; ring
  have hmass : squareMass d (fun x => f x + g x) + squareMass d (fun x => f x - g x) =
      2 * (squareMass d f + squareMass d g) := by
    simp only [squareMass, mul_add, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  have hup := (abs_le.mp (hbound _ hadd)).2
  have hlo := (abs_le.mp (hbound _ hsub)).1
  have hboth : 4 * squareMass d g ≤ 2 * (a * (squareMass d f + squareMass d g)) := by
    rw [← hquad, ← mul_left_comm, ← hmass, mul_add]
    linarith only [hup, hlo]
  have hp : 0 ≤ squareMass d g := sum_nonneg fun x _ => mul_nonneg (hd x) (sq_nonneg _)
  have hscale := mul_le_mul_of_nonneg_right ha hp
  linarith only [hboth, hscale]

omit [DecidableEq V] [Nonempty V] in
/-- The k-step action on a payoff function, with the start vertex as argument. -/
def evolve (K : V → V → ℝ) (f : V → ℝ) : ℕ → V → ℝ
  | 0 => f
  | n + 1 => applyKernel K (evolve K f n)

omit [DecidableEq V] [Nonempty V] in
theorem evolve_sub (K : V → V → ℝ) (f g : V → ℝ) (k : ℕ) :
    evolve K (fun x => f x - g x) k = fun x => evolve K f k x - evolve K g k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    simp only [evolve, ih, applyKernel_sub]

omit [DecidableEq V] [Nonempty V] in
theorem evolve_centered (d : V → ℝ) (K : V → V → ℝ) (sign : V → ℝ)
    (hrev : ∀ x y, d x * K x y = d y * K y x) (hrow : ∀ x, ∑ y : V, K x y = 1)
    (hflip : ∀ x y, K x y ≠ 0 → sign y = -sign x)
    (f : V → ℝ) (hf : centered d sign f) (k : ℕ) :
    centered d sign (evolve K f k) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact centered_applyKernel d K sign _ hrev hrow hflip ih

omit [DecidableEq V] [Nonempty V] in
/-- Squared norm after k steps on the simultaneous mean-zero subspace. -/
theorem evolve_squareMass_le (d : V → ℝ) (K : V → V → ℝ) (sign : V → ℝ)
    (hd : ∀ x, 0 ≤ d x) (hrev : ∀ x y, d x * K x y = d y * K y x)
    (hrow : ∀ x, ∑ y : V, K x y = 1)
    (hflip : ∀ x y, K x y ≠ 0 → sign y = -sign x)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hbound : ∀ f, centered d sign f →
      |scalar d f (applyKernel K f)| ≤ a * squareMass d f)
    (f : V → ℝ) (hf : centered d sign f) (k : ℕ) :
    squareMass d (evolve K f k) ≤ a^k * squareMass d f := by
  induction k with
  | zero => simp [evolve]
  | succ k ih =>
    have hcen := evolve_centered d K sign hrev hrow hflip f hf k
    calc
      _ ≤ a * squareMass d (evolve K f k) :=
        squared_norm_contraction d K sign hd hrev hrow hflip ha1 hbound _ hcen
      _ ≤ a * (a^k * squareMass d f) := mul_le_mul_of_nonneg_left ih ha
      _ = _ := by rw [pow_succ]; ring

omit [DecidableEq V] [Nonempty V] in
theorem applyKernel_sign (K : V → V → ℝ) (sign : V → ℝ)
    (hrow : ∀ x, ∑ y : V, K x y = 1)
    (hflip : ∀ x y, K x y ≠ 0 → sign y = -sign x) (x : V) :
    applyKernel K sign x = -sign x := by
  have hOne : applyKernel K (fun _ => 1) x = 1 := by simpa only [applyKernel, mul_one] using hrow x
  simpa only [mul_one, hOne] using applyKernel_signed K sign (fun _ => 1) hflip x

omit [DecidableEq V] [Nonempty V] in
theorem weighted_sign_zero (d : V → ℝ) (K : V → V → ℝ) (sign : V → ℝ)
    (hrev : ∀ x y, d x * K x y = d y * K y x)
    (hrow : ∀ x, ∑ y : V, K x y = 1)
    (hflip : ∀ x y, K x y ≠ 0 → sign y = -sign x) :
    (∑ x : V, d x * sign x) = 0 := by
  have he := weighted_sum_applyKernel d K hrev hrow sign
  simp only [applyKernel_sign K sign hrow hflip, mul_neg, sum_neg_distrib] at he
  linarith

omit [DecidableEq V] [Nonempty V] in
theorem evolve_affine_sign (K : V → V → ℝ) (sign : V → ℝ)
    (hrow : ∀ x, ∑ y : V, K x y = 1)
    (hflip : ∀ x y, K x y ≠ 0 → sign y = -sign x) (c s : ℝ) (k : ℕ) (u : V) :
    evolve K (fun x => c * (1 + sign x * s)) k u =
      c * (1 + (-1 : ℝ)^k * sign u * s) := by
  induction k generalizing u with
  | zero => simp [evolve]
  | succ k ih =>
    simp only [evolve, applyKernel, ih]
    have hterm (x : V) :
        K u x * (c * (1 + (-1 : ℝ)^k * sign x * s)) =
          c * K u x + c * ((-1 : ℝ)^k * s) * (K u x * sign x) := by ring
    simp only [hterm, sum_add_distrib, ← mul_sum, hrow u, mul_one]
    have hsign : (∑ x : V, K u x * sign x) = -sign u := applyKernel_sign K sign hrow hflip u
    rw [hsign, pow_succ]
    ring

omit [Nonempty V] in
/-- Pointwise mixing around the degree-weighted parity correction. -/
theorem evolve_point_error (d : V → ℝ) (K : V → V → ℝ) (sign : V → ℝ)
    (hd : ∀ x, 0 < d x)
    (hrev : ∀ x y, d x * K x y = d y * K y x) (hrow : ∀ x, ∑ y : V, K x y = 1)
    (hsign : ∀ x, (sign x)^2 = 1)
    (hflip : ∀ x y, K x y ≠ 0 → sign y = -sign x)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hbound : ∀ f, centered d sign f →
      |scalar d f (applyKernel K f)| ≤ a * squareMass d f)
    (k : ℕ) (u v : V) :
    |evolve K (fun x => if x = v then 1 else 0) k u -
      (d v / ∑ x : V, d x) * (1 + (-1 : ℝ)^k * sign u * sign v)| ≤
        Real.sqrt (a^k * d v / d u) := by
  classical
  let D := ∑ x : V, d x
  let c := d v / D
  let p (x : V) : ℝ := if x = v then 1 else 0
  let b (x : V) := c * (1 + sign x * sign v)
  let f (x : V) := p x - b x
  have hD : 0 < D :=
    (hd v).trans_le (single_le_sum (f := d) (fun x _ => (hd x).le) (mem_univ v))
  have hc : c * D = d v := div_mul_cancel₀ _ hD.ne'
  have hsd := weighted_sign_zero d K sign hrev hrow hflip
  have hpsum : (∑ x : V, d x * p x) = d v := by simp [p, mul_ite]
  have hpSign : (∑ x : V, d x * (sign x * p x)) = d v * sign v := by simp [p, mul_ite]
  have hbTerm (x : V) : d x * b x = c * d x + (c * sign v) * (d x * sign x) := by
    dsimp only [b]
    ring
  have hbsum : (∑ x : V, d x * b x) = d v := by
    simp only [hbTerm, sum_add_distrib, ← mul_sum, hsd, mul_zero, add_zero]
    exact hc
  have hbSignTerm (x : V) : d x * (sign x * b x) =
      c * (d x * sign x) + (c * sign v) * d x := by
    dsimp only [b]
    linear_combination (c * sign v * d x) * hsign x
  have hbSign : (∑ x : V, d x * (sign x * b x)) = d v * sign v := by
    simp only [hbSignTerm, sum_add_distrib, ← mul_sum, hsd, mul_zero, zero_add]
    calc
      c * sign v * D = (c * D) * sign v := by ring
      _ = _ := by rw [hc]
  have hf : centered d sign f := by
    constructor <;> simp only [f, mul_sub, sum_sub_distrib, hpsum, hpSign, hbsum, hbSign, sub_self]
  have horthTerm (x : V) : d x * f x * b x =
      c * (d x * f x) + (c * sign v) * (d x * (sign x * f x)) := by
    dsimp only [b]
    ring
  have horth : scalar d f b = 0 := by
    simp only [scalar, horthTerm, sum_add_distrib, ← mul_sum, hf.1, hf.2, mul_zero, add_zero]
  have hpEq (x : V) : p x = f x + b x := by
    dsimp only [f]
    ring
  have hMassSplit : squareMass d p =
      squareMass d f + 2 * scalar d f b + squareMass d b := by
    simp only [squareMass, scalar, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [hpEq x]
    ring
  have hpMass : squareMass d p = d v := by simp [squareMass, p, ite_pow, mul_ite]
  have hMass : squareMass d f ≤ d v := by
    have hnonneg : 0 ≤ squareMass d b := sum_nonneg fun x _ => mul_nonneg (hd x).le (sq_nonneg _)
    linarith only [hMassSplit, horth, hpMass, hnonneg]
  have he := evolve_squareMass_le d K sign (fun x => (hd x).le) hrev hrow hflip ha ha1
    hbound f hf k
  have hu : d u * (evolve K f k u)^2 ≤ squareMass d (evolve K f k) :=
    single_le_sum (fun x _ => mul_nonneg (hd x).le (sq_nonneg _)) (mem_univ u)
  have hsq : (evolve K f k u)^2 ≤ a^k * d v / d u :=
    (le_div_iff₀ (hd u)).mpr (by
      rw [mul_comm]
      exact hu.trans (he.trans (mul_le_mul_of_nonneg_left hMass (pow_nonneg ha _))))
  have habs := Real.le_sqrt_of_sq_le
    (show |evolve K f k u|^2 ≤ a^k * d v / d u by simpa only [sq_abs] using hsq)
  change |evolve K (fun x => p x - b x) k u| ≤ _ at habs
  simp only [evolve_sub, b, evolve_affine_sign K sign hrow hflip] at habs
  exact habs

end Erdos642BipartiteContraction

end Erdos642BipartiteContractionFile

section Erdos642ExpansionConductanceFile

/- Finite cut conductance for the expanding graphs in Erdős 642. -/

namespace Erdos642ExpansionConductance

open Finset SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A neighborhood count regarded as a weight. -/
def adjWeight (u v : V) : ℝ := if G.Adj u v then 1 else 0

/-- The unnormalized degree measure of a vertex set. -/
def degreeVolume (S : Finset V) : ℝ := ∑ v ∈ S, (G.degree v : ℝ)

/-- Every crossing edge is counted once, oriented from the set to its complement. -/
def cutCapacity (S : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, adjWeight G u v

omit [Fintype V] [DecidableEq V] in
theorem adjWeight_symm (u v : V) : adjWeight G u v = adjWeight G v u := by
  simp only [adjWeight, adj_comm (G := G) (u := u) (v := v)]

theorem cutCapacity_compl (S : Finset V) : cutCapacity G Sᶜ = cutCapacity G S := by
  unfold cutCapacity
  rw [compl_compl, sum_comm]
  simp only [adjWeight_symm G]

theorem cutCapacity_eq_ncard (S : Finset V) :
    cutCapacity G S =
      ({e ∈ G.edgeSet | ∃ u v : V, u ∈ S ∧ v ∉ S ∧ e = s(u, v)}.ncard : ℝ) := by
  classical
  let pairs := (S ×ˢ Sᶜ).filter (fun uv : V × V => G.Adj uv.1 uv.2)
  let m (uv : V × V) : Sym2 V := s(uv.1, uv.2)
  have hpairs : cutCapacity G S = (pairs.card : ℝ) := by
    rw [show (pairs.card : ℝ) = ∑ x ∈ pairs, (1 : ℝ) by simp]
    dsimp only [pairs, cutCapacity, adjWeight]
    rw [sum_filter, sum_product]
  have hinj : Set.InjOn m (pairs : Set (V × V)) := by
    rintro ⟨u, v⟩ huv ⟨x, y⟩ hxy heq
    change s(u, v) = s(x, y) at heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · have ha := mem_product.mp (mem_filter.mp huv).1
      have hb := mem_product.mp (mem_filter.mp hxy).1
      exact ((mem_compl.mp hb.2) ha.1).elim
  rw [hpairs, ← card_image_of_injOn hinj, Set.ncard_eq_toFinset_card]
  congr 2
  ext e
  simp only [mem_image, Set.Finite.mem_toFinset, Set.mem_sep_iff]
  constructor
  · rintro ⟨⟨u, v⟩, huv, rfl⟩
    have hp := mem_product.mp (mem_filter.mp huv).1
    exact ⟨(G.mem_edgeSet).mpr (mem_filter.mp huv).2,
      u, v, hp.1, mem_compl.mp hp.2, rfl⟩
  · rintro ⟨he, u, v, hu, hv, rfl⟩
    exact ⟨(u, v), mem_filter.mpr ⟨mem_product.mpr ⟨hu, mem_compl.mpr hv⟩,
      (G.mem_edgeSet).mp he⟩, rfl⟩

/-- Cardinal expansion and a uniform degree upper bound imply volume conductance. -/
theorem min_volume_conductance {a D : ℝ} (ha : 0 ≤ a) (hD : 0 < D)
    (hmax : ∀ x, (G.degree x : ℝ) ≤ D)
    (hexp : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V → a * S.card ≤ cutCapacity G S)
    (S : Finset V) :
    (a / D) * min (degreeVolume G S) (degreeVolume G Sᶜ) ≤ cutCapacity G S := by
  have hvol (T : Finset V) : degreeVolume G T ≤ D * T.card := by
    calc
      degreeVolume G T ≤ ∑ _ ∈ T, D := sum_le_sum fun v _ => hmax v
      _ = _ := by simp [mul_comm]
  have hcoef : 0 ≤ a / D := div_nonneg ha hD.le
  have hcancel (T : Finset V) : (a / D) * (D * T.card) = a * T.card := by
    field_simp
  by_cases hs : 2 * S.card ≤ Fintype.card V
  · exact (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (hvol S)) hcoef).trans
      ((hcancel S).le.trans (hexp S hs))
  · have hsc : 2 * Sᶜ.card ≤ Fintype.card V := by
      rw [card_compl]
      omega
    rw [← cutCapacity_compl G S]
    exact (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (hvol Sᶜ)) hcoef).trans
      ((hcancel Sᶜ).le.trans (hexp Sᶜ hsc))

/-- The exact conductance form of the average-degree expansion in DMMS. -/
theorem conductance_of_average_degree_expansion [Nonempty V]
    {lam K av : ℝ} (hlam : 0 ≤ lam) (hK : 0 < K) (hav : 0 < av)
    (hMean : av = (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ))
    (hreg : ∀ x y, (G.degree x : ℝ) ≤ K * (G.degree y : ℝ))
    (hexp : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      lam * av * S.card ≤
        ({e ∈ G.edgeSet | ∃ u v : V, u ∈ S ∧ v ∉ S ∧ e = s(u, v)}.ncard : ℝ))
    (S : Finset V) :
    (lam / K) * min (degreeVolume G S) (degreeVolume G Sᶜ) ≤ cutCapacity G S := by
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hmax (x : V) : (G.degree x : ℝ) ≤ K * av := by
    calc
      (G.degree x : ℝ) = (∑ _ : V, (G.degree x : ℝ)) / Fintype.card V := by
        simp [hV.ne']
      _ ≤ (∑ y : V, K * (G.degree y : ℝ)) / Fintype.card V :=
        div_le_div_of_nonneg_right (sum_le_sum fun y _ => hreg x y) hV.le
      _ = K * av := by rw [← mul_sum, hMean, mul_div_assoc]
  have hratio : (lam * av) / (K * av) = lam / K := by
    field_simp
  rw [← hratio]
  apply min_volume_conductance G (mul_nonneg hlam hav.le) (mul_pos hK hav) hmax _ S
  intro T hT
  rw [cutCapacity_eq_ncard]
  exact hexp T hT

end Erdos642ExpansionConductance

end Erdos642ExpansionConductanceFile

section Erdos642WalkMixingFile

/- Quantitative mixing of the finite graph walk, including its parity correction. -/

namespace Erdos642WalkMixing

open Finset SimpleGraph
open scoped BigOperators

/-- A conservative integral mixing scale leaves room for rounding. -/
theorem sqrt_error_at_scale {L M r : ℝ} (hL : 1 ≤ L) (hM : 100 ≤ M)
    (hr : 0 ≤ r) (hr100 : r ≤ 100) {t : ℕ}
    (ht : 10^9 * L^2 * Real.log M ≤ (t : ℝ)) :
    Real.sqrt ((1 - (1 / (1000*L))^2/8)^t * r) ≤ 1 / M^2 := by
  let z := (1 / (1000*L))^2 / 8
  have hL₀ : 0 < L := by linarith
  have hM₀ : 0 < M := by linarith
  have hlog : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
  have hz : z = 1 / (8000000 * L^2) := by
    dsimp only [z]
    field_simp
    ring
  have hden : (0 : ℝ) < 8000000 * L^2 := by positivity
  have hz1 : z ≤ 1 := by
    rw [hz]
    apply (div_le_one hden).mpr
    nlinarith only [hL, sq_nonneg (L - 1)]
  have hzt : 8 * Real.log M ≤ z * (t : ℝ) := by
    rw [hz, one_div_mul_eq_div]
    apply (le_div_iff₀ hden).mpr
    calc
      _ = 64000000 * L^2 * Real.log M := by ring
      _ ≤ 10^9 * L^2 * Real.log M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg L)) hlog
      _ ≤ _ := ht
  have hpow : (1-z)^t ≤ Real.exp (-(8*Real.log M)) := by
    calc
      _ ≤ Real.exp (-z)^t := pow_le_pow_left₀ (sub_nonneg.mpr hz1) (by
        simpa only [neg_add_eq_sub] using Real.add_one_le_exp (-z)) _
      _ = Real.exp (-(z*(t:ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg hzt)
  have hexp : Real.exp (-(8*Real.log M)) = 1 / M^8 := by
    rw [Real.exp_neg, show (8 : ℝ) * Real.log M = (8 : ℕ) * Real.log M from rfl,
      Real.exp_nat_mul, Real.exp_log hM₀, one_div]
  change Real.sqrt ((1-z)^t * r) ≤ 1 / M^2
  apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    _ ≤ Real.exp (-(8*Real.log M)) * 100 :=
      mul_le_mul hpow hr100 hr (Real.exp_nonneg _)
    _ = 100 / M^8 := by rw [hexp]; ring
    _ ≤ (1 / M^2)^2 := by
      rw [div_pow, one_pow, ← pow_mul]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      norm_num only [Nat.reduceMul, one_mul]
      have hM4 : 100 ≤ M^4 := hM.trans
        (by simpa only [pow_one] using (pow_le_pow_right₀ (show 1 ≤ M by linarith)
          (by decide : (1 : ℕ) ≤ 4)))
      calc
        _ ≤ M^4 * M^4 := mul_le_mul_of_nonneg_right hM4 (by positivity)
        _ = _ := by ring

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem evolve_point_eq_walkWeight (t : ℕ) (u v : V) :
    Erdos642BipartiteContraction.evolve (Erdos642RandomWalkKernel.step G)
      (fun x => if x = v then 1 else 0) t u =
      Erdos642RandomWalkKernel.walkWeight G t u v := by
  induction t generalizing u with
  | zero => rfl
  | succ t ih =>
    simp only [Erdos642BipartiteContraction.evolve,
      Erdos642BipartiteContraction.applyKernel, Erdos642RandomWalkKernel.walkWeight_succ, ih]

lemma sign_of_fin_two (i : Fin 2) : (((-1 : ℝ)^i.val)^2) = 1 := by
  fin_cases i <;> norm_num

lemma sign_flip_of_fin_two {i j : Fin 2} (h : i ≠ j) :
    (-1 : ℝ)^j.val = -((-1 : ℝ)^i.val) := by
  fin_cases i <;> fin_cases j <;> simp_all

/-- Pointwise walk mixing on the parity-compatible side of a bipartite graph. -/
theorem parity_walk_error [Nonempty V] (C : G.Coloring (Fin 2)) (hPos : ∀ u, 0 < G.degree u)
    {h : ℝ} (hh : 0 ≤ h) (hupper : h^2 ≤ 8)
    (hcut : ∀ S : Finset V, h * min
        (Erdos642ExpansionConductance.degreeVolume G S)
        (Erdos642ExpansionConductance.degreeVolume G Sᶜ) ≤
      Erdos642ExpansionConductance.cutCapacity G S)
    (t : ℕ) (u v : V) (hparity : ((C u).val + (C v).val + t) ≡ 0 [MOD 2]) :
    |Erdos642RandomWalkKernel.walkWeight G t u v -
        (2 * (G.degree v : ℝ) / ∑ x : V, (G.degree x : ℝ))| ≤
      Real.sqrt ((1 - h^2/8)^t * (G.degree v : ℝ) / (G.degree u : ℝ)) := by
  let d (x : V) := (G.degree x : ℝ)
  let K := Erdos642RandomWalkKernel.step G
  let sign (x : V) := (-1 : ℝ)^(C x).val
  have hd (x : V) : 0 < d x := by
    change (0 : ℝ) < (G.degree x : ℝ)
    exact_mod_cast hPos x
  have hK (x y : V) : 0 ≤ K x y := Erdos642RandomWalkKernel.step_nonneg G x y
  have hrev (x y : V) : d x * K x y = d y * K y x := by
    simpa only [d, K, Erdos642RandomWalkKernel.walkWeight_one] using
      Erdos642RandomWalkKernel.walkWeight_balance G hPos 1 x y
  have hrow (x : V) : ∑ y : V, K x y = 1 := Erdos642RandomWalkKernel.sum_step G hPos x
  have hsign (x : V) : (sign x)^2 = 1 := sign_of_fin_two (C x)
  have hflip (x y : V) (hxy : K x y ≠ 0) : sign y = -sign x := by
    apply sign_flip_of_fin_two
    apply C.map_adj
    exact (Erdos642RandomWalkKernel.step_pos_iff_adj G x y).mp
      (lt_of_le_of_ne (hK x y) (Ne.symm hxy))
  have hw (x y : V) : d x * K x y = Erdos642ExpansionConductance.adjWeight G x y := by
    by_cases ha : G.Adj x y <;>
      simp [d, K, Erdos642RandomWalkKernel.step, Erdos642ExpansionConductance.adjWeight, ha, (hd x).ne']
  have hcut' (S : Finset V) : h * min (∑ x ∈ S, d x) (∑ x ∈ Sᶜ, d x) ≤
      Erdos642FiniteCoarea.cut (fun x y => d x * K x y) S := by
    simpa only [Erdos642FiniteCoarea.cut, hw, Erdos642ExpansionConductance.cutCapacity,
      Erdos642ExpansionConductance.degreeVolume] using hcut S
  have hbound := Erdos642BipartiteContraction.rayleigh_abs_le d K sign
    (fun x => (hd x).le) hK hrev hrow hsign hflip hh hcut'
  have hErr := Erdos642BipartiteContraction.evolve_point_error d K sign hd hrev hrow hsign hflip
    (a := 1 - h^2/8) (by linarith only [hupper]) (by linarith only [sq_nonneg h]) hbound t u v
  rw [evolve_point_eq_walkWeight G] at hErr
  have heven : Even (t + (C u).val + (C v).val) := by
    rw [Nat.even_iff]
    change ((C u).val + (C v).val + t) % 2 = 0 % 2 at hparity
    simpa only [Nat.add_comm t ((C u).val + (C v).val), Nat.add_assoc] using hparity
  have hparity' : (-1 : ℝ)^t * sign u * sign v = 1 := by
    dsimp only [sign]
    rw [← pow_add, ← pow_add, heven.neg_one_pow]
  rw [hparity'] at hErr
  rw [show (d v / ∑ x : V, d x) * (1+1) = 2*d v / ∑ x : V, d x by ring] at hErr
  exact hErr

/-- The endpoint estimates used in the forest and self-avoidance arguments. -/
private theorem uniform_walk_bounds_with_slack [Nonempty V] (C : G.Coloring (Fin 2))
    (hPos : ∀ u, 0 < G.degree u)
    (hreg : ∀ u v, (G.degree u : ℝ) ≤ 100 * (G.degree v : ℝ))
    (hsize : 100 ≤ Fintype.card V) {L av : ℝ} (hL : 1 ≤ L)
    (hMean : av = (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ))
    (hexp : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      (1 / (10*L)) * av * S.card ≤
        ({e ∈ G.edgeSet | ∃ u v : V, u ∈ S ∧ v ∉ S ∧ e = s(u,v)}.ncard : ℝ)) :
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ 2 * 10^9 * L^2 * Real.log (Fintype.card V : ℝ) ∧
      ∀ t : ℕ, k ≤ t → ∀ u v : V,
        Erdos642RandomWalkKernel.walkWeight G t u v ≤ 400 / (Fintype.card V : ℝ) ∧
        (((C u).val + (C v).val + t) ≡ 0 [MOD 2] →
          1 / (100 * (Fintype.card V : ℝ)) ≤ Erdos642RandomWalkKernel.walkWeight G t u v) := by
  classical
  let M := (Fintype.card V : ℝ)
  let d (v : V) := (G.degree v : ℝ)
  let D := ∑ x : V, d x
  let h := 1 / (1000*L)
  have hM : 100 ≤ M := by
    change (100 : ℝ) ≤ (Fintype.card V : ℝ)
    exact_mod_cast hsize
  have hM₀ : 0 < M := by linarith
  have hL₀ : 0 < L := by linarith
  have hd (v : V) : 0 < d v := by
    change (0 : ℝ) < (G.degree v : ℝ)
    exact_mod_cast hPos v
  have hD : 0 < D := by
    inhabit V
    exact (hd default).trans_le (single_le_sum (f := d) (fun x _ => (hd x).le)
      (mem_univ default))
  have hav : 0 < av := by rw [hMean]; exact div_pos hD hM₀
  have hcut (S : Finset V) :
      h * min (Erdos642ExpansionConductance.degreeVolume G S)
          (Erdos642ExpansionConductance.degreeVolume G Sᶜ) ≤
        Erdos642ExpansionConductance.cutCapacity G S := by
    have he := Erdos642ExpansionConductance.conductance_of_average_degree_expansion G
      (lam := 1/(10*L)) (K := 100) (by positivity) (by norm_num) hav hMean hreg hexp S
    rw [show (1 / (10 * L))/100 = h by dsimp only [h]; ring] at he
    exact he
  have hh₀ : 0 < h := by dsimp only [h]; positivity
  have hh1 : h ≤ 1 := by dsimp only [h]; exact (div_le_one (by positivity)).2 (by linarith)
  have hh8 : h^2 ≤ 8 := by nlinarith [mul_nonneg hh₀.le (sub_nonneg.mpr hh1)]
  have hLog : 1 ≤ Real.log M := by
    apply (Real.le_log_iff_exp_le hM₀).2
    linarith only [Real.exp_one_lt_d9, hM]
  let p := 10^9 * L^2 * Real.log M
  let k := ⌈p⌉₊
  have hp : 1 ≤ p := by
    have hl : 1 ≤ L^2 := by nlinarith only [hL, sq_nonneg (L - 1)]
    dsimp only [p]
    have hcoeff : (1:ℝ) ≤ 10^9 * L^2 := by nlinarith only [hl]
    simpa only [mul_one] using mul_le_mul hcoeff hLog (by norm_num) (by positivity)
  have hkreal : p ≤ (k:ℝ) := Nat.le_ceil p
  have hk : 0 < k := by
    have : (0 : ℝ) < (k : ℝ) := (by linarith : (0:ℝ) < p).trans_le hkreal
    exact_mod_cast this
  refine ⟨k, hk, ?_, ?_⟩
  · have hceil : (k : ℝ) < p + 1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ p)
    change (k : ℝ) ≤ 2 * 10^9 * L^2 * Real.log M
    have hratio : 2 * 10^9 * L^2 * Real.log M = 2*p := by dsimp only [p]; ring
    rw [hratio]
    linarith
  intro t ht u v
  have ht' : p ≤ (t : ℝ) := hkreal.trans (by exact_mod_cast ht)
  by_cases hp' : ((C u).val + (C v).val + t) ≡ 0 [MOD 2]
  · have hratio : d v / d u ≤ 100 := (div_le_iff₀ (hd u)).2 (hreg v u)
    have he := (parity_walk_error G C hPos hh₀.le hh8 hcut t u v hp').trans (by
      simpa only [h, d, div_eq_mul_inv, mul_assoc] using
        sqrt_error_at_scale hL hM (div_nonneg (hd v).le (hd u).le) hratio ht')
    change |Erdos642RandomWalkKernel.walkWeight G t u v - 2*d v/D| ≤ 1/M^2 at he
    have hlo : D ≤ M * (100 * d v) := by
      calc
        D ≤ ∑ _ : V, 100 * d v := sum_le_sum fun u _ => hreg u v
        _ = _ := by simp [M]
    have hhi : M * d v ≤ 100 * D := by
      calc
        M * d v = ∑ _ : V, d v := by simp [M]
        _ ≤ ∑ x : V, 100 * d x := sum_le_sum fun x _ => hreg v x
        _ = _ := by rw [← mul_sum]
    have hloBase : 2/(100*M) ≤ 2*d v/D :=
      (div_le_div_iff₀ (by positivity) hD).2 (by nlinarith only [hlo])
    have hhiBase : 2*d v/D ≤ 200/M :=
      (div_le_div_iff₀ hD hM₀).2 (by nlinarith only [hhi])
    have hsmall : 1/M^2 ≤ 1/(100*M) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [mul_le_mul_of_nonneg_right hM hM₀.le]
    have hlarge : 1/(100*M) ≤ 200/M := by
      apply (div_le_div_iff₀ (by positivity) hM₀).2
      linarith
    have hl' : 2/(100*M) = 2*(1/(100*M)) := by ring
    have hh' : 400/M = 2*(200/M) := by ring
    obtain ⟨hleft, hright⟩ := abs_le.mp he
    change Erdos642RandomWalkKernel.walkWeight G t u v ≤ 400/M ∧
      (_ → 1/(100*M) ≤ Erdos642RandomWalkKernel.walkWeight G t u v)
    rw [hh']
    refine ⟨by linarith only [hright, hhiBase, hsmall, hlarge], fun _ => ?_⟩
    linarith only [hleft, hsmall, hl', hloBase]
  · have hwrong : ((C u).val + (C v).val + t) ≡ 1 [MOD 2] := by
      change ((C u).val + (C v).val + t) % 2 ≠ 0 % 2 at hp'
      change ((C u).val + (C v).val + t) % 2 = 1 % 2
      omega
    rw [Erdos642RandomWalkKernel.walkWeight_zero_of_wrong_parity G C t u v hwrong]
    exact ⟨by positivity, fun q => (hp' q).elim⟩

/-- An odd common stride ensures each residue sequence alternates bipartition sides. -/
theorem uniform_walk_bounds_odd [Nonempty V] (C : G.Coloring (Fin 2)) (hPos : ∀ u, 0 < G.degree u)
    (hreg : ∀ u v, (G.degree u : ℝ) ≤ 100 * (G.degree v : ℝ))
    (hsize : 100 ≤ Fintype.card V) {L av : ℝ} (hL : 1 ≤ L)
    (hMean : av = (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ))
    (hexp : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      (1 / (10*L)) * av * S.card ≤
        ({e ∈ G.edgeSet | ∃ u v : V, u ∈ S ∧ v ∉ S ∧ e = s(u,v)}.ncard : ℝ)) :
    ∃ k : ℕ, 0 < k ∧ Odd k ∧ (k : ℝ) ≤ 10^10 * L^2 * Real.log (Fintype.card V : ℝ) ∧
      ∀ t : ℕ, k ≤ t → ∀ u v : V,
        Erdos642RandomWalkKernel.walkWeight G t u v ≤ 400 / (Fintype.card V : ℝ) ∧
        (((C u).val + (C v).val + t) ≡ 0 [MOD 2] →
          1 / (100 * (Fintype.card V : ℝ)) ≤ Erdos642RandomWalkKernel.walkWeight G t u v) := by
  obtain ⟨j, hj, hjBound, hjMix⟩ :=
    uniform_walk_bounds_with_slack G C hPos hreg hsize hL hMean hexp
  refine ⟨2*j+1, by omega, ⟨j, rfl⟩, ?_, fun t ht => hjMix t (by omega)⟩
  let M := (Fintype.card V : ℝ)
  have hM : (100 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hsize
  have hLog : 1 ≤ Real.log M := by
    apply (Real.le_log_iff_exp_le (by dsimp [M]; linarith)).2
    dsimp only [M]
    linarith only [Real.exp_one_lt_d9, hM]
  have hUnit : 1 ≤ 10^9 * L^2 * Real.log M := by
    have hLp : 1 ≤ L^2 := by nlinarith only [hL, sq_nonneg (L-1)]
    have hc : (1 : ℝ) ≤ 10^9 * L^2 := by nlinarith only [hLp]
    simpa only [mul_one] using mul_le_mul hc hLog (by norm_num) (by positivity)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  change 2 * (j : ℝ) + 1 ≤ 10^10 * L^2 * Real.log M
  change (j : ℝ) ≤ 2 * 10^9 * L^2 * Real.log M at hjBound
  nlinarith only [hjBound, hUnit]
end Erdos642WalkMixing

end Erdos642WalkMixingFile


namespace Erdos642WalkMixing
open Finset SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem uniform_walk_error [Nonempty V] (C : G.Coloring (Fin 2))
    (hPos : ∀ u, 0 < G.degree u)
    (hreg : ∀ u v, (G.degree u : ℝ) ≤ 100 * (G.degree v : ℝ))
    (hsize : 100 ≤ Fintype.card V) {L av : ℝ} (hL : 1 ≤ L)
    (hMean : av = (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ))
    (hexp : ∀ S : Finset V, 2 * S.card ≤ Fintype.card V →
      (1 / (10*L)) * av * S.card ≤
        ({e ∈ G.edgeSet | ∃ u v : V, u ∈ S ∧ v ∉ S ∧ e = s(u,v)}.ncard : ℝ)) :
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) ≤ 2 * 10^9 * L^2 * Real.log (Fintype.card V : ℝ) ∧
      ∀ t : ℕ, k ≤ t → ∀ u v : V,
        |Erdos642RandomWalkKernel.walkWeight G t u v -
          (if ((C u).val + (C v).val + t) ≡ 0 [MOD 2] then
            2 * (G.degree v : ℝ) / ∑ x : V, (G.degree x : ℝ) else 0)| ≤
          1 / (Fintype.card V : ℝ)^2 := by
  classical
  let M := (Fintype.card V : ℝ)
  let d (v : V) := (G.degree v : ℝ)
  let D := ∑ x : V, d x
  let h := 1 / (1000*L)
  have hM : 100 ≤ M := by
    change (100 : ℝ) ≤ (Fintype.card V : ℝ)
    exact_mod_cast hsize
  have hM₀ : 0 < M := by linarith
  have hL₀ : 0 < L := by linarith
  have hd (v : V) : 0 < d v := by
    change (0 : ℝ) < (G.degree v : ℝ)
    exact_mod_cast hPos v
  have hD : 0 < D := by
    inhabit V
    exact (hd default).trans_le (single_le_sum (f := d) (fun x _ => (hd x).le)
      (mem_univ default))
  have hav : 0 < av := by rw [hMean]; exact div_pos hD hM₀
  have hcut (S : Finset V) :
      h * min (Erdos642ExpansionConductance.degreeVolume G S)
          (Erdos642ExpansionConductance.degreeVolume G Sᶜ) ≤
        Erdos642ExpansionConductance.cutCapacity G S := by
    have he := Erdos642ExpansionConductance.conductance_of_average_degree_expansion G
      (lam := 1/(10*L)) (K := 100) (by positivity) (by norm_num) hav hMean hreg hexp S
    rw [show (1 / (10 * L))/100 = h by dsimp only [h]; ring] at he
    exact he
  have hh₀ : 0 < h := by dsimp only [h]; positivity
  have hh1 : h ≤ 1 := by dsimp only [h]; exact (div_le_one (by positivity)).2 (by linarith)
  have hh8 : h^2 ≤ 8 := by nlinarith [mul_nonneg hh₀.le (sub_nonneg.mpr hh1)]
  have hLog : 1 ≤ Real.log M := by
    apply (Real.le_log_iff_exp_le hM₀).2
    linarith only [Real.exp_one_lt_d9, hM]
  let p := 10^9 * L^2 * Real.log M
  let k := ⌈p⌉₊
  have hp : 1 ≤ p := by
    have hl : 1 ≤ L^2 := by nlinarith only [hL, sq_nonneg (L - 1)]
    dsimp only [p]
    have hcoeff : (1:ℝ) ≤ 10^9 * L^2 := by nlinarith only [hl]
    simpa only [mul_one] using mul_le_mul hcoeff hLog (by norm_num) (by positivity)
  have hkreal : p ≤ (k:ℝ) := Nat.le_ceil p
  have hk : 0 < k := by
    have : (0 : ℝ) < (k : ℝ) := (by linarith : (0:ℝ) < p).trans_le hkreal
    exact_mod_cast this
  refine ⟨k, hk, ?_, ?_⟩
  · have hceil : (k : ℝ) < p + 1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ p)
    change (k : ℝ) ≤ 2 * 10^9 * L^2 * Real.log M
    have hratio : 2 * 10^9 * L^2 * Real.log M = 2*p := by dsimp only [p]; ring
    rw [hratio]
    linarith
  intro t ht u v
  have ht' : p ≤ (t : ℝ) := hkreal.trans (by exact_mod_cast ht)
  by_cases hp' : ((C u).val + (C v).val + t) ≡ 0 [MOD 2]
  · have hratio : d v / d u ≤ 100 := (div_le_iff₀ (hd u)).2 (hreg v u)
    have he := (parity_walk_error G C hPos hh₀.le hh8 hcut t u v hp').trans (by
      simpa only [h, d, div_eq_mul_inv, mul_assoc] using
        sqrt_error_at_scale hL hM (div_nonneg (hd v).le (hd u).le) hratio ht')
    change |Erdos642RandomWalkKernel.walkWeight G t u v - 2*d v/D| ≤ 1/M^2 at he
    simpa only [if_pos hp'] using he
  · have hwrong : ((C u).val + (C v).val + t) ≡ 1 [MOD 2] := by
      change ((C u).val + (C v).val + t) % 2 ≠ 0 % 2 at hp'
      change ((C u).val + (C v).val + t) % 2 = 1 % 2
      omega
    rw [Erdos642RandomWalkKernel.walkWeight_zero_of_wrong_parity G C t u v hwrong, if_neg hp']
    simp only [sub_self, abs_zero]
    positivity
end Erdos642WalkMixing

namespace Erdos642MixingLeaf

open Finset SimpleGraph Filter
open scoped BigOperators

theorem color_parity (a b : Fin 2) (k : ℕ) :
    (decide (a.val = 0) = decide (b.val = 0) ↔ Even k) ↔
      a.val + b.val + k ≡ 0 [MOD 2] := by
  fin_cases a <;> fin_cases b <;>
    norm_num [Nat.even_iff, Nat.ModEq] <;>
    simpa only [Nat.add_comm] using (Nat.succ_mod_two_eq_zero_iff (m := k)).symm

theorem walkWeight_eq_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (Matrix.of (Erdos642RandomWalkKernel.step G))^k =
      Matrix.of (Erdos642RandomWalkKernel.walkWeight G k) := by
  induction k with
  | zero =>
    ext u v
    simp [Erdos642RandomWalkKernel.walkWeight, Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ', ih]
    ext u v
    simp only [Matrix.mul_apply, Matrix.of_apply,
      Erdos642RandomWalkKernel.walkWeight_succ]

theorem connected_of_uniform_walk_bounds {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Coloring (Fin 2)) (j : ℕ)
    (hMix : ∀ t : ℕ, j ≤ t → ∀ u v : V,
      Erdos642RandomWalkKernel.walkWeight G t u v ≤ 400 / (Fintype.card V : ℝ) ∧
      (((C u).val + (C v).val + t) ≡ 0 [MOD 2] →
        1 / (100 * (Fintype.card V : ℝ)) ≤ Erdos642RandomWalkKernel.walkWeight G t u v)) :
    G.Connected := by
  refine ⟨?_⟩
  intro u v
  have hpos : (0 : ℝ) < 1 / (100 * (Fintype.card V : ℝ)) := by positivity
  by_cases hp : ((C u).val + (C v).val + j) ≡ 0 [MOD 2]
  · obtain ⟨p, _⟩ := (Erdos642RandomWalkKernel.walkWeight_pos_iff_exists_walk G j u v).mp
      (hpos.trans_le ((hMix j le_rfl u v).2 hp))
    exact ⟨p⟩
  · have hp' : ((C u).val + (C v).val + (j + 1)) ≡ 0 [MOD 2] := by
      change ((C u).val + (C v).val + j) % 2 ≠ 0 % 2 at hp
      change ((C u).val + (C v).val + (j + 1)) % 2 = 0 % 2
      omega
    obtain ⟨p, _⟩ := (Erdos642RandomWalkKernel.walkWeight_pos_iff_exists_walk G (j+1) u v).mp
      (hpos.trans_le ((hMix (j+1) (by omega) u v).2 hp'))
    exact ⟨p⟩

theorem mixing_leaf :
    OMA.R_Erdos642_erdos_642_variants_upper_bound_n_log_pow_eight_R1_H2_R1.H1 := by
  classical
  have hlogTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlogTop.eventually_ge_atTop 10000000] with n hlog
  intro m hm hmn H hBip hReg hAvg hExp
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hnbr (v : Fin m) : (H.neighborSet v).ncard = H.degree v := by
    rw [Set.ncard_eq_toFinset_card']
    exact H.card_neighborFinset_eq_degree v
  have hlog1 : 1 ≤ Real.log (n : ℝ) := by linarith
  have hL7 : Real.log (n : ℝ) ≤ Real.log (n : ℝ)^7 :=
    le_self_pow₀ hlog1 (by norm_num)
  obtain ⟨hDeg, hSize⟩ :=
    OMA.R_Erdos642_erdos_642_variants_upper_bound_n_log_pow_eight_R1_H2_R1.minimum_degree_and_order
      H hm hReg hAvg
  have hm100 : 100 ≤ m := by
    exact_mod_cast (show (100 : ℝ) ≤ m by linarith)
  have hPos (v : Fin m) : 0 < H.degree v := by
    have hd := hDeg v
    rw [hnbr] at hd
    exact_mod_cast (show (0 : ℝ) < H.degree v by linarith)
  have hReg' (u v : Fin m) : (H.degree u : ℝ) ≤ 100 * (H.degree v : ℝ) := by
    exact_mod_cast (show H.degree u ≤ 100 * H.degree v by simpa only [hnbr] using hReg u v)
  obtain ⟨C⟩ := hBip
  have hMean : 2 * (H.edgeSet.ncard : ℝ) / m =
      (∑ v, (H.degree v : ℝ)) / (Fintype.card (Fin m) : ℝ) := by
    have hsum : (∑ v, (H.degree v : ℝ)) = 2 * (H.edgeFinset.card : ℝ) := by
      exact_mod_cast H.sum_degrees_eq_twice_card_edges
    rw [hsum, ← Set.ncard_coe_finset, H.coe_edgeFinset, Fintype.card_fin]
  have hSize' : 100 ≤ Fintype.card (Fin m) := by simpa using hm100
  have hExp' : ∀ S : Finset (Fin m), 2*S.card ≤ Fintype.card (Fin m) →
      (1/(10*Real.log n)) * (2*(H.edgeSet.ncard : ℝ)/m) * S.card ≤
        ({e ∈ H.edgeSet | ∃ u v : Fin m, u ∈ S ∧ v ∉ S ∧ e = s(u,v)}.ncard : ℝ) := by
    simpa only [Fintype.card_fin] using hExp
  obtain ⟨j, _, _, _, hMix⟩ :=
    Erdos642WalkMixing.uniform_walk_bounds_odd H C hPos hReg' hSize' hlog1 hMean hExp'
  have hConn := connected_of_uniform_walk_bounds H C j hMix
  obtain ⟨k, hk, hBound, hError⟩ :=
    Erdos642WalkMixing.uniform_walk_error H C hPos hReg' hSize' hlog1 hMean hExp'
  let b : Fin m → Bool := fun v => decide ((C v).val = 0)
  have hInject : Function.Injective (fun a : Fin 2 => decide (a.val = 0)) := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  have hColor (v u : Fin m) (ha : H.Adj v u) : b v ≠ b u := by
    have hcu := C.map_adj ha
    intro hEq
    exact hcu (hInject hEq)
  refine ⟨k, b, hConn, hk, ?_, hColor, ?_⟩
  · simp only [Fintype.card_fin] at hBound
    exact hBound.trans (by gcongr <;> norm_num)
  · intro P v u
    change |(P^k) v u - (if (b v = b u ↔ Even k) then
      ((H.neighborSet u).ncard : ℝ)/H.edgeSet.ncard else 0)| ≤ 1/(m:ℝ)^2
    have hP : P = Matrix.of (Erdos642RandomWalkKernel.step H) := by
      ext v u
      simp only [P, Matrix.of_apply, Erdos642RandomWalkKernel.step, hnbr]
    rw [hP, walkWeight_eq_pow]
    have hE := hError k le_rfl v u
    have hsum : (∑ x, (H.degree x : ℝ)) = 2*(H.edgeSet.ncard : ℝ) := by
      have hs : (∑ x, (H.degree x : ℝ)) = 2*(H.edgeFinset.card : ℝ) := by
        exact_mod_cast H.sum_degrees_eq_twice_card_edges
      rwa [← Set.ncard_coe_finset, H.coe_edgeFinset] at hs
    have hratio : 2*(H.degree u : ℝ)/(∑ x, (H.degree x : ℝ)) =
        ((H.neighborSet u).ncard : ℝ)/H.edgeSet.ncard := by
      rw [hsum, hnbr]
      ring
    simpa only [Fintype.card_fin, Matrix.of_apply, hratio, b, color_parity] using hE

end Erdos642MixingLeaf

theorem OMA.solution : OMA.R_Erdos642_erdos_642_variants_upper_bound_n_log_pow_eight_R1_H2_R1.H1 := Erdos642MixingLeaf.mixing_leaf
