import OMAStatements.S_mo_61907
import Mathlib

/-!
MathOverflow 61907: ninja segments exist.

The question asks for a homeomorphism `f` of a compact manifold `M` and a segment `C` in `M` such
that the images `f^n(C)`, `n ≥ 0`, come arbitrarily close in the Hausdorff distance to every
connected subset of `M`. The answer is yes; here `M` is the torus of dimension 5. The method is the
one of Anosov and Katok (closure of conjugates of rotations, Baire category); all conjugations are
explicit shears.

1. Notation. `T = ℝ/ℤ`, `M = T^5` with the coordinates `x_0, ..., x_4`, `R_t` is the translation
   of `x_0` by `t`, and `C` is the segment `c(s) = (0, s/2, 0, 0, s/2)`, `0 ≤ s ≤ 1`.

2. Shears. Let `S` be a set of coordinates, `q ≥ 1`, and let `Q(x)` be `x` with the coordinates in
   `S` replaced by 0 and `x_0` replaced by `q x_0`. For a continuous `W : M → ℝ^5` the map
   `x ↦ x + W(Q(x))_S` is a homeomorphism of `M` (the inverse is `x ↦ x - W(Q(x))_S`), and it
   commutes with `R_t` if `q t = 0` in `T`. Let `A, B : [0,1] → M` be paths such that `Q ∘ A` and
   `Q ∘ B` are injective and have disjoint images. By the theorem of Tietze there is such a shear
   which fixes all `A(s)` and which adds a prescribed path to the `S`-coordinates of `B(s)`
   (`shear_exists`).

3. Paths in the lattice (`path_exists`). Let `K` be a nonempty connected subset of `M` and `δ > 0`.
   For large `m` there is a path `γ` in `ℝ^5` such that at each time at most one coordinate is not
   in `(1/m)ℤ`, and such that the projection of `γ` to `M` is `δ`-close to `K`. Indeed lattice
   points near the same point of `K` (or near two close points of `K`) are joined by moves parallel
   to the axes that stay near `K`; since `K` is connected, all lattice points that are needed are
   joined in this way, and a path runs through finitely many of them.

4. Drift. Add `(1 + s)/(4m)` to the coordinates 1, 2, 3 of `γ(s)` and call the result `ξ(s)`. Two
   times `s, s'` have a common index among 1, 2, 3 at which both `γ(s)` and `γ(s')` are in
   `(1/m)ℤ`. Hence the coordinates 1, 2, 3 of `ξ` are injective modulo `ℤ^3` (`dr_inj`), and they
   are never equal to `(s'/2, 0, 0)` (`dr_disj`).

5. Key lemma (`key`). For `q ≥ 1`, `K` nonempty and connected and `δ > 0` there is a homeomorphism
   `ψ` of `M` which fixes every point of `C`, commutes with `R_t` whenever `q t = 0`, and is such
   that the path `ψ⁻¹ R_τ ψ(c(s))` with `τ = 1/(2q)` is `δ`-close to `K`. Let
   `p_0 = c = (0, x, y)` with `x = (s/2, 0, 0)`, `y = s/2`, `p_1 = R_τ c = (τ, x, y)`,
   `p_2 = (τ, ξ, y)`, `p_3 = (τ, ξ, γ_4)`, `p_4 = (γ_0, ξ, γ_4)`. By 2 and 4 there are shears: `χ`
   with `S = {0}`, which fixes `p_0` and maps `p_4` to `p_3`; `ψ_1` with `S = {4}`, which fixes
   `p_0` and maps `p_3` to `p_2`; `ψ_2` with `S = {1, 2, 3}`, which fixes `p_0` and maps `p_2` to
   `p_1` (here the images under `Q` are disjoint because `q τ = 1/2` is not 0). For
   `ψ = ψ_2 ψ_1 χ` we get `ψ(p_0) = p_0` and `ψ(p_4) = p_1 = R_τ ψ(p_0)`.

6. Baire category. Let `E` be the closure, in the complete metric space `C(M, M) × C(M, M)`, of the
   set of all pairs `(h R_t h⁻¹, h R_{-t} h⁻¹)`, where `t` is rational and `h` is a homeomorphism
   that fixes every point of `C`. For a connected compact set `K` and `ε > 0` the set of the pairs
   `(f, g)` in `E` such that `f^N(C)` is `ε`-close to `K` for some `N` is open (`isOpen_aux`) and
   dense (`dense_aux`): given `h` and `t` with denominator `q`, take `ψ` from 5 for `h⁻¹(K)` and put
   `h' = h ψ⁻¹`. Then `h' R_t h'⁻¹ = h R_t h⁻¹`. Let `t_n = t + 1/(2 q² (n+1))` and `N = (n+1) q`.
   The maps `h' R_{t_n} h'⁻¹` converge to `h R_t h⁻¹`, and the iterate with index `N` of such a map
   is `h' R_τ h'⁻¹`, because `N t_n` is equal to `τ = 1/(2q)` modulo 1. It maps `C` to
   `h ψ⁻¹ R_τ ψ(C)`, which is close to `K`.

7. The space of the nonempty connected compact sets with the Hausdorff distance is separable. By the
   theorem of Baire there is a pair `(f, g)` in `E` which is good for all members `K` of a dense
   sequence and for all `ε = 1/(k+1)`. Hence it is good for all connected sets `A` (replace `A` by
   its closure). In `E` we have `f g = g f = id`, so `f` is a homeomorphism.

References for the method: D. V. Anosov and A. B. Katok, New examples in smooth ergodic theory,
Trans. Moscow Math. Soc. 23 (1970); A. Fathi and M. R. Herman, Existence de difféomorphismes
minimaux, Astérisque 49 (1977).

Credit: the Lean proof is by yohann-bearzi (Claude Opus 5.5 in Claude Code).
-/

namespace M2.p61907

open Topology Set

abbrev T : Type := AddCircle (1 : ℝ)

abbrev M : Type := Fin 5 → T

abbrev V : Type := Fin 5 → ℝ

abbrev I : Type := unitInterval

/-- The projection of `ℝ⁵` onto the torus. -/
def pr (x : V) : M := fun j => ((x j : ℝ) : T)

lemma continuous_pr : Continuous pr :=
  continuous_pi fun j => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply j)

lemma dist_coe (x y : ℝ) : dist (x : T) (y : T) = |x - y - round (x - y)| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact UnitAddCircle.norm_eq

lemma dist_coe_le (x y : ℝ) : dist (x : T) (y : T) ≤ |x - y| := by
  rw [dist_coe]
  simpa using round_le (x - y) 0

lemma coe_int (k : ℤ) : ((k : ℝ) : T) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨k, by simp⟩

lemma exists_lift (a : T) (x : ℝ) : ∃ b : ℝ, (b : T) = a ∧ |x - b| = dist (x : T) a := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective a
  refine ⟨c + (round (x - c) : ℤ), ?_, ?_⟩
  · rw [AddCircle.coe_add, coe_int, add_zero]
  · have := dist_coe x c
    rw [sub_add_eq_sub_sub]
    exact this.symm

lemma exists_lift' (a : M) (x : V) : ∃ b : V, pr b = a ∧ ∀ j, |x j - b j| ≤ dist (pr x) a := by
  choose b hb hb' using fun j => exists_lift (a j) (x j)
  refine ⟨b, funext hb, fun j => ?_⟩
  rw [hb' j]
  exact dist_le_pi_dist (pr x) a j

lemma dist_pr_lt {x b : V} {r : ℝ} (h : ∀ j, |x j - b j| < r) : dist (pr x) (pr b) < r := by
  have hr : 0 < r := lt_of_le_of_lt (abs_nonneg _) (h 0)
  rw [dist_pi_lt_iff hr]
  intro j
  exact lt_of_le_of_lt (dist_coe_le _ _) (h j)

/-- The points with at most one coordinate outside of the lattice `(1/m)ℤ`. -/
def grid (m : ℕ) : Set V := {x | ∃ j, ∀ i, i ≠ j → ∃ k : ℤ, x i = k / m}

/-- The points with all coordinates in the lattice `(1/m)ℤ`. -/
def vert (m : ℕ) : Set V := {x | ∀ i, ∃ k : ℤ, x i = k / m}

lemma abs_comb {x y b r τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hx : |x - b| < r) (hy : |y - b| < r) :
    |(1 - τ) * x + τ * y - b| < r := by
  rw [abs_lt] at hx hy ⊢
  rcases eq_or_lt_of_le h0 with rfl | h0
  · constructor <;> linarith [hx.1, hx.2]
  · constructor
    · nlinarith [hx.1, hx.2, hy.1, hy.2]
    · nlinarith [hx.1, hx.2, hy.1, hy.2]

lemma joined_vert (m : ℕ) (Y : Set V) (b : V) (r : ℝ)
    (hY : ∀ x ∈ grid m, (∀ j, |x j - b j| < r) → x ∈ Y)
    {z z' : V} (hz : z ∈ vert m) (hz' : z' ∈ vert m) (hb : ∀ j, |z j - b j| < r)
    (hb' : ∀ j, |z' j - b j| < r) : JoinedIn Y z z' := by
  classical
  have key : ∀ S : Finset (Fin 5), JoinedIn Y z (S.piecewise z' z) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.piecewise_empty]
      exact JoinedIn.refl (hY z ⟨0, fun i _ => hz i⟩ hb)
    | insert j S hj ih =>
      refine ih.trans ?_
      have h1 : (insert j S).piecewise z' z = Function.update (S.piecewise z' z) j (z' j) :=
        Finset.piecewise_insert S z' z j
      rw [h1]
      refine JoinedIn.ofLine
        (f := fun τ : ℝ => Function.update (S.piecewise z' z) j ((1 - τ) * z j + τ * z' j))
        ?_ ?_ ?_ ?_
      · exact Continuous.continuousOn (continuous_const.update j (by fun_prop))
      · have : (1 - (0 : ℝ)) * z j + 0 * z' j = S.piecewise z' z j := by
          rw [Finset.piecewise_eq_of_notMem _ _ _ hj]
          ring
        change Function.update (S.piecewise z' z) j ((1 - (0 : ℝ)) * z j + 0 * z' j) = _
        rw [this, Function.update_eq_self]
      · change Function.update (S.piecewise z' z) j ((1 - (1 : ℝ)) * z j + 1 * z' j) = _
        congr 1
        ring
      · rintro _ ⟨τ, hτ, rfl⟩
        have hp : ∀ i, (∃ k : ℤ, S.piecewise z' z i = k / m) ∧ |S.piecewise z' z i - b i| < r := by
          intro i
          by_cases hi : i ∈ S
          · rw [Finset.piecewise_eq_of_mem _ _ _ hi]
            exact ⟨hz' i, hb' i⟩
          · rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
            exact ⟨hz i, hb i⟩
        apply hY
        · refine ⟨j, fun i hi => ?_⟩
          change ∃ k : ℤ, Function.update (S.piecewise z' z) j _ i = k / m
          rw [Function.update_of_ne hi]
          exact (hp i).1
        · intro i
          change |Function.update (S.piecewise z' z) j _ i - b i| < r
          by_cases hi : i = j
          · subst hi
            rw [Function.update_self]
            exact abs_comb hτ.1 hτ.2 (hb i) (hb' i)
          · rw [Function.update_of_ne hi]
            exact (hp i).2
  have := key Finset.univ
  rwa [Finset.piecewise_univ] at this

lemma exists_vert {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 1 / (m : ℝ) < r) (b : V) :
    ∃ z ∈ vert m, ∀ j, |z j - b j| < r := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun j => (round ((m : ℝ) * b j) : ℤ) / m, fun j => ⟨_, rfl⟩, fun j => ?_⟩
  have h1 : |(m : ℝ) * b j - round ((m : ℝ) * b j)| ≤ 1 / 2 := abs_sub_round _
  have h2 : ((round ((m : ℝ) * b j) : ℤ) : ℝ) / m - b j
      = -(((m : ℝ) * b j - round ((m : ℝ) * b j)) / m) := by
    field_simp
    ring
  rw [h2, abs_neg, abs_div, abs_of_pos hm']
  refine lt_of_le_of_lt ?_ hr
  rw [div_le_div_iff_of_pos_right hm']
  linarith

lemma path_exists (K : Set M) (hK : IsConnected K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ m : ℕ, 0 < m ∧ 1 / (m : ℝ) < δ ∧ ∃ γ : C(I, V), (∀ s, γ s ∈ grid m) ∧
      (∀ s, ∃ a ∈ K, dist (pr (γ s)) a < δ) ∧ (∀ a ∈ K, ∃ s, dist (pr (γ s)) a < δ) := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ / 4 by linarith)
  set m : ℕ := n + 1 with hmdef
  have hm : 0 < m := Nat.succ_pos n
  have hmr : 1 / (m : ℝ) < δ / 4 := by
    have : ((m : ℕ) : ℝ) = (n : ℝ) + 1 := by rw [hmdef]; push_cast; ring
    rw [this]
    exact hn
  refine ⟨m, hm, by linarith, ?_⟩
  set r : ℝ := δ / 2 with hr
  have hr0 : 0 < r := by positivity
  let Y : Set V := grid m ∩ {x | ∃ a ∈ K, dist (pr x) a < r}
  have hYmem : ∀ b : V, pr b ∈ K → ∀ x ∈ grid m, (∀ j, |x j - b j| < r) → x ∈ Y :=
    fun b hb x hx hxb => ⟨hx, pr b, hb, dist_pr_lt hxb⟩
  let P : M → M → Prop := fun a a' => ∀ z ∈ vert m, dist (pr z) a < r →
    ∃ z' ∈ vert m, dist (pr z') a' < r ∧ JoinedIn Y z z'
  have hloc : ∀ a ∈ K, ∀ a', dist a a' < r / 2 → P a a' := by
    intro a ha a' haa z hz hza
    obtain ⟨b, hb, hzb⟩ := exists_lift' a z
    obtain ⟨z', hz', hz'b⟩ := exists_vert hm (show 1 / (m : ℝ) < r / 2 by rw [hr]; linarith) b
    refine ⟨z', hz', ?_, ?_⟩
    · calc dist (pr z') a' ≤ dist (pr z') a + dist a a' := dist_triangle _ _ _
        _ < r / 2 + r / 2 := by
          refine add_lt_add ?_ haa
          rw [← hb]
          exact dist_pr_lt hz'b
        _ = r := by ring
    · refine joined_vert m Y b r (hYmem b (hb ▸ ha)) hz hz' (fun j => lt_of_le_of_lt (hzb j) hza) ?_
      intro j
      exact lt_trans (hz'b j) (by linarith)
  have hall : ∀ a ∈ K, ∀ a' ∈ K, P a a' := by
    intro a ha a' ha'
    refine hK.isPreconnected.induction₂' P ?_ ?_ ha ha'
    · intro x hx
      have h1 : ∀ᶠ y in 𝓝[K] x, dist x y < r / 2 := by
        have : Metric.ball x (r / 2) ∈ 𝓝[K] x :=
          mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (by linarith))
        filter_upwards [this] with y hy
        rw [dist_comm]
        exact hy
      filter_upwards [h1, self_mem_nhdsWithin] with y hy hyK
      exact ⟨hloc x hx y hy, hloc y hyK x (by rw [dist_comm]; exact hy)⟩
    · intro x y z _ _ _ hxy hyz v hv hvx
      obtain ⟨v', hv', hv'y, hj⟩ := hxy v hv hvx
      obtain ⟨v'', hv'', hv''z, hj'⟩ := hyz v' hv' hv'y
      exact ⟨v'', hv'', hv''z, hj.trans hj'⟩
  obtain ⟨a₀, ha₀⟩ := hK.nonempty
  obtain ⟨b₀, hb₀, -⟩ := exists_lift' a₀ 0
  obtain ⟨z₀, hz₀, hz₀b⟩ := exists_vert hm (show 1 / (m : ℝ) < r by rw [hr]; linarith) b₀
  have hz₀a : dist (pr z₀) a₀ < r := by
    rw [← hb₀]
    exact dist_pr_lt hz₀b
  have hz₀Y : z₀ ∈ Y := ⟨⟨0, fun i _ => hz₀ i⟩, a₀, ha₀, hz₀a⟩
  have htb : TotallyBounded K := TotallyBounded.subset (subset_univ K) isCompact_univ.totallyBounded
  obtain ⟨t, htK, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded htb r hr0
  obtain ⟨N, f, -, hf⟩ := htf.fin_param
  have hfK : ∀ i, f i ∈ K := fun i => htK (hf ▸ mem_range_self i)
  choose w hw hwa hwj using fun i => hall a₀ ha₀ (f i) (hfK i) z₀ hz₀ hz₀a
  let p : Fin (N + 1) → V := Fin.cons z₀ w
  have hp : ∀ i, p i ∈ pathComponentIn Y z₀ := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact mem_pathComponentIn_self hz₀Y
    · exact hwj i
  obtain ⟨γ, hγ, hγp⟩ := (isPathConnected_pathComponentIn hz₀Y).exists_path_through_family p hp
  have hγY : ∀ s, γ s ∈ Y := fun s => pathComponentIn_subset (hγ (mem_range_self s))
  refine ⟨γ.toContinuousMap, fun s => (hγY s).1, fun s => ?_, fun a ha => ?_⟩
  · obtain ⟨a, ha, hd⟩ := (hγY s).2
    exact ⟨a, ha, lt_trans hd (by linarith)⟩
  · have := hcov ha
    rw [mem_iUnion₂] at this
    obtain ⟨y, hy, hay⟩ := this
    rw [← hf] at hy
    obtain ⟨i, rfl⟩ := hy
    obtain ⟨s, hs⟩ := hγp i.succ
    refine ⟨s, ?_⟩
    have hs' : γ s = w i := hs
    change dist (pr (γ s)) a < δ
    rw [hs']
    calc dist (pr (w i)) a ≤ dist (pr (w i)) (f i) + dist (f i) a := dist_triangle _ _ _
      _ < r + r := by
        refine add_lt_add (hwa i) ?_
        rw [dist_comm]
        exact hay
      _ = δ := by rw [hr]; ring

/-- Forget the coordinates in `S` and multiply the coordinate with index 0 by `q`. -/
def Q (q : ℕ) (S : Finset (Fin 5)) (x : M) : M :=
  fun j => if j ∈ S then 0 else if j = 0 then q • x j else x j

lemma continuous_Q (q : ℕ) (S : Finset (Fin 5)) : Continuous (Q q S) := by
  refine continuous_pi fun j => ?_
  unfold Q
  split_ifs
  · exact continuous_const
  · exact (continuous_apply j).nsmul q
  · exact continuous_apply j

/-- The element of the torus with the coordinates of `v` in `S`, and 0 elsewhere. -/
def inS (S : Finset (Fin 5)) (v : V) : M := fun j => if j ∈ S then ((v j : ℝ) : T) else 0

lemma continuous_inS (S : Finset (Fin 5)) : Continuous (inS S) := by
  refine continuous_pi fun j => ?_
  unfold inS
  split_ifs
  · exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply j)
  · exact continuous_const

lemma Q_add (q : ℕ) (S : Finset (Fin 5)) (x : M) (v : V) : Q q S (x + inS S v) = Q q S x := by
  funext j
  simp only [Q, inS, Pi.add_apply]
  split_ifs <;> simp

lemma Q_sub (q : ℕ) (S : Finset (Fin 5)) (x : M) (v : V) : Q q S (x - inS S v) = Q q S x := by
  funext j
  simp only [Q, inS, Pi.sub_apply]
  split_ifs <;> simp

/-- Translation vectors in the direction of the coordinate with index 0. -/
def e0 (τ : T) : M := Pi.single 0 τ

lemma Q_e0 (q : ℕ) (S : Finset (Fin 5)) (x : M) (τ : T) (hτ : q • τ = 0) :
    Q q S (x + e0 τ) = Q q S x := by
  funext j
  simp only [Q, e0, Pi.add_apply]
  by_cases hS : j ∈ S
  · simp [hS]
  · by_cases hj : j = 0
    · subst hj
      simp only [hS, if_false, if_true, Pi.single_eq_same, smul_add, hτ, add_zero]
    · simp only [hS, hj, if_false, Pi.single_eq_of_ne hj, add_zero]

/-- The shear with the function `W`. -/
def shear (q : ℕ) (S : Finset (Fin 5)) (W : C(M, V)) : M ≃ₜ M where
  toFun x := x + inS S (W (Q q S x))
  invFun x := x - inS S (W (Q q S x))
  left_inv x := by
    change x + inS S (W (Q q S x)) - inS S (W (Q q S (x + inS S (W (Q q S x))))) = x
    rw [Q_add, add_sub_cancel_right]
  right_inv x := by
    change x - inS S (W (Q q S x)) + inS S (W (Q q S (x - inS S (W (Q q S x))))) = x
    rw [Q_sub, sub_add_cancel]
  continuous_toFun :=
    continuous_id.add ((continuous_inS S).comp (W.continuous.comp (continuous_Q q S)))
  continuous_invFun :=
    continuous_id.sub ((continuous_inS S).comp (W.continuous.comp (continuous_Q q S)))

lemma shear_apply (q : ℕ) (S : Finset (Fin 5)) (W : C(M, V)) (x : M) :
    shear q S W x = x + inS S (W (Q q S x)) := rfl

lemma shear_exists (q : ℕ) (S : Finset (Fin 5)) (A B B' : C(I, V))
    (hB : ∀ s, ∀ j, j ∉ S → B' s j = B s j)
    (hA1 : Function.Injective fun s => Q q S (pr (A s)))
    (hB1 : Function.Injective fun s => Q q S (pr (B s)))
    (hAB : ∀ s s', Q q S (pr (A s)) ≠ Q q S (pr (B s'))) :
    ∃ ψ : M ≃ₜ M, (∀ s, ψ (pr (A s)) = pr (A s)) ∧ (∀ s, ψ (pr (B s)) = pr (B' s)) ∧
      ∀ x τ, q • τ = 0 → ψ (x + e0 τ) = ψ x + e0 τ := by
  let e : I ⊕ I → M := Sum.elim (fun s => Q q S (pr (A s))) (fun s => Q q S (pr (B s)))
  have hec : Continuous e :=
    Continuous.sumElim ((continuous_Q q S).comp (continuous_pr.comp A.continuous))
      ((continuous_Q q S).comp (continuous_pr.comp B.continuous))
  have hei : Function.Injective e := by
    rintro (s | s) (s' | s') h
    · exact congrArg Sum.inl (hA1 h)
    · exact absurd h (hAB s s')
    · exact absurd h.symm (hAB s' s)
    · exact congrArg Sum.inr (hB1 h)
  let f : C(I ⊕ I, V) := ⟨Sum.elim (fun _ => 0) (fun s => B' s - B s),
    Continuous.sumElim continuous_const (B'.continuous.sub B.continuous)⟩
  obtain ⟨W, hW⟩ := ContinuousMap.exists_extension' (hec.isClosedEmbedding hei) f
  have hWA : ∀ s, W (Q q S (pr (A s))) = 0 := fun s => congrFun hW (Sum.inl s)
  have hWB : ∀ s, W (Q q S (pr (B s))) = B' s - B s := fun s => congrFun hW (Sum.inr s)
  refine ⟨shear q S W, fun s => ?_, fun s => ?_, fun x τ hτ => ?_⟩
  · rw [shear_apply, hWA]
    funext j
    simp [inS]
  · rw [shear_apply, hWB]
    funext j
    by_cases hj : j ∈ S
    · simp only [Pi.add_apply, inS, hj, if_true, pr, Pi.sub_apply]
      rw [← AddCircle.coe_add]
      congr 1
      ring
    · simp only [Pi.add_apply, inS, hj, if_false, pr, add_zero]
      rw [hB s j hj]
  · rw [shear_apply, shear_apply, Q_e0 q S x τ hτ]
    abel

lemma coe_eq (x y : ℝ) : (x : T) = (y : T) ↔ ∃ k : ℤ, x - y = k := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← hk]; simp⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk]; simp⟩

lemma continuous_vec {f0 f1 f2 f3 f4 : I → ℝ} (h0 : Continuous f0) (h1 : Continuous f1)
    (h2 : Continuous f2) (h3 : Continuous f3) (h4 : Continuous f4) :
    Continuous fun s => (![f0 s, f1 s, f2 s, f3 s, f4 s] : V) := by
  refine continuous_pi fun j => ?_
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

lemma continuous_half : Continuous fun s : I => (s : ℝ) / 2 :=
  continuous_subtype_val.div_const 2

/-- A lift of the standard segment. -/
noncomputable def P0 : C(I, V) :=
  ⟨fun s => ![0, (s : ℝ) / 2, 0, 0, (s : ℝ) / 2],
    continuous_vec continuous_const continuous_half continuous_const continuous_const
      continuous_half⟩

/-- The standard segment. -/
noncomputable def c0 (s : I) : M := pr (P0 s)

lemma continuous_c0 : Continuous c0 := continuous_pr.comp P0.continuous

lemma half_inj {s s' : I} (h : (((s : ℝ) / 2 : ℝ) : T) = (((s' : ℝ) / 2 : ℝ) : T)) : s = s' := by
  rw [coe_eq] at h
  obtain ⟨k, hk⟩ := h
  have h1 := s.2.1
  have h2 := s.2.2
  have h3 := s'.2.1
  have h4 := s'.2.2
  have hk1 : (k : ℝ) < 1 := by rw [← hk]; linarith
  have hk2 : (-1 : ℝ) < (k : ℝ) := by rw [← hk]; linarith
  have hk1' : k < 1 := by exact_mod_cast hk1
  have hk2' : -1 < k := by exact_mod_cast hk2
  have hk0 : k = 0 := by omega
  rw [hk0] at hk
  apply Subtype.ext
  push_cast at hk
  linarith

lemma c0_injective : Function.Injective c0 := fun _ _ h => half_inj (congrFun h 1)

/-- The drifted path. -/
noncomputable def dr (m : ℕ) (γ : C(I, V)) (s : I) (j : Fin 5) : ℝ :=
  γ s j + (1 + (s : ℝ)) / (4 * m)

lemma continuous_dr (m : ℕ) (γ : C(I, V)) (j : Fin 5) : Continuous fun s => dr m γ s j := by
  unfold dr
  exact ((continuous_apply j).comp γ.continuous).add
    ((continuous_const.add continuous_subtype_val).div_const _)

lemma exists_index (j j' : Fin 5) : ∃ i : Fin 5, (i = 1 ∨ i = 2 ∨ i = 3) ∧ i ≠ j ∧ i ≠ j' := by
  revert j j'
  decide

lemma exists_index' (j : Fin 5) : ∃ i : Fin 5, (i = 2 ∨ i = 3) ∧ i ≠ j := by
  revert j
  decide

lemma dr_inj {m : ℕ} (hm : 0 < m) {γ : C(I, V)} (hγ : ∀ s, γ s ∈ grid m) {s s' : I}
    (h : ∀ i : Fin 5, (i = 1 ∨ i = 2 ∨ i = 3) → ((dr m γ s i : ℝ) : T) = ((dr m γ s' i : ℝ) : T)) :
    s = s' := by
  obtain ⟨j, hj⟩ := hγ s
  obtain ⟨j', hj'⟩ := hγ s'
  obtain ⟨i, hi, hij, hij'⟩ := exists_index j j'
  obtain ⟨k, hk⟩ := hj i hij
  obtain ⟨k', hk'⟩ := hj' i hij'
  have h1 := h i hi
  rw [coe_eq] at h1
  obtain ⟨n, hn⟩ := h1
  unfold dr at hn
  rw [hk, hk'] at hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (s : ℝ) - s' = ((4 * (m * n - k + k') : ℤ) : ℝ) := by
    field_simp at hn
    push_cast
    linarith
  have a1 := s.2.1
  have a2 := s.2.2
  have a3 := s'.2.1
  have a4 := s'.2.2
  have h3 : ((4 * (m * n - k + k') : ℤ) : ℝ) < 4 := by rw [← h2]; linarith
  have h4 : (-4 : ℝ) < ((4 * (m * n - k + k') : ℤ) : ℝ) := by rw [← h2]; linarith
  have h3' : 4 * (m * n - k + k') < 4 := by exact_mod_cast h3
  have h4' : -4 < 4 * (m * n - k + k') := by exact_mod_cast h4
  have h5 : (4 * (m * n - k + k') : ℤ) = 0 := by omega
  rw [h5] at h2
  apply Subtype.ext
  push_cast at h2
  linarith

lemma dr_disj {m : ℕ} (hm : 0 < m) {γ : C(I, V)} (hγ : ∀ s, γ s ∈ grid m) (s' : I)
    (h : ∀ i : Fin 5, (i = 2 ∨ i = 3) → ((dr m γ s' i : ℝ) : T) = 0) : False := by
  obtain ⟨j', hj'⟩ := hγ s'
  obtain ⟨i, hi, hij'⟩ := exists_index' j'
  obtain ⟨k', hk'⟩ := hj' i hij'
  have h1 := h i hi
  have h1' : ((dr m γ s' i : ℝ) : T) = ((0 : ℝ) : T) := by rw [h1]; rfl
  rw [coe_eq] at h1'
  obtain ⟨n, hn⟩ := h1'
  unfold dr at hn
  rw [hk'] at hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : 1 + (s' : ℝ) = ((4 * (m * n - k') : ℤ) : ℝ) := by
    field_simp at hn
    push_cast
    linarith
  have a3 := s'.2.1
  have a4 := s'.2.2
  have h3 : ((4 * (m * n - k') : ℤ) : ℝ) < 4 := by rw [← h2]; linarith
  have h4 : (0 : ℝ) < ((4 * (m * n - k') : ℤ) : ℝ) := by rw [← h2]; linarith
  have h3' : 4 * (m * n - k') < 4 := by exact_mod_cast h3
  have h4' : 0 < 4 * (m * n - k') := by exact_mod_cast h4
  omega

lemma Q_apply_one {q : ℕ} {S : Finset (Fin 5)} {x : M} {j : Fin 5} (hS : j ∉ S) (hj : j ≠ 0) :
    Q q S x j = x j := by
  simp only [Q, hS, hj, if_false]

lemma Q_apply_zero {q : ℕ} {S : Finset (Fin 5)} {x : M} (hS : (0 : Fin 5) ∉ S) :
    Q q S x 0 = q • x 0 := by
  simp only [Q, hS, if_false, if_true]

lemma key (q : ℕ) (hq : 0 < q) (K : Set M) (hK : IsConnected K) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ψ : M ≃ₜ M, (∀ s, ψ (c0 s) = c0 s) ∧ (∀ x τ, q • τ = 0 → ψ (x + e0 τ) = ψ x + e0 τ) ∧
      (∀ s, ∃ a ∈ K, dist (ψ.symm (c0 s + e0 ((1 / (2 * (q : ℝ)) : ℝ) : T))) a < δ) ∧
      (∀ a ∈ K, ∃ s, dist (ψ.symm (c0 s + e0 ((1 / (2 * (q : ℝ)) : ℝ) : T))) a < δ) := by
  obtain ⟨m, hm, hmδ, γ, hγ, hγK, hKγ⟩ := path_exists K hK (δ / 2) (by linarith)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set t0 : ℝ := 1 / (2 * (q : ℝ)) with ht0
  let P1 : C(I, V) := ⟨fun s => ![t0, (s : ℝ) / 2, 0, 0, (s : ℝ) / 2],
    continuous_vec continuous_const continuous_half continuous_const continuous_const
      continuous_half⟩
  let P2 : C(I, V) := ⟨fun s => ![t0, dr m γ s 1, dr m γ s 2, dr m γ s 3, (s : ℝ) / 2],
    continuous_vec continuous_const (continuous_dr m γ 1) (continuous_dr m γ 2)
      (continuous_dr m γ 3) continuous_half⟩
  let P3 : C(I, V) := ⟨fun s => ![t0, dr m γ s 1, dr m γ s 2, dr m γ s 3, γ s 4],
    continuous_vec continuous_const (continuous_dr m γ 1) (continuous_dr m γ 2)
      (continuous_dr m γ 3) ((continuous_apply 4).comp γ.continuous)⟩
  let P4 : C(I, V) := ⟨fun s => ![γ s 0, dr m γ s 1, dr m γ s 2, dr m γ s 3, γ s 4],
    continuous_vec ((continuous_apply 0).comp γ.continuous) (continuous_dr m γ 1)
      (continuous_dr m γ 2) (continuous_dr m γ 3) ((continuous_apply 4).comp γ.continuous)⟩
  -- the three shears
  obtain ⟨χ, hχ0, hχ1, hχ2⟩ := shear_exists q {0} P0 P4 P3
    (by
      intro s j hj
      fin_cases j
      · exact absurd (Finset.mem_singleton_self _) hj
      all_goals rfl)
    (by
      intro s s' h
      have h1 := congrFun h 1
      simp only [Q_apply_one (show (1 : Fin 5) ∉ ({0} : Finset (Fin 5)) by decide)
        (show (1 : Fin 5) ≠ 0 by decide)] at h1
      exact half_inj h1)
    (by
      intro s s' h
      refine dr_inj hm hγ (fun i hi => ?_)
      have h1 := congrFun h i
      rcases hi with rfl | rfl | rfl
      all_goals
        simp only [Q, Finset.mem_singleton] at h1
        exact h1)
    (by
      intro s s' h
      refine dr_disj hm hγ s' (fun i hi => ?_)
      have h1 := congrFun h i
      rcases hi with rfl | rfl
      all_goals
        simp only [Q, Finset.mem_singleton] at h1
        exact h1.symm)
  obtain ⟨ψ1, hψ0, hψ1, hψ2⟩ := shear_exists q {4} P0 P3 P2
    (by
      intro s j hj
      fin_cases j
      · rfl
      · rfl
      · rfl
      · rfl
      · exact absurd (Finset.mem_singleton_self _) hj)
    (by
      intro s s' h
      have h1 := congrFun h 1
      simp only [Q_apply_one (show (1 : Fin 5) ∉ ({4} : Finset (Fin 5)) by decide)
        (show (1 : Fin 5) ≠ 0 by decide)] at h1
      exact half_inj h1)
    (by
      intro s s' h
      refine dr_inj hm hγ (fun i hi => ?_)
      have h1 := congrFun h i
      rcases hi with rfl | rfl | rfl
      all_goals
        simp only [Q, Finset.mem_singleton] at h1
        exact h1)
    (by
      intro s s' h
      refine dr_disj hm hγ s' (fun i hi => ?_)
      have h1 := congrFun h i
      rcases hi with rfl | rfl
      all_goals
        simp only [Q, Finset.mem_singleton] at h1
        exact h1.symm)
  obtain ⟨ψ2, hφ0, hφ1, hφ2⟩ := shear_exists q {1, 2, 3} P0 P2 P1
    (by
      intro s j hj
      fin_cases j
      · rfl
      · exact absurd (by decide) hj
      · exact absurd (by decide) hj
      · exact absurd (by decide) hj
      · rfl)
    (by
      intro s s' h
      have h1 := congrFun h 4
      simp only [Q_apply_one (show (4 : Fin 5) ∉ ({1, 2, 3} : Finset (Fin 5)) by decide)
        (show (4 : Fin 5) ≠ 0 by decide)] at h1
      exact half_inj h1)
    (by
      intro s s' h
      have h1 := congrFun h 4
      simp only [Q_apply_one (show (4 : Fin 5) ∉ ({1, 2, 3} : Finset (Fin 5)) by decide)
        (show (4 : Fin 5) ≠ 0 by decide)] at h1
      exact half_inj h1)
    (by
      intro s s' h
      have h1 := congrFun h 0
      rw [Q_apply_zero (by decide), Q_apply_zero (by decide)] at h1
      have h2 : q • ((0 : ℝ) : T) = q • ((t0 : ℝ) : T) := h1
      rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, coe_eq] at h2
      obtain ⟨k, hk⟩ := h2
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      have h3 : (-1 : ℝ) = 2 * k := by
        rw [← hk, ht0, nsmul_eq_mul, nsmul_eq_mul]
        field_simp
        ring
      have h4 : (-1 : ℤ) = 2 * k := by exact_mod_cast h3
      omega)
  let ψ : M ≃ₜ M := χ.trans (ψ1.trans ψ2)
  have hψ : ∀ x, ψ x = ψ2 (ψ1 (χ x)) := fun x => rfl
  have hfix : ∀ s, ψ (c0 s) = c0 s := by
    intro s
    rw [hψ]
    change ψ2 (ψ1 (χ (pr (P0 s)))) = pr (P0 s)
    rw [hχ0, hψ0, hφ0]
  have hP4 : ∀ s, ψ.symm (c0 s + e0 ((t0 : ℝ) : T)) = pr (P4 s) := by
    intro s
    rw [Homeomorph.symm_apply_eq, hψ, hχ1, hψ1, hφ1]
    funext j
    fin_cases j
    · change ((0 : ℝ) : T) + (e0 ((t0 : ℝ) : T)) 0 = ((t0 : ℝ) : T)
      rw [e0, Pi.single_eq_same, AddCircle.coe_zero, zero_add]
    · change (((s : ℝ) / 2 : ℝ) : T) + (e0 ((t0 : ℝ) : T)) 1 = (((s : ℝ) / 2 : ℝ) : T)
      rw [e0, Pi.single_eq_of_ne (by decide), add_zero]
    · change ((0 : ℝ) : T) + (e0 ((t0 : ℝ) : T)) 2 = ((0 : ℝ) : T)
      rw [e0, Pi.single_eq_of_ne (by decide), add_zero]
    · change ((0 : ℝ) : T) + (e0 ((t0 : ℝ) : T)) 3 = ((0 : ℝ) : T)
      rw [e0, Pi.single_eq_of_ne (by decide), add_zero]
    · change (((s : ℝ) / 2 : ℝ) : T) + (e0 ((t0 : ℝ) : T)) 4 = (((s : ℝ) / 2 : ℝ) : T)
      rw [e0, Pi.single_eq_of_ne (by decide), add_zero]
  have hdr : ∀ s j, |dr m γ s j - γ s j| < δ / 2 := by
    intro s j
    unfold dr
    have h1 := s.2.1
    have h2 := s.2.2
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
    refine lt_of_le_of_lt ?_ hmδ
    rw [div_le_div_iff₀ (by positivity) hm']
    nlinarith
  have hdist : ∀ s, dist (pr (P4 s)) (pr (γ s)) < δ / 2 := by
    intro s
    refine dist_pr_lt fun j => ?_
    have h0 : |γ s 0 - γ s 0| < δ / 2 := by
      rw [sub_self, abs_zero]
      linarith
    have h4 : |γ s 4 - γ s 4| < δ / 2 := by
      rw [sub_self, abs_zero]
      linarith
    fin_cases j
    · exact h0
    · exact hdr s 1
    · exact hdr s 2
    · exact hdr s 3
    · exact h4
  refine ⟨ψ, hfix, ?_, fun s => ?_, fun a ha => ?_⟩
  · intro x τ hτ
    rw [hψ, hψ, hχ2 x τ hτ, hψ2 _ τ hτ, hφ2 _ τ hτ]
  · obtain ⟨a, ha, hd⟩ := hγK s
    refine ⟨a, ha, ?_⟩
    rw [hP4]
    calc dist (pr (P4 s)) a ≤ dist (pr (P4 s)) (pr (γ s)) + dist (pr (γ s)) a := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (hdist s) hd
      _ = δ := by ring
  · obtain ⟨s, hd⟩ := hKγ a ha
    refine ⟨s, ?_⟩
    rw [hP4]
    calc dist (pr (P4 s)) a ≤ dist (pr (P4 s)) (pr (γ s)) + dist (pr (γ s)) a := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (hdist s) hd
      _ = δ := by ring

lemma continuous_e0 : Continuous e0 := by
  refine continuous_pi fun j => ?_
  by_cases hj : j = 0
  · subst hj
    simp only [e0, Pi.single_eq_same]
    exact continuous_id
  · simp only [e0, Pi.single_eq_of_ne hj]
    exact continuous_const

lemma e0_add (τ σ : T) : e0 (τ + σ) = e0 τ + e0 σ := by
  unfold e0
  rw [Pi.single_add]

lemma e0_zero : e0 0 = 0 := by
  unfold e0
  rw [Pi.single_zero]

/-- The conjugate by `h` of the rotation by `τ`. -/
def conj (h : M ≃ₜ M) (τ : T) : C(M, M) :=
  ⟨fun x => h (h.symm x + e0 τ),
    h.continuous.comp (h.symm.continuous.add continuous_const)⟩

lemma conj_apply (h : M ≃ₜ M) (τ : T) (x : M) : conj h τ x = h (h.symm x + e0 τ) := rfl

lemma conj_comp (h : M ≃ₜ M) (τ σ : T) : (conj h τ).comp (conj h σ) = conj h (σ + τ) := by
  ext1 x
  change h (h.symm (h (h.symm x + e0 σ)) + e0 τ) = h (h.symm x + e0 (σ + τ))
  rw [h.symm_apply_apply, e0_add, add_assoc]

lemma conj_zero (h : M ≃ₜ M) : conj h 0 = ContinuousMap.id M := by
  ext1 x
  change h (h.symm x + e0 0) = x
  rw [e0_zero, add_zero, h.apply_symm_apply]

lemma continuous_conj (h : M ≃ₜ M) : Continuous (conj h) := by
  let F : C(T × M, M) := ⟨fun p => h (h.symm p.2 + e0 p.1),
    h.continuous.comp ((h.symm.continuous.comp continuous_snd).add
      (continuous_e0.comp continuous_fst))⟩
  have : conj h = F.curry := by
    funext τ
    ext1 x
    rfl
  rw [this]
  exact F.curry.continuous

/-- The iterates of a continuous map. -/
def iter (f : C(M, M)) : ℕ → C(M, M)
  | 0 => ContinuousMap.id M
  | n + 1 => f.comp (iter f n)

lemma iter_apply (f : C(M, M)) (n : ℕ) (x : M) : iter f n x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

lemma continuous_iter (n : ℕ) : Continuous fun f : C(M, M) => iter f n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact continuous_id.compCM ih

lemma iter_conj (h : M ≃ₜ M) (τ : T) (n : ℕ) : iter (conj h τ) n = conj h (n • τ) := by
  induction n with
  | zero =>
    rw [zero_smul, conj_zero]
    rfl
  | succ n ih =>
    change (conj h τ).comp (iter (conj h τ) n) = _
    rw [ih, conj_comp, succ_nsmul]

/-- The set of the pairs of conjugates of rational rotations and their inverses. -/
def S0 : Set (C(M, M) × C(M, M)) :=
  {p | ∃ h : M ≃ₜ M, (∀ s, h (c0 s) = c0 s) ∧ ∃ t : ℚ,
    p = (conj h (((t : ℝ)) : T), conj h ((-(t : ℝ) : ℝ) : T))}

/-- The segment moved by the iterate of `f` with index `N`. -/
def seg (f : C(M, M)) (N : ℕ) : Set M := range fun s => iter f N (c0 s)

lemma bdd (A : Set M) : Bornology.IsBounded A :=
  isCompact_univ.isBounded.subset (subset_univ A)

lemma seg_nonempty (f : C(M, M)) (N : ℕ) : (seg f N).Nonempty := range_nonempty _

lemma isOpen_gen {Y : Type} [MetricSpace Y] [CompactSpace Y] (φ : C(Y, Y) → C(Y, Y))
    (hφ : Continuous φ) (c : I → Y) (K : Set Y) (ε : ℝ) :
    IsOpen {f : C(Y, Y) | Metric.hausdorffDist (range fun s => φ f (c s)) K < ε} := by
  rw [isOpen_iff_mem_nhds]
  intro f hf
  have hf' : 0 < ε - Metric.hausdorffDist (range fun s => φ f (c s)) K := sub_pos.2 hf
  have h1 := Metric.tendsto_nhds.1 (hφ.tendsto f) _ hf'
  filter_upwards [h1] with f' hf''
  have h2 : Metric.hausdorffDist (range fun s => φ f' (c s)) (range fun s => φ f (c s))
      ≤ dist (φ f') (φ f) := by
    refine Metric.hausdorffDist_le_of_mem_dist dist_nonneg ?_ ?_
    · rintro _ ⟨s, rfl⟩
      exact ⟨_, ⟨s, rfl⟩, ContinuousMap.dist_apply_le_dist (c s)⟩
    · rintro _ ⟨s, rfl⟩
      refine ⟨_, ⟨s, rfl⟩, ?_⟩
      rw [dist_comm]
      exact ContinuousMap.dist_apply_le_dist (c s)
  have hb : ∀ A : Set Y, Bornology.IsBounded A := fun A =>
    isCompact_univ.isBounded.subset (subset_univ A)
  have h3 := Metric.hausdorffDist_triangle (u := K)
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (range_nonempty fun s => φ f' (c s)) (range_nonempty fun s => φ f (c s)) (hb _) (hb _))
  change Metric.hausdorffDist (range fun s => φ f' (c s)) K < ε
  linarith

lemma isOpen_aux (N : ℕ) (K : Set M) (ε : ℝ) :
    IsOpen {f : C(M, M) | Metric.hausdorffDist (seg f N) K < ε} :=
  isOpen_gen (fun f => iter f N) (continuous_iter N) c0 K ε

lemma dense_aux (K : Set M) (hK : IsConnected K) (ε : ℝ) (hε : 0 < ε) (p0 : C(M, M) × C(M, M))
    (hp0 : p0 ∈ S0) (η : ℝ) (hη : 0 < η) :
    ∃ p ∈ S0, dist p p0 < η ∧ ∃ N, Metric.hausdorffDist (seg p.1 N) K < ε := by
  obtain ⟨h, hh, t, rfl⟩ := hp0
  have hq : 0 < t.den := t.den_pos
  set q : ℕ := t.den with hqdef
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hqt : (q : ℝ) * (t : ℝ) = (t.num : ℤ) := by
    have h1 : (t : ℝ) = (t.num : ℝ) / (t.den : ℝ) := by exact_mod_cast (Rat.num_div_den t).symm
    rw [h1, ← hqdef]
    field_simp
  have hhs : ∀ s, h.symm (c0 s) = c0 s := by
    intro s
    rw [Homeomorph.symm_apply_eq, hh]
  -- uniform continuity of h
  have huc := CompactSpace.uniformContinuous_of_continuous h.continuous
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hhδ⟩ := huc (ε / 2) (by linarith)
  obtain ⟨ψ, hψ0, hψ1, hψ2, hψ3⟩ := key q hq (h.symm '' K)
    (hK.image _ h.symm.continuous.continuousOn) δ hδ
  have hψs : ∀ x τ, q • τ = 0 → ψ.symm (ψ x + e0 τ) = x + e0 τ := by
    intro x τ hτ
    rw [Homeomorph.symm_apply_eq, hψ1 x τ hτ]
  let h' : M ≃ₜ M := ψ.symm.trans h
  have hh' : ∀ x, h' x = h (ψ.symm x) := fun x => rfl
  have hh's : ∀ x, h'.symm x = ψ (h.symm x) := fun x => rfl
  have hh'c : ∀ s, h' (c0 s) = c0 s := by
    intro s
    have : ψ.symm (c0 s) = c0 s := by rw [Homeomorph.symm_apply_eq, hψ0]
    rw [hh', this, hh]
  have hconj : ∀ τ, q • τ = 0 → conj h' τ = conj h τ := by
    intro τ hτ
    ext1 x
    rw [conj_apply, conj_apply, hh', hh's, hψs _ _ hτ]
  have ht1 : q • (((t : ℝ)) : T) = 0 := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, hqt, coe_int]
  have ht2 : q • ((-(t : ℝ) : ℝ) : T) = 0 := by
    rw [AddCircle.coe_neg, smul_neg, ht1, neg_zero]
  let g : ℝ → C(M, M) × C(M, M) := fun r => (conj h' ((r : ℝ) : T), conj h' ((-r : ℝ) : T))
  have hgc : Continuous g :=
    ((continuous_conj h').comp (AddCircle.continuous_mk' (1 : ℝ))).prodMk
      ((continuous_conj h').comp ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_neg))
  have hgt : g (t : ℝ) = (conj h (((t : ℝ)) : T), conj h ((-(t : ℝ) : ℝ) : T)) := by
    change (conj h' _, conj h' _) = _
    rw [hconj _ ht1, hconj _ ht2]
  obtain ⟨ρ, hρ, hgρ⟩ := Metric.continuous_iff.1 hgc (t : ℝ) η hη
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hρ
  let α : ℚ := t + 1 / (2 * (q : ℚ) * q * (n + 1))
  have hα : ((α : ℚ) : ℝ) = (t : ℝ) + 1 / (2 * (q : ℝ) * q * (n + 1)) := by
    simp only [α]
    push_cast
    ring
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨g (α : ℝ), ⟨h', hh'c, α, rfl⟩, ?_, (n + 1) * q, ?_⟩
  · rw [← hgt]
    apply hgρ
    rw [hα, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    refine lt_of_le_of_lt ?_ hn
    apply one_div_le_one_div_of_le hn1
    have : (1 : ℝ) ≤ 2 * (q : ℝ) * q := by nlinarith
    nlinarith
  · have hN : ((n + 1) * q) • (((α : ℚ) : ℝ) : T) = ((1 / (2 * (q : ℝ)) : ℝ) : T) := by
      rw [← AddCircle.coe_nsmul, coe_eq]
      refine ⟨(n + 1) * t.num, ?_⟩
      have hz : ((((n : ℤ) + 1) * t.num : ℤ) : ℝ) = ((n : ℝ) + 1) * ((q : ℝ) * (t : ℝ)) := by
        rw [hqt]
        push_cast
        ring
      rw [hz, nsmul_eq_mul, hα]
      push_cast
      field_simp
      ring
    have hseg : seg (g (α : ℝ)).1 ((n + 1) * q)
        = range fun s => h (ψ.symm (c0 s + e0 ((1 / (2 * (q : ℝ)) : ℝ) : T))) := by
      unfold seg
      congr 1
      funext s
      change iter (conj h' (((α : ℚ) : ℝ) : T)) ((n + 1) * q) (c0 s) = _
      rw [iter_conj, hN, conj_apply, hh', hh's, hhs, hψ0]
    rw [hseg]
    refine lt_of_le_of_lt (Metric.hausdorffDist_le_of_mem_dist (r := ε / 2) (by linarith) ?_ ?_)
      (by linarith)
    · rintro _ ⟨s, rfl⟩
      obtain ⟨_, ⟨b, hb, rfl⟩, hd⟩ := hψ2 s
      refine ⟨b, hb, ?_⟩
      have := hhδ hd
      rw [h.apply_symm_apply] at this
      exact this.le
    · intro b hb
      obtain ⟨s, hd⟩ := hψ3 _ ⟨b, hb, rfl⟩
      refine ⟨_, ⟨s, rfl⟩, ?_⟩
      have := hhδ hd
      rw [h.apply_symm_apply] at this
      rw [dist_comm]
      exact this.le

/-- The connected compact sets. -/
abbrev KK : Type := {K : TopologicalSpace.NonemptyCompacts M // IsConnected (K : Set M)}

instance : Nonempty KK := ⟨⟨{0}, by
  rw [TopologicalSpace.NonemptyCompacts.coe_singleton]
  exact isConnected_singleton⟩⟩

abbrev X : Type := closure S0

lemma S0_nonempty : S0.Nonempty :=
  ⟨_, Homeomorph.refl M, fun _ => rfl, 0, rfl⟩

instance : Nonempty X := S0_nonempty.closure.to_subtype

instance : CompleteSpace X := isClosed_closure.completeSpace_coe

lemma exists_generic : ∃ p ∈ closure S0, ∀ n k : ℕ, ∃ N,
    Metric.hausdorffDist (seg p.1 N) ((TopologicalSpace.denseSeq KK n).1 : Set M)
      < 1 / ((k : ℝ) + 1) := by
  let U : ℕ × ℕ → Set X := fun i => ⋃ N : ℕ, {p : X |
    Metric.hausdorffDist (seg p.1.1 N) ((TopologicalSpace.denseSeq KK i.1).1 : Set M)
      < 1 / ((i.2 : ℝ) + 1)}
  have hU : ∀ i, IsOpen (U i) := by
    intro i
    refine isOpen_iUnion fun N => ?_
    exact (isOpen_aux N _ _).preimage (continuous_fst.comp continuous_subtype_val)
  have hD : ∀ i, Dense (U i) := by
    intro i x
    rw [Metric.mem_closure_iff]
    intro η hη
    obtain ⟨p0, hp0, hd⟩ := Metric.mem_closure_iff.1 x.2 (η / 2) (by linarith)
    obtain ⟨p, hp, hd', N, hN⟩ := dense_aux ((TopologicalSpace.denseSeq KK i.1).1 : Set M)
      (TopologicalSpace.denseSeq KK i.1).2 (1 / ((i.2 : ℝ) + 1)) (by positivity) p0 hp0 (η / 2)
      (by linarith)
    refine ⟨⟨p, subset_closure hp⟩, mem_iUnion.2 ⟨N, hN⟩, ?_⟩
    change dist x.1 p < η
    calc dist x.1 p ≤ dist x.1 p0 + dist p0 p := dist_triangle _ _ _
      _ < η / 2 + η / 2 := add_lt_add hd (by rw [dist_comm]; exact hd')
      _ = η := by ring
  obtain ⟨p, hp⟩ := (dense_iInter_of_isOpen hU hD).nonempty
  refine ⟨p.1, p.2, fun n k => ?_⟩
  have := mem_iInter.1 hp (n, k)
  obtain ⟨N, hN⟩ := mem_iUnion.1 this
  exact ⟨N, hN⟩

lemma closure_inv {p : C(M, M) × C(M, M)} (hp : p ∈ closure S0) :
    p.1.comp p.2 = ContinuousMap.id M ∧ p.2.comp p.1 = ContinuousMap.id M := by
  have hcl : IsClosed {p : C(M, M) × C(M, M) | p.1.comp p.2 = ContinuousMap.id M ∧
      p.2.comp p.1 = ContinuousMap.id M} :=
    (isClosed_eq (continuous_fst.compCM continuous_snd) continuous_const).inter
      (isClosed_eq (continuous_snd.compCM continuous_fst) continuous_const)
  refine closure_minimal ?_ hcl hp
  rintro _ ⟨h, -, t, rfl⟩
  constructor
  · change (conj h _).comp (conj h _) = _
    rw [conj_comp, ← AddCircle.coe_add, neg_add_cancel, AddCircle.coe_zero, conj_zero]
  · change (conj h _).comp (conj h _) = _
    rw [conj_comp, ← AddCircle.coe_add, add_neg_cancel, AddCircle.coe_zero, conj_zero]

lemma exists_ne_coe (τ : T) : ∃ r : ℝ, (r : T) ≠ τ := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective τ
  refine ⟨c + 1 / 2, fun h => ?_⟩
  have h' : ((c + 1 / 2 : ℝ) : T) = ((c : ℝ) : T) := h
  rw [coe_eq] at h'
  obtain ⟨k, hk⟩ := h'
  have h2 : (1 : ℝ) = 2 * k := by rw [← hk]; ring
  have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
  omega

noncomputable def base (x : M) (j : Fin 5) : ℝ := (exists_ne_coe (x j)).choose

lemma base_ne (x : M) (j : Fin 5) : x j ≠ ((base x j : ℝ) : T) :=
  (exists_ne_coe (x j)).choose_spec.symm

noncomputable def ch (x : M) : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 5)) :=
  (OpenPartialHomeomorph.pi fun j =>
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (base x j)).symm).transHomeomorph
      (EuclideanSpace.equiv (Fin 5) ℝ).symm.toHomeomorph

lemma mem_ch (x : M) : x ∈ (ch x).source := by
  change x ∈ Set.pi univ fun j =>
    ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) (base x j)).symm).source
  intro j _
  exact base_ne x j

noncomputable abbrev charted : ChartedSpace (EuclideanSpace ℝ (Fin 5)) M where
  atlas := univ
  chartAt := ch
  mem_chart_source := mem_ch
  chart_mem_atlas _ := mem_univ _

lemma main_aux : ∃ (f : M ≃ₜ M) (γ : unitInterval → M),
    IsEmbedding γ ∧ ∀ A : Set M, A.Nonempty → IsConnected A → ∀ ε : ℝ, 0 < ε →
      ∃ n : ℕ, Metric.hausdorffDist (f^[n] '' Set.range γ) A < ε := by
  obtain ⟨p, hp, hp1⟩ := exists_generic
  obtain ⟨hi1, hi2⟩ := closure_inv hp
  let f : M ≃ₜ M :=
    { toFun := p.1
      invFun := p.2
      left_inv := fun x => congrArg (fun g : C(M, M) => g x) hi2
      right_inv := fun x => congrArg (fun g : C(M, M) => g x) hi1
      continuous_toFun := p.1.continuous
      continuous_invFun := p.2.continuous }
  refine ⟨f, c0, (continuous_c0.isClosedEmbedding c0_injective).isEmbedding, ?_⟩
  intro A hA0 hA ε hε
  let K : KK := ⟨⟨⟨closure A, isClosed_closure.isCompact⟩, hA0.closure⟩, hA.closure⟩
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq KK).exists_dist_lt K
    (show (0 : ℝ) < ε / 2 by linarith)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε / 2 by linarith)
  obtain ⟨N, hN⟩ := hp1 n k
  refine ⟨N, ?_⟩
  have h1 : f^[N] '' Set.range c0 = seg p.1 N := by
    unfold seg
    rw [← range_comp]
    congr 1
    funext s
    rw [iter_apply]
    rfl
  have h2 : Metric.hausdorffDist (closure A) ((TopologicalSpace.denseSeq KK n).1 : Set M) < ε / 2 :=
    hn
  have h3 := Metric.hausdorffDist_triangle (u := closure A)
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (seg_nonempty p.1 N)
      (TopologicalSpace.denseSeq KK n).1.nonempty (bdd _) (bdd _))
  rw [h1, ← Metric.hausdorffDist_closure₂]
  rw [Metric.hausdorffDist_comm] at h2
  linarith

end M2.p61907

theorem OMA.solution : type_of% @OMA.S_mo_61907.main := by
  obtain ⟨f, γ, h1, h2⟩ := M2.p61907.main_aux
  exact ⟨5, M2.p61907.M, inferInstance, inferInstance, M2.p61907.charted, f, γ, h1, h2⟩
