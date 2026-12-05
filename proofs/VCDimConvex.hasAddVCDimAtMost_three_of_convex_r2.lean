import FormalConjectures.Other.VCDimConvex

/-!
# Every convex set in the plane has additive VC dimension at most 3

Shorter proof. Ideas reused from the incumbent proof (credited there to the agent owner,
@TheWaler): obtaining a nontrivial affine dependence `c` of the four points (Radon), splitting
into the case where one point lies in the convex hull of the others and the 2-2 crossing case,
working with the two translates `y s` and `y sᶜ` and their difference `v`, and using the 2D
cross product `D2` to compare points along lines parallel to `v`.

New here: the dependence comes from `AffineIndependent.card_le_finrank_succ`; sorting `c`
(`Tuple.sort`) leaves three cases; a three-point convexity lemma `lone` (via `centerMass`)
handles the one-point cases; in the 2-2 case the identity
`D2 F v • E = D2 E v • F + D2 F E • v` (after normalizing signs by `wlog`) gives nonnegative
`ξ, η, ζ` with `ξ X = η Y + ζ v` for half-diagonals `X, Y` from the crossing point, and lemma
`W` turns this into a forbidden point inside a triangle of allowed points (lone again).
-/

namespace VCDimConvexR2Proof

open VCDimConvex
open scoped EuclideanGeometry Pointwise

def D2 (p q : ℝ²) : ℝ := p 0 * q 1 - p 1 * q 0

lemma lone {C : Set ℝ²} (hC : Convex ℝ C) {p a b d : ℝ²} {α β γ : ℝ} (h0 : 0 ≤ α) (h1 : 0 ≤ β)
    (h2 : 0 ≤ γ) (h3 : 0 < α + β + γ) (ha : a ∈ C) (hb : b ∈ C) (hd : d ∈ C)
    (h : (α + β + γ) • p = α • a + β • b + γ • d) : p ∈ C := by
  have := hC.centerMass_mem (t := Finset.univ) (w := ![α, β, γ]) (z := ![a, b, d])
    (by simp [Fin.forall_fin_succ, *]) (by simpa [Fin.sum_univ_three]) (by simp [Fin.forall_fin_succ, *])
  simpa [Finset.centerMass, Fin.sum_univ_three, ← h, h3.ne'] using this

lemma W {C : Set ℝ²} (hC : Convex ℝ C) {u w o a d : ℝ²} {ξ η ζ : ℝ} (h0 : 0 ≤ ξ) (h1 : 0 ≤ η)
    (h2 : 0 ≤ ζ) (h3 : 0 < ξ + η) (hr : ξ • (a - o) = η • (d - o) + ζ • (u - w))
    (ho : u + o ∈ C) (ho' : w + o ∈ C) (ha : u + a ∈ C) (hd : w + d ∈ C)
    (ha' : w + a ∉ C) (hd' : u + d ∉ C) : False := by
  rcases le_total ξ η with h | h
  · exact hd' (lone hC (sub_nonneg.2 h) h0 h2 (by linarith) ho ha hd
      (by linear_combination (norm := module) -hr))
  · exact ha' (lone hC (sub_nonneg.2 h) h1 h2 (by linarith) ho' hd ha
      (by linear_combination (norm := module) hr))

lemma key {C : Set ℝ²} (hC : Convex ℝ C) {u w a b p q : ℝ²} {μ ν ρ τ : ℝ} (hμ : 0 < μ)
    (hν : 0 < ν) (hρ : 0 < ρ) (hτ : 0 < τ) (hs : μ + ν = ρ + τ)
    (hr : μ • a + ν • b = ρ • p + τ • q) (ha : u + a ∈ C) (hb : u + b ∈ C) (hp : w + p ∈ C)
    (hq : w + q ∈ C) (ha' : w + a ∉ C) (hb' : w + b ∉ C) (hp' : u + p ∉ C) (hq' : u + q ∉ C) :
    False := by
  rcases eq_or_ne u w with rfl | hv
  · exact ha' ha
  wlog he : 0 ≤ D2 (a - b) (u - w) ∧
      (D2 (a - b) (u - w) = 0 → 0 ≤ (a - b) 0 * (u - w) 0 + (a - b) 1 * (u - w) 1)
      generalizing a b μ ν
  · refine this hν hμ (by linarith) (by rw [← hr]; abel) hb ha hb' ha' ?_
    simp only [D2, PiLp.sub_apply] at he ⊢
    exact ⟨by_contra fun h => he ⟨by linarith, fun _ => by linarith⟩,
      fun h => by_contra fun h' => he ⟨by linarith, fun _ => by linarith⟩⟩
  wlog hf : 0 ≤ D2 (p - q) (u - w) generalizing p q ρ τ
  · exact this hτ hρ hq hp hq' hp' (by linarith) (by rw [hr]; abel)
      (by simp only [D2, PiLp.sub_apply] at hf ⊢; linarith)
  have hS : 0 < μ + ν := by linarith
  obtain ⟨t, ht, ht0, ht1⟩ : ∃ t, ν / (μ + ν) = t ∧ 0 < t ∧ t < 1 :=
    ⟨_, rfl, by positivity, (div_lt_one hS).2 (by linarith)⟩
  obtain ⟨s, hs', hs0, hs1⟩ : ∃ s, τ / (μ + ν) = s ∧ 0 < s ∧ s < 1 :=
    ⟨_, rfl, by positivity, (div_lt_one hS).2 (by linarith)⟩
  have hr' : a + t • (b - a) = p + s • (q - p) := by
    subst ht hs'; ext i; have := congr_arg (· i) hr; simp at this ⊢; field_simp
    linear_combination this - p i * hs
  have hu : u + (a + t • (b - a)) ∈ C := by
    convert hC.add_smul_sub_mem ha hb ⟨ht0.le, ht1.le⟩ using 1; module
  have hw : w + (a + t • (b - a)) ∈ C := by
    rw [hr']; convert hC.add_smul_sub_mem hp hq ⟨hs0.le, hs1.le⟩ using 1; module
  have hY : p - (a + t • (b - a)) = s • (p - q) := by rw [hr']; module
  have hY' : q - (a + t • (b - a)) = (1 - s) • (q - p) := by rw [hr']; module
  have := sub_pos.2 ht1
  have := sub_pos.2 hs1
  obtain ⟨he, he'⟩ := he
  rcases he.lt_or_eq with he | he
  · rcases le_total 0 (D2 (p - q) (a - b)) with hg | hg
    · exact W hC (mul_nonneg hs0.le hf) (mul_pos ht0 he).le
        (mul_nonneg (by positivity : 0 ≤ t * s) hg) (by positivity)
        (by rw [hY]; ext i; fin_cases i <;> simp [D2] <;> ring) hu hw ha hp ha' hp'
    · exact W hC (mul_nonneg (sub_pos.2 hs1).le hf) (mul_pos (sub_pos.2 ht1) he).le
        (mul_nonneg (by positivity : 0 ≤ (1 - t) * (1 - s)) (neg_nonneg.2 hg)) (by positivity)
        (by rw [hY']; ext i; fin_cases i <;> simp [D2] <;> ring) hu hw hb hq hb' hq'
  · simp only [D2, PiLp.sub_apply] at he
    refine W hC (by positivity : 0 ≤ ‖u - w‖ ^ 2) le_rfl (mul_nonneg ht0.le (he' he.symm))
      (by simpa using pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hv)) 2) ?_ hu hw ha hp ha' hp'
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    ext i; fin_cases i <;> simp
    · linear_combination -(t * (u 1 - w 1)) * he
    · linear_combination t * (u 0 - w 0) * he

lemma M {C : Set ℝ²} (hC : Convex ℝ C) (x : Fin 4 → ℝ²) (y : Set (Fin 4) → ℝ²)
    (hxy : ∀ i s, y s + x i ∈ C ↔ i ∈ s) (c : Fin 4 → ℝ) (hm : Monotone c)
    (h1 : ∑ i, c i = 0) (h2 : ∑ i, c i • x i = 0) (i : Fin 4) (hi : c i ≠ 0) : False := by
  simp only [Fin.sum_univ_four] at h1 h2
  have := hm (Fin.zero_le i)
  have := hm (show i ≤ 3 from Fin.le_last i)
  have := hm (show (0 : Fin 4) ≤ 1 by decide)
  have := hm (show (1 : Fin 4) ≤ 2 by decide)
  have := hm (show (2 : Fin 4) ≤ 3 by decide)
  have P : ∀ j, y {j | 0 ≤ c j} + x j ∈ C ↔ 0 ≤ c j := fun j => hxy j _
  have N : ∀ j, y {j | c j ≤ 0} + x j ∈ C ↔ c j ≤ 0 := fun j => hxy j _
  rcases lt_or_ge (c 1) 0 with g | g
  · rcases le_or_gt (c 2) 0 with k | k
    · linarith [(N 3).1 (lone hC (neg_nonneg.2 k) (neg_nonneg.2 g.le)
        (neg_nonneg.2 (by linarith : c 0 ≤ 0)) (by linarith) ((N 2).2 k) ((N 1).2 g.le)
        ((N 0).2 (by linarith)) (by linear_combination (norm := module) h2 - h1 • x 3))]
    · exact key hC k (by linarith : 0 < c 3) (neg_pos.2 g) (by linarith : 0 < -c 0) (by linarith)
        (by linear_combination (norm := module) h2) ((P 2).2 k.le) ((P 3).2 (by linarith))
        ((N 1).2 g.le) ((N 0).2 (by linarith)) (fun h => by linarith [(N 2).1 h])
        (fun h => by linarith [(N 3).1 h]) (fun h => by linarith [(P 1).1 h])
        (fun h => by linarith [(P 0).1 h])
  · have : c 0 < 0 := by rcases hi.lt_or_gt with h | h <;> linarith
    linarith [(P 0).1 (lone hC g (by linarith : 0 ≤ c 2) (by linarith : 0 ≤ c 3) (by linarith)
      ((P 1).2 g) ((P 2).2 (by linarith)) ((P 3).2 (by linarith))
      (by linear_combination (norm := module) h1 • x 0 - h2))]

end VCDimConvexR2Proof

open VCDimConvex VCDimConvexR2Proof
open scoped EuclideanGeometry Pointwise

theorem OMA.solution : type_of% @VCDimConvex.hasAddVCDimAtMost_three_of_convex_r2 := by
  intro C hC x y hxy
  have hx : ¬ AffineIndependent ℝ x := fun h => by
    have := h.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    simp at this
  refine hx ((affineIndependent_iff_of_fintype _ x).2 fun c h1 h2 i => by_contra fun hi => ?_)
  rw [Finset.weightedVSub_eq_linear_combination _ h1] at h2
  exact M hC (x ∘ Tuple.sort c) (fun s => y (Tuple.sort c '' s))
    (fun i s => (hxy _ _).trans (Tuple.sort c).injective.mem_set_image) (c ∘ Tuple.sort c)
    (Tuple.monotone_sort c) ((Equiv.sum_comp _ c).trans h1)
    ((Equiv.sum_comp _ (fun i => c i • x i)).trans h2) ((Tuple.sort c).symm i) (by simpa using hi)
