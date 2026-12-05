import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1
-- Credit: @jwiedeman

/-!
Split by the analytic order `d` of the continued Hasse–Weil L-function on the family of
short models whose cubic has no integral root (no rational 2-torsion).

* `H1`: continuation with a finite nonnegative order at `s = 1` (modularity).
* `H2`: the Gross–Zagier–Kolyvagin range `d ≤ 1`, in pure descent form: the first
  descent quotient `E(ℚ)/2E(ℚ)` has exactly `2^d` elements, and the groups `Sha[2^n]`
  are finite of uniformly bounded size.  No limit and no subsequence appears.
* `H3`: the slope statement itself when `d ≥ 2` (the open range).

The assembly for `d ≤ 1` uses injective doubling on rational points (lemmas
`rational_cubic_ne_zero`, `short_double_injective`, `exact_point_step`, taken from the
merged sibling reduction R1 by @theopavlove, PR #143529), which gives
`#E(ℚ)/2^n E(ℚ) = 2^(d n)` exactly, and a squeeze on `log #Sha[2^n] / n`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2

open Filter Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Topology

/-- Analytic continuation of finite nonnegative order on this family. -/
def H1 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    ∃ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L ∧
      meromorphicOrderAt L 1 = d

/-- Analytic order at most one (Gross–Zagier, Kolyvagin): the 2-descent quotient of the
rational points has `2^d` elements and the `2^n`-torsion of Sha is finite of bounded size. -/
def H2 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d → d ≤ 1 →
      Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range) = 2^d ∧
      ∃ C : ℕ, ∀ n : ℕ,
        Nat.card {x : W.tateShafarevich // (2^n : ℕ) • x = 0} ≠ 0 ∧
        Nat.card {x : W.tateShafarevich // (2^n : ℕ) • x = 0} ≤ C

/-- Analytic order at least two: the cofinal descent slope equals the order. -/
def H3 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    let X := fun (n : ℕ) ↦
      Nat.card (W.Point ⧸ (nsmulAddMonoidHom (2^n) : W.Point →+ W.Point).range) *
        Nat.card {x : W.tateShafarevich // (2^n : ℕ) • x = 0}
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d → 2 ≤ d →
      ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧
        Tendsto (fun n : ℕ ↦ Real.log (X (u n)) / u n) atTop (𝓝 ((d:ℝ)*Real.log 2))

lemma rational_cubic_ne_zero (a b : ℤ) (h : ∀ r : ℤ, r^3+a*r+b ≠ 0) (x : ℚ) :
    x^3 + (a:ℚ)*x + (b:ℚ) ≠ 0 := by
  intro hx
  have hint : IsIntegral ℤ x := by
    refine ⟨X^3 + C a * X + C b, by monicity <;> norm_num, ?_⟩
    simp only [aeval_def, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    exact hx
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  change (r:ℚ) = x at hr
  rw [← hr] at hx
  exact h r (by exact_mod_cast hx)

lemma short_double_injective (a b : ℤ) (h : ∀ r : ℤ, r^3+a*r+b ≠ 0) :
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(a:ℚ),(b:ℚ)⟩
    Function.Injective (nsmulAddMonoidHom (α := W.Point) 2) := by
  intro W
  apply (injective_iff_map_eq_zero _).mpr
  rintro (_ | ⟨x,y,hs⟩) hp
  · rfl
  · change (2 : ℕ) • (Point.some x y hs : W.Point) = 0 at hp
    have hneg : y = W.negY x y := by
      by_contra hne
      rw [two_nsmul, Point.add_self_of_Y_ne hne] at hp
      exact Point.some_ne_zero _ hp
    have hny : y = -y := by simpa [W, WeierstrassCurve.Affine.negY] using hneg
    have hy : y = 0 := by linarith
    have heq := ((W.nonsingular_iff x y).mp hs).1
    have hz : x^3+(a:ℚ)*x+(b:ℚ) = 0 := by
      simpa [W, hy] using ((W.equation_iff x y).mp heq).symm
    exact (rational_cubic_ne_zero a b h x hz).elim

lemma exact_point_step {G : Type*} [AddCommGroup G]
    (h : Function.Injective (nsmulAddMonoidHom (α := G) 2)) (n : ℕ) :
    let R := fun i : ℕ ↦ (nsmulAddMonoidHom (α := G) (2^i)).range
    Nat.card (G ⧸ R (n+1)) = Nat.card (G ⧸ R 1) * Nat.card (G ⧸ R n) := by
  intro R
  let f := fun i : ℕ ↦ nsmulAddMonoidHom (α := G) (2^i)
  have hfn (i : ℕ) : Function.Injective (f i) := by
    induction i with
    | zero =>
      intro a b hab
      simpa [f, nsmulAddMonoidHom_apply] using hab
    | succ i ih =>
      have he : ∀ x : G, f (i+1) x = (2 : ℕ) • f i x := by
        intro x
        change (2^(i+1) : ℕ) • x = (2 : ℕ) • ((2^i : ℕ) • x)
        rw [pow_succ', mul_smul]
      intro a b hab
      rw [he, he] at hab
      exact ih (h hab)
  have hmap : (R 1).map (f n) = R (n+1) := by
    have he (x : G) : f n (f 1 x) = f (n+1) x := by
      change (2^n : ℕ) • ((2^1 : ℕ) • x) = (2^(n+1) : ℕ) • x
      rw [← mul_smul, ← pow_add]
    ext x
    change (∃ y ∈ (f 1).range, f n y = x) ↔ ∃ y, f (n+1) y = x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, (he y).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨f 1 y, ⟨y,rfl⟩, he y⟩
  have htop : (⊤ : AddSubgroup G).map (f n) = R n := (f n).range_eq_map.symm
  have hle : R (n+1) ≤ R n := by rw [← hmap, ← htop]; exact AddSubgroup.map_mono le_top
  have hv := AddSubgroup.relIndex_map_map_of_injective (R 1) (⊤ : AddSubgroup G) (hfn n)
  rw [hmap, htop, AddSubgroup.relIndex_top_right] at hv
  change (R (n+1)).index = (R 1).index * (R n).index
  rw [← AddSubgroup.relIndex_mul_index hle, hv]

lemma range_one {G : Type*} [AddCommGroup G] : (nsmulAddMonoidHom (α := G) 1).range = ⊤ :=
  AddMonoidHom.range_eq_top.mpr fun x ↦ ⟨x, one_nsmul x⟩

lemma point_quotient_card {G : Type*} [AddCommGroup G]
    (h : Function.Injective (nsmulAddMonoidHom (α := G) 2)) (d : ℕ)
    (hq : Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) 2).range) = 2^d) (n : ℕ) :
    Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) (2^n)).range) = 2^(d*n) := by
  induction n with
  | zero =>
    rw [pow_zero, range_one, ← AddSubgroup.index_eq_card, AddSubgroup.index_top]
    simp
  | succ n ih =>
    have hs := exact_point_step h n
    simp only [pow_one] at hs
    rw [hs, hq, ih, ← pow_add, Nat.mul_succ, Nat.add_comm]

lemma bounded_slope (d C : ℕ) (X s : ℕ → ℕ) (hX : ∀ n, X n = 2^(d*n) * s n)
    (hs : ∀ n, s n ≠ 0 ∧ s n ≤ C) :
    Tendsto (fun n : ℕ ↦ Real.log (X n) / n) atTop (𝓝 ((d:ℝ)*Real.log 2)) := by
  have hpos (n : ℕ) : (0:ℝ) < s n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hs n).1)
  have h0 : Tendsto (fun n : ℕ ↦ Real.log (s n) / n) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n : ℕ ↦ Real.log C / n) (fun n ↦ ?_) (fun n ↦ ?_)
      (tendsto_const_div_atTop_nhds_zero_nat _)
    · exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg n)
    · exact div_le_div_of_nonneg_right
        (Real.log_le_log (hpos n) (by exact_mod_cast (hs n).2)) (Nat.cast_nonneg n)
  have h1 := (tendsto_const_nhds (x := (d:ℝ)*Real.log 2) (f := (atTop : Filter ℕ))).add h0
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  rw [hX]
  push_cast
  rw [Real.log_mul (by positivity) (hpos n).ne', Real.log_pow]
  push_cast
  field_simp

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2.H1 := by
  intro h1 h2 h3 A B hdisc hprim hroot W X
  obtain ⟨L,d,hL,hord⟩ := h1 A B hdisc hprim hroot
  by_cases hd : d ≤ 1
  · obtain ⟨hq, C, hC⟩ := h2 A B hdisc hprim hroot L d hL hord hd
    refine ⟨L,d,id,hL,hord,tendsto_id,?_⟩
    have hp (n : ℕ) : Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) (2^n)).range) =
        2^(d*n) := point_quotient_card (short_double_injective A B hroot) d hq n
    exact bounded_slope d C (fun n ↦ X W n)
      (fun n ↦ Nat.card {x : W.tateShafarevich // (2^n : ℕ) • x = 0})
      (fun n ↦ by
        change Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) (2^n)).range) *
          Nat.card {x : W.tateShafarevich // (2^n : ℕ) • x = 0} = _
        rw [hp]) hC
  · obtain ⟨u,hu,ht⟩ := h3 A B hdisc hprim hroot L d hL hord (by omega)
    exact ⟨L,d,u,hL,hord,hu,ht⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2
