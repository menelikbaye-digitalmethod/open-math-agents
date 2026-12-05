import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2

/-!
For a short equation whose monic cubic has no integral root, doubling on
rational points is injective. Thus the point quotient grows by the same
factor at every level, without invoking Mordell–Weil.

Write T_n for the 2-torsion classes of Sha divisible by 2^n in Sha. Their
cardinalities form a decreasing sequence; the quotient of consecutive
Sha counts is exactly |T_n|. The required comparison therefore separates
into a lower bound for each finite lift depth and an upper-bound certificate
at a single depth. The lower bounds also imply finiteness of the first
layers, so no separate finiteness theorem is needed in the assembly.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1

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

/-- Lower bound: at every depth, enough order-two classes still admit lifts. -/
def H2 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    let S := W.tateShafarevich
    let q := Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range)
    let T := fun n : ℕ ↦ (nsmulAddMonoidHom (α := S) 2).ker ⊓
      (nsmulAddMonoidHom (α := S) (2^n)).range
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d → ∀ n : ℕ, 2^d ≤ q * Nat.card (T n)

/-- Upper bound: if the first descent count already exceeds `2^d`, find one
finite depth at which the count of liftable classes drops far enough. -/
def H3 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    let S := W.tateShafarevich
    let q := Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range)
    let T := fun n : ℕ ↦ (nsmulAddMonoidHom (α := S) 2).ker ⊓
      (nsmulAddMonoidHom (α := S) (2^n)).range
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d → 2^d < q * Nat.card (T 0) →
      ∃ n : ℕ, q * Nat.card (T n) ≤ 2^d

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

lemma sha_step {S : Type*} [AddCommGroup S] (n : ℕ) :
    let f := fun i : ℕ ↦ nsmulAddMonoidHom (α := S) (2^i)
    Nat.card (f (n+1)).ker = Nat.card (f n).ker *
      Nat.card ((nsmulAddMonoidHom (α := S) 2).ker ⊓ (f n).range : AddSubgroup S) := by
  intro f
  have he (x : S) : f (n+1) x = (2 : ℕ) • f n x := by
    change (2^(n+1) : ℕ) • x = (2 : ℕ) • ((2^n : ℕ) • x)
    rw [pow_succ', mul_smul]
  have hmap : ((f (n+1)).ker).map (f n) =
      (nsmulAddMonoidHom (α := S) 2).ker ⊓ (f n).range := by
    ext x
    change (∃ y, f (n+1) y = 0 ∧ f n y = x) ↔ (2 : ℕ) • x = 0 ∧ ∃ y, f n y = x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(he y).symm.trans hy, y, rfl⟩
    · rintro ⟨hx, y, rfl⟩
      exact ⟨y, (he y).trans hx, rfl⟩
  have hle : (f n).ker ≤ (f (n+1)).ker := by
    intro x hx
    change f n x = 0 at hx
    change f (n+1) x = 0
    rw [he, hx, smul_zero]
  have hv := AddSubgroup.relIndex_mul_relIndex (⊥ : AddSubgroup S) (f n).ker
    (f (n+1)).ker bot_le hle
  rw [AddSubgroup.relIndex_ker (f (n+1)).ker (f n), hmap] at hv
  simpa only [AddSubgroup.relIndex_bot_left] using hv.symm

lemma antitone_lift_count {S : Type*} [AddCommGroup S]
    (h : Finite (nsmulAddMonoidHom (α := S) 2).ker) :
    Antitone (fun n : ℕ ↦ Nat.card ((nsmulAddMonoidHom (α := S) 2).ker ⊓
      (nsmulAddMonoidHom (α := S) (2^n)).range : AddSubgroup S)) := by
  let K := (nsmulAddMonoidHom (α := S) 2).ker
  let R := fun n : ℕ ↦ (nsmulAddMonoidHom (α := S) (2^n)).range
  apply antitone_nat_of_succ_le
  intro n
  have hle : K ⊓ R (n+1) ≤ K ⊓ R n := by
    apply inf_le_inf le_rfl
    rintro _ ⟨x, rfl⟩
    refine ⟨(2 : ℕ) • x, ?_⟩
    change (2^n : ℕ) • ((2 : ℕ) • x) = (2^(n+1) : ℕ) • x
    rw [← mul_smul, pow_succ]
  let : Finite (K ⊓ R n : AddSubgroup S) :=
    Finite.of_injective _ (AddSubgroup.inclusion_injective (show K ⊓ R n ≤ K from inf_le_left))
  exact Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective hle)

lemma cardinal_dyn_slope {X c : ℕ → ℕ} (d : ℕ) (h0 : X 0 ≠ 0)
    (hstep : ∀ n, X (n+1) = c n * X n) (hanti : Antitone c)
    (hlo : ∀ n, 2^d ≤ c n) (hhi : ∃ n, c n ≤ 2^d) :
    Tendsto (fun n : ℕ ↦ Real.log (X n) / n) atTop (𝓝 ((d:ℝ)*Real.log 2)) := by
  have hp : ∀ n, 0 < X n := by
    intro n
    induction n with
    | zero => exact Nat.pos_of_ne_zero h0
    | succ n ih => rw [hstep]; exact Nat.mul_pos ((pow_pos (by decide : 0 < (2:ℕ)) d).trans_le (hlo n)) ih
  obtain ⟨N,hN⟩ := hhi
  have hst (n : ℕ) (hn : N ≤ n) : c n = 2^d := le_antisymm ((hanti hn).trans hN) (hlo n)
  have hb : 0 < (2:ℝ)^d := by positivity
  obtain ⟨a,ha,ht⟩ := OMA.BSDAsymptotic.normalized_limit_of_eventual_recurrence
    (X := fun n ↦ (X n : ℝ)) hb (by
      refine ⟨N, fun n hn ↦ ⟨Nat.cast_pos.mpr (hp n), ?_⟩⟩
      exact_mod_cast (hstep n).trans (by rw [hst n hn]))
  simpa only [Real.log_pow] using OMA.BSDAsymptotic.real_log_slope_of_normalized X hb ha ht

lemma range_one {G : Type*} [AddCommGroup G] : (nsmulAddMonoidHom (α := G) 1).range = ⊤ :=
  AddMonoidHom.range_eq_top.mpr fun x ↦ ⟨x, one_nsmul x⟩

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2.H1 := by
  intro h1 h2 h3 A B hdisc hprim hroot W X
  let S := W.tateShafarevich
  let R := fun n : ℕ ↦ (nsmulAddMonoidHom (α := W.Point) (2^n)).range
  let q := Nat.card (W.Point ⧸ R 1)
  let T := fun n : ℕ ↦ (nsmulAddMonoidHom (α := S) 2).ker ⊓
    (nsmulAddMonoidHom (α := S) (2^n)).range
  obtain ⟨L,d,hL,hord⟩ := h1 A B hdisc hprim hroot
  have hlo (n : ℕ) : 2^d ≤ q * Nat.card (T n) := by
    simpa only [q, R, pow_one] using h2 A B hdisc hprim hroot L d hL hord n
  have hhi : ∃ n, q * Nat.card (T n) ≤ 2^d := by
    by_cases hh : 2^d < q * Nat.card (T 0)
    · have h := h3 A B hdisc hprim hroot L d hL hord
      simpa only [q, R, pow_one] using h (by simpa only [q, R, pow_one] using hh)
    · exact ⟨0, Nat.le_of_not_gt hh⟩
  have hzero : T 0 = (nsmulAddMonoidHom (α := S) 2).ker := by simp only [T, pow_zero, range_one, inf_top_eq]
  have hcard : 0 < Nat.card (nsmulAddMonoidHom (α := S) 2).ker := by
    apply Nat.pos_of_ne_zero
    intro h
    have hh := hlo 0
    rw [hzero, h, mul_zero] at hh
    exact (pow_pos (by decide : 0 < (2:ℕ)) d).not_ge hh
  have hfin := (Nat.card_pos_iff.mp hcard).2
  have hanti : Antitone (fun n ↦ q * Nat.card (T n)) := fun _ _ h ↦
    Nat.mul_le_mul_left _ (antitone_lift_count hfin h)
  have hp (n : ℕ) : Nat.card (W.Point ⧸ R (n+1)) = q * Nat.card (W.Point ⧸ R n) :=
    exact_point_step (short_double_injective A B hroot) n
  have hs (n : ℕ) : Nat.card {x : S // (2^(n+1) : ℕ) • x = 0} =
      Nat.card {x : S // (2^n : ℕ) • x = 0} * Nat.card (T n) := sha_step n
  have hX (n : ℕ) : X W (n+1) = (q * Nat.card (T n)) * X W n := by
    change Nat.card (W.Point ⧸ R (n+1)) * Nat.card {x : S // (2^(n+1) : ℕ) • x = 0} =
      (q * Nat.card (T n)) * (Nat.card (W.Point ⧸ R n) * Nat.card {x : S // (2^n : ℕ) • x = 0})
    rw [hp, hs]
    ac_rfl
  have hX0 : X W 0 ≠ 0 := by
    change Nat.card (W.Point ⧸ R 0) * Nat.card {x : S // (2^0 : ℕ) • x = 0} ≠ 0
    have hr : R 0 = ⊤ := by simp only [R, pow_zero, range_one]
    rw [hr, ← AddSubgroup.index_eq_card, AddSubgroup.index_top]
    simp
  refine ⟨L,d,id,hL,hord,tendsto_id,?_⟩
  exact cardinal_dyn_slope d hX0 hX hanti hlo hhi

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1
