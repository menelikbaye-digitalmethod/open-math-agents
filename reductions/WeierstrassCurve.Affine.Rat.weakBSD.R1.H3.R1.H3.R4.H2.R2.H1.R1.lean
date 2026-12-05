import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R2.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R2.H1
-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2_H1_R1

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

/-- At every finite depth, the liftable order-two classes and the rational
point quotient give a lower bound for the analytic order. -/
def H1 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    (∀ r : ℤ, r ^ 3 + A * r + B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, A, B⟩
    ∀ (N : ℕ) [NeZero N]
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
      (a : ℕ),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)) →
      (∀ j : ℕ, j < a → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      let q := Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range)
      let S := W.tateShafarevich
      ∀ n : ℕ, 2 ^ a ≤ q * Nat.card ((nsmulAddMonoidHom (α := S) 2).ker ⊓
        (nsmulAddMonoidHom (α := S) (2 ^ n)).range : AddSubgroup S)

/-- If the first layer is too large, a single finite-depth certificate that
sufficiently many classes fail to lift gives the other comparison. -/
def H2 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    (∀ r : ℤ, r ^ 3 + A * r + B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, A, B⟩
    ∀ (N : ℕ) [NeZero N]
      (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
      (a : ℕ),
      (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (W.LFunction n : ℂ)) →
      (∀ j : ℕ, j < a → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      let q := Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range)
      let S := W.tateShafarevich
      let K := (nsmulAddMonoidHom (α := S) 2).ker
      2 ^ a < q * Nat.card K →
      ∃ n : ℕ, q * Nat.card (K ⊓ (nsmulAddMonoidHom (α := S) (2 ^ n)).range : AddSubgroup S) ≤ 2 ^ a

-- The group-theoretic lemmas below follow the parallel reduction in PR #143529.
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

lemma range_one {G : Type*} [AddCommGroup G] : (nsmulAddMonoidHom (α := G) 1).range = ⊤ :=
  AddMonoidHom.range_eq_top.mpr fun x ↦ ⟨x, one_nsmul x⟩

lemma monotone_card_recurrence {X c : ℕ → ℕ} (a : ℕ) (h0 : X 0 ≠ 0)
    (hs : ∀ n, X (n+1) = c n * X n) (hm : Antitone c)
    (hl : ∀ n, 2^a ≤ c n) (hu : ∃ n, c n ≤ 2^a) :
    ∃ M, ∀ n, M ≤ n → X n ≠ 0 ∧ X (n+1) = 2^a * X n := by
  have hb : 0 < (2 : ℕ)^a := pow_pos (by decide) _
  have hp (n : ℕ) : X n ≠ 0 := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [hs]
      exact mul_ne_zero (ne_of_gt (hb.trans_le (hl n))) ih
  obtain ⟨M, hM⟩ := hu
  exact ⟨M, fun n hn ↦ ⟨hp n, by rw [hs, le_antisymm ((hm hn).trans hM) (hl n)]⟩⟩

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2.H1 := by
  intro h1 h2 A B hdisc hprim hroot W N hN f a hcoeff hvan hnon D s
  let S := W.tateShafarevich
  let R := fun n : ℕ ↦ (nsmulAddMonoidHom (α := W.Point) (2^n)).range
  let q := Nat.card (W.Point ⧸ R 1)
  let K := (nsmulAddMonoidHom (α := S) 2).ker
  let T := fun n : ℕ ↦ K ⊓ (nsmulAddMonoidHom (α := S) (2^n)).range
  let c := fun n : ℕ ↦ q * Nat.card (T n)
  have hlo (n : ℕ) : 2^a ≤ c n := by
    simpa only [c, q, R, K, T, pow_one] using h1 A B hdisc hprim hroot N f a hcoeff hvan hnon n
  have hzero : T 0 = K := by simp only [T, pow_zero, range_one, inf_top_eq]
  have hhi : ∃ n, c n ≤ 2^a := by
    by_cases hh : 2^a < q * Nat.card K
    · have hh' := h2 A B hdisc hprim hroot N f a hcoeff hvan hnon
      simpa only [c, q, R, T, pow_one] using hh' (by simpa only [q, R, pow_one] using hh)
    · exact ⟨0, by simpa only [c, hzero] using le_of_not_gt hh⟩
  have hcard : 0 < Nat.card K := by
    by_contra! h
    have hh := hlo 0
    dsimp only [c] at hh
    rw [hzero, Nat.eq_zero_of_le_zero h, mul_zero] at hh
    exact (pow_pos (by decide : 0 < (2:ℕ)) a).not_ge hh
  have hfin := (Nat.card_pos_iff.mp hcard).2
  have hanti : Antitone c := fun _ _ h ↦
    Nat.mul_le_mul_left _ (antitone_lift_count hfin h)
  have hp (n : ℕ) : D (n+1) = q * D n :=
    exact_point_step (short_double_injective A B hroot) n
  have hs (n : ℕ) : s (n+1) = s n * Nat.card (T n) := sha_step n
  have hstep (n : ℕ) : D (n+1) * s (n+1) = c n * (D n * s n) := by
    rw [hp, hs]
    dsimp only [c]
    ac_rfl
  have h0 : D 0 * s 0 ≠ 0 := by
    change Nat.card (W.Point ⧸ R 0) * Nat.card {x : S // (2^0 : ℕ) • x = 0} ≠ 0
    have hr : R 0 = ⊤ := by simp only [R, pow_zero, range_one]
    rw [hr, ← AddSubgroup.index_eq_card, AddSubgroup.index_top]
    simp
  exact monotone_card_recurrence a h0 hstep hanti hlo hhi

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R2_H1_R1
