import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2
import Mathlib

/-!
For a short model with no rational point of order two, let T(n) consist of
the elements of Sha[2] divisible in Sha by 2^n. Its intersection over all
depths is an elementary two-group. Once Sha[2] is finite the intersection
is attained at a finite depth. The point quotient and this intersection
determine the eventual growth exponent of the descent counts.

The rational 2-parity theorem of Dokchitser and Dokchitser, Ann. of Math.
172 (2010), 567–596, motivates the parity input on the deeply divisible
subgroup. Board notes #642375 and #642764 explain its description in
terms of coherent towers and the Tate module modulo two.
With this sign information, each one-sided estimate can lose a factor of
four: adjacent exponents of the given parity differ by two. The upper
estimate needs a single finite depth, the lower estimate arbitrarily large
depths. Neither analytic estimate requires knowledge of the stable depth.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3

open Filter Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Topology

/-- Finiteness of the first rational point quotient and Sha torsion layer. -/
def H1 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    let S := W.tateShafarevich
    Finite (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range) ∧
      Finite (nsmulAddMonoidHom (α := S) 2).ker

/-- Analytic continuation with the parity of the deep two-descent exponent. -/
def H2 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    let S := W.tateShafarevich
    let q := Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range)
    let T := fun n : ℕ ↦ (nsmulAddMonoidHom (α := S) 2).ker ⊓
      (nsmulAddMonoidHom (α := S) (2^n)).range
    ∃ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L ∧
      meromorphicOrderAt L 1 = d ∧
      (Nat.log 2 (q * Nat.card (⨅ n, T n : AddSubgroup S))) % 2 = d % 2

/-- Arbitrarily deep finite descent multipliers are greater than a quarter
of the analytic multiplier. -/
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
      meromorphicOrderAt L 1 = d →
      ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ 2^d < 4 * (q * Nat.card (T n))

/-- A single finite-depth descent multiplier is less than four times the
analytic multiplier. -/
def H4 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    let S := W.tateShafarevich
    let q := Nat.card (W.Point ⧸ (nsmulAddMonoidHom (α := W.Point) 2).range)
    let T := fun n : ℕ ↦ (nsmulAddMonoidHom (α := S) 2).ker ⊓
      (nsmulAddMonoidHom (α := S) (2^n)).range
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d →
      ∃ m : ℕ, q * Nat.card (T m) < 4 * 2^d

-- uses note #628807
-- The four doubling and index lemmas below are from the merged R1 reduction.
lemma rational_cubic_ne_zero (a b : ℤ) (h : ∀ r : ℤ, r^3+a*r+b ≠ 0) (x : ℚ) :
    x^3 + (a:ℚ)*x + (b:ℚ) ≠ 0 := by
  intro hx
  have hint : IsIntegral ℤ x := by
    refine ⟨X^3 + C a * X + C b, by monicity <;> norm_num, ?_⟩
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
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

lemma range_one {G : Type*} [AddCommGroup G] : (nsmulAddMonoidHom (α := G) 1).range = ⊤ :=
  AddMonoidHom.range_eq_top.mpr fun x ↦ ⟨x, one_nsmul x⟩


/-- Finite descending chains of subgroups attain their full intersection. -/
lemma stable_intersection {G : Type*} [AddGroup G] (T : ℕ → AddSubgroup G)
    (hT : Antitone T) (hfin : Finite (T 0)) :
    ∃ N : ℕ, ∀ n, N ≤ n → T n = ⨅ i, T i := by
  have hf (n : ℕ) : Finite (T n) :=
    @Finite.of_injective _ _ hfin _ (AddSubgroup.inclusion_injective (hT (Nat.zero_le n)))
  let sz := fun n : ℕ ↦ Nat.card (T n)
  obtain ⟨N, hN⟩ := Nat.sInf_mem (Set.range_nonempty sz)
  have eqN (j : ℕ) (hj : N ≤ j) : T j = T N := by
    let : Finite (T N) := hf N
    apply AddSubgroup.eq_of_le_of_card_ge (hT hj)
    change sz N ≤ sz j
    rw [hN]
    exact Nat.sInf_le (Set.mem_range_self j)
  have attained : T N = ⨅ i, T i := by
    apply le_antisymm (le_iInf fun i ↦ ?_) (iInf_le _ N)
    rcases le_total i N with hi | hi
    · exact hT hi
    · exact (eqN i hi).ge
  exact ⟨N, fun n hn ↦ (eqN n hn).trans attained⟩

lemma parity_sandwich {d e : ℕ} (parity : e % 2 = d % 2)
    (lower : (2:ℕ)^d < 4 * 2^e) (upper : (2:ℕ)^e < 4 * 2^d) : e = d := by
  have four (k : ℕ) : (4:ℕ) * 2^k = 2^(k+2) := by rw [pow_add]; omega
  rw [four] at lower upper
  have hd : d < e+2 := lt_of_not_ge fun h ↦
    lower.not_ge (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  have he : e < d+2 := lt_of_not_ge fun h ↦
    upper.not_ge (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  omega

/-- The point quotient and the subgroup of deeply divisible classes both
have cardinality a power of two. -/
lemma deep_multiplier {G S : Type*} [AddCommGroup G] [AddCommGroup S]
    (hqfin : Finite (G ⧸ (nsmulAddMonoidHom (α := G) 2).range))
    (K : AddSubgroup S) (hK : K ≤ (nsmulAddMonoidHom (α := S) 2).ker)
    (hKfin : Finite K) :
    ∃ e : ℕ, Nat.card (G ⧸ (nsmulAddMonoidHom (α := G) 2).range) * Nat.card K = 2^e := by
  let D := (nsmulAddMonoidHom (α := G) 2).range
  let : Finite (G ⧸ D) := hqfin
  let : Finite K := hKfin
  obtain ⟨r,hr⟩ := OMA.BSDLayerArithmetic.card_eq_two_pow_of_two_nsmul (V := G ⧸ D) (by
    intro z
    obtain ⟨p,rfl⟩ := QuotientAddGroup.mk'_surjective D z
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨p,rfl⟩)
  obtain ⟨s,hs⟩ := OMA.BSDLayerArithmetic.card_eq_two_pow_of_two_nsmul (V := K)
    fun x ↦ Subtype.ext (hK x.property)
  exact ⟨r+s, by rw [pow_add, ← hr, ← hs]⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2.H1 := by
  intro finiteFirst analyticParity lower upper A B hdisc hprim hroot W X
  let S := W.tateShafarevich
  let R := fun n : ℕ ↦ (nsmulAddMonoidHom (α := W.Point) (2^n)).range
  let q := Nat.card (W.Point ⧸ R 1)
  let K := (nsmulAddMonoidHom (α := S) 2).ker
  let T := fun n : ℕ ↦ K ⊓ (nsmulAddMonoidHom (α := S) (2^n)).range
  let D := ⨅ n, T n
  obtain ⟨pointsFinite,kFinite⟩ := finiteFirst A B hdisc hprim hroot
  have htfin (n : ℕ) : Finite (T n) :=
    @Finite.of_injective _ _ kFinite _ (AddSubgroup.inclusion_injective (show T n ≤ K from inf_le_left))
  have hT : Antitone T := antitone_nat_of_succ_le fun n ↦
    inf_le_inf_left K (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.range_nsmul_pow_succ_le 2 n)
  have hD (n : ℕ) : D ≤ T n := iInf_le T n
  have hdK : D ≤ K := (hD 0).trans inf_le_left
  have dFinite : Finite D := @Finite.of_injective _ _ kFinite _ (AddSubgroup.inclusion_injective hdK)
  obtain ⟨e,he⟩ := deep_multiplier pointsFinite D hdK dFinite
  change q * Nat.card D = 2^e at he
  obtain ⟨N,stable⟩ := stable_intersection T hT (htfin 0)
  change ∀ n, N ≤ n → T n = D at stable
  obtain ⟨L,d,hL,hord,hparity⟩ := analyticParity A B hdisc hprim hroot
  change Nat.log 2 (q * Nat.card D) % 2 = d % 2 at hparity
  rw [he, Nat.log_pow (by decide : 1 < 2)] at hparity
  obtain ⟨n,hn,hlower⟩ := lower A B hdisc hprim hroot L d hL hord N
  change 2^d < 4 * (q * Nat.card (T n)) at hlower
  rw [stable n hn, he] at hlower
  obtain ⟨m,hupper⟩ := upper A B hdisc hprim hroot L d hL hord
  change q * Nat.card (T m) < 4 * 2^d at hupper
  have hle (k : ℕ) : q * Nat.card D ≤ q * Nat.card (T k) :=
    Nat.mul_le_mul_left q (@Nat.card_le_card_of_injective _ _ (htfin k) _ (AddSubgroup.inclusion_injective (hD k)))
  have hexact := parity_sandwich hparity hlower (he ▸ (hle m).trans_lt hupper)
  subst e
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

  have hpos (k : ℕ) : 0 < X W k := by
    induction k with
    | zero => exact Nat.pos_of_ne_zero hX0
    | succ k ih =>
      rw [hX k]
      exact Nat.mul_pos ((pow_pos (by decide : 0 < (2:ℕ)) d).trans_le (he ▸ hle k)) ih
  have hbase : 0 < (2:ℝ)^d := by positivity
  obtain ⟨a,ha,ht⟩ := OMA.BSDAsymptotic.normalized_limit_of_eventual_recurrence
    (X := fun k ↦ (X W k : ℝ)) hbase (by
      refine ⟨N, fun k hk ↦ ⟨Nat.cast_pos.mpr (hpos k), ?_⟩⟩
      exact_mod_cast (hX k).trans (by rw [stable k hk, he]))
  refine ⟨L,d,id,hL,hord,tendsto_id,?_⟩
  simpa only [id_eq,Real.log_pow] using OMA.BSDAsymptotic.real_log_slope_of_normalized (X W) hbase ha ht

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R3

