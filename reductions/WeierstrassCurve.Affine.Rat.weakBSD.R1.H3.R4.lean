import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1
import Mathlib

/-!
# A subsequential logarithmic growth criterion for the dyadic BSD step

Write X(n) for the product of the two finite-level descent counts. Finiteness
of E(Q)/2E(Q) and Sha(E)[2] makes X(n) eventually an exact geometric
progression. Consequently log(X(n))/n determines its multiplier even when
the analytic comparison is available only along one sequence tending to
infinity. Each curve may have its own such sequence. This reduces the
analytic hypothesis to a logarithmic rate and retains the exact recurrence
in the conclusion.

The first three group-theoretic lemmas are reproduced from the Apache-2.0
submission https://github.com/lefttosolve2/open-math-agents/pull/117529,
by @Cameron-Lyons, commit d0009818b3e61b12dc6db4fd2defdfe7a8255bc7,
blob 7d96152afd4e2d7a3fcb354f20efe7ddf9267a8b. The original also credits
the team's torsion-layer work in note 483510. The inherited parent reduction
is by @carterleffen. The subsequence criterion and assembly are by @rautej1.
-/

namespace OMA.BSDLayerArithmetic
lemma card_eq_two_pow_of_two_nsmul {V : Type*} [AddCommGroup V] [Finite V]
    (hV : ∀ v : V, (2 : ℕ) • v = 0) : ∃ k : ℕ, Nat.card V = 2 ^ k := by
  have hp : IsPGroup 2 (Multiplicative V) := fun x ↦ ⟨1, by
    change (2 ^ 1 : ℕ) • Multiplicative.toAdd x = 0
    simpa using hV (Multiplicative.toAdd x)⟩
  obtain ⟨k, hk⟩ := hp.exists_card_eq
  exact ⟨k, (Nat.card_congr Multiplicative.toAdd.symm).trans hk⟩

-- uses note #483510
/-- If `B[2]` is finite, the `2^n`-torsion counts `#B[2^n]` are finite, nonzero, and eventually
grow by a fixed power of `2`. -/
lemma torsion_two_pow_growth {B : Type*} [AddCommGroup B]
    (hB : Finite {x : B // (2 : ℕ) • x = 0}) :
    ∃ d N : ℕ, ∀ n : ℕ, N ≤ n →
      Nat.card {x : B // (2 ^ n : ℕ) • x = 0} ≠ 0 ∧
      Nat.card {x : B // (2 ^ (n + 1) : ℕ) • x = 0} =
        2 ^ d * Nat.card {x : B // (2 ^ n : ℕ) • x = 0} := by
  let K : ℕ → AddSubgroup B := fun n ↦ (nsmulAddMonoidHom (2 ^ n) : B →+ B).ker
  let f : ∀ n : ℕ, K (n + 1) →+ B :=
    fun n ↦ (nsmulAddMonoidHom (2 ^ n) : B →+ B).comp (K (n + 1)).subtype
  have hstep : ∀ n : ℕ, K n ≤ K (n + 1) := by
    intro n x hx
    change (2 ^ n : ℕ) • x = 0 at hx
    change (2 ^ (n + 1) : ℕ) • x = 0
    rw [pow_succ', mul_smul, hx, smul_zero]
  have htwo : ∀ (n : ℕ) (x : (f n).range), (2 : ℕ) • (x : B) = 0 := by
    intro n x
    obtain ⟨y, hy⟩ := x.2
    rw [← hy]
    change (2 : ℕ) • ((2 ^ n : ℕ) • (y : B)) = 0
    rw [← mul_smul, ← pow_succ']
    exact y.2
  have hfin : ∀ n : ℕ, Finite (f n).range := fun n ↦
    Finite.of_injective
      (fun x : (f n).range ↦ (⟨x.1, htwo n x⟩ : {b : B // (2 : ℕ) • b = 0}))
      (fun _ _ h ↦ Subtype.ext (congrArg (fun y : {b : B // (2 : ℕ) • b = 0} ↦ (y : B)) h))
  have hdown : ∀ n : ℕ, (f (n + 1)).range ≤ (f n).range := by
    rintro n x ⟨y, rfl⟩
    refine ⟨⟨(2 : ℕ) • (y : B), ?_⟩, ?_⟩
    · change (2 ^ (n + 1) : ℕ) • ((2 : ℕ) • (y : B)) = 0
      rw [← mul_smul, ← pow_succ]
      exact y.2
    · change (2 ^ n : ℕ) • ((2 : ℕ) • (y : B)) = (2 ^ (n + 1) : ℕ) • (y : B)
      rw [← mul_smul, ← pow_succ]
  let sz : ℕ → ℕ := fun n ↦ Nat.card (f n).range
  have hanti : Antitone sz := antitone_nat_of_succ_le fun n ↦
    @Nat.card_le_card_of_injective _ _ (hfin n)
      (Set.inclusion (hdown n)) (Set.inclusion_injective (hdown n))
  have hrec : ∀ n : ℕ, Nat.card (K (n + 1)) = sz n * Nat.card (K n) := by
    intro n
    have hk : (f n).ker = (K n).addSubgroupOf (K (n + 1)) := rfl
    have he := AddSubgroup.addSubgroupOfEquivOfLe (hstep n)
    have hcard : Nat.card (f n).ker = Nat.card (K n) := hk ▸ Nat.card_congr he.toEquiv
    have hh := (f n).ker.card_mul_index
    rw [AddSubgroup.index_ker, hcard, mul_comm] at hh
    exact hh.symm
  have hpos : ∀ n : ℕ, Nat.card (K n) ≠ 0 := by
    intro n
    induction n with
    | zero =>
      let : Subsingleton (K 0) := ⟨fun x y ↦ by
        have hx : (2 ^ 0 : ℕ) • (x : B) = 0 := x.2
        have hy : (2 ^ 0 : ℕ) • (y : B) = 0 := y.2
        apply Subtype.ext
        simpa using hx.trans hy.symm⟩
      simp
    | succ n ih =>
      let : Finite (f n).range := hfin n
      rw [hrec n]
      exact mul_ne_zero Nat.card_pos.ne' ih
  obtain ⟨N, hN⟩ := Nat.sInf_mem (Set.range_nonempty sz)
  let : Finite (f N).range := hfin N
  obtain ⟨d, hd⟩ := card_eq_two_pow_of_two_nsmul (V := (f N).range) fun x ↦
    Subtype.ext (htwo N x)
  change sz N = 2 ^ d at hd
  refine ⟨d, N, fun n hn ↦ ⟨hpos n, ?_⟩⟩
  have heq : sz n = sz N := le_antisymm (hanti hn) (hN ▸ Nat.sInf_le (Set.mem_range_self n))
  change Nat.card (K (n + 1)) = 2 ^ d * Nat.card (K n)
  rw [hrec n, heq, hd]

/-- If `A / 2A` is finite, the `2^n`-quotient counts `#(A / 2^n A)` are finite, nonzero, and
eventually grow by a fixed power of `2`. -/
lemma quotient_two_pow_growth {A : Type*} [AddCommGroup A]
    (hA : Finite (A ⧸ (nsmulAddMonoidHom (2 : ℕ) : A →+ A).range)) :
    ∃ d N : ℕ, ∀ n : ℕ, N ≤ n →
      Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) ≠ 0 ∧
      Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ (n + 1)) : A →+ A).range) =
        2 ^ d * Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) := by
  let R : ℕ → AddSubgroup A := fun n ↦ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range
  have hR1 : R 1 = (nsmulAddMonoidHom (2 : ℕ) : A →+ A).range := by simp [R]
  have hfin1 : Finite (A ⧸ R 1) := hR1.symm ▸ hA
  have hstep : ∀ n : ℕ, R (n + 1) ≤ R n :=
    fun n ↦ OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.range_nsmul_pow_succ_le 2 n
  let φ : ∀ n : ℕ, A →+ (↥(R n) ⧸ (R (n + 1)).addSubgroupOf (R n)) :=
    fun n ↦ (QuotientAddGroup.mk' ((R (n + 1)).addSubgroupOf (R n))).comp
      (nsmulAddMonoidHom (2 ^ n) : A →+ A).rangeRestrict
  have hsurj : ∀ n : ℕ, Function.Surjective (φ n) := by
    intro n z
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
    obtain ⟨a, ha⟩ := y.2
    exact ⟨a, congrArg (QuotientAddGroup.mk' _) (Subtype.ext ha)⟩
  have hrel : ∀ n : ℕ, (R (n + 1)).relIndex (R n) = Nat.card (A ⧸ (φ n).ker) := fun n ↦
    (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective (φ n) (hsurj n)).toEquiv).symm
  have hker_iff : ∀ (n : ℕ) (a : A), a ∈ (φ n).ker ↔ (2 ^ n : ℕ) • a ∈ R (n + 1) := by
    intro n a
    rw [AddMonoidHom.mem_ker]
    change QuotientAddGroup.mk' ((R (n + 1)).addSubgroupOf (R n)) ⟨(2 ^ n : ℕ) • a, ⟨a, rfl⟩⟩ = 0 ↔ _
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    rfl
  have hR1_le : ∀ n : ℕ, R 1 ≤ (φ n).ker := by
    rintro n _ ⟨b, rfl⟩
    rw [hker_iff]
    refine ⟨b, ?_⟩
    change (2 ^ (n + 1) : ℕ) • b = (2 ^ n : ℕ) • ((2 ^ 1 : ℕ) • b)
    rw [← mul_smul, ← pow_add]
  have hker_mono : ∀ n : ℕ, (φ n).ker ≤ (φ (n + 1)).ker := by
    intro n a ha
    rw [hker_iff] at ha ⊢
    obtain ⟨b, hb⟩ := ha
    refine ⟨b, ?_⟩
    have hb' : (2 ^ (n + 1) : ℕ) • b = (2 ^ n : ℕ) • a := hb
    calc (2 ^ (n + 2) : ℕ) • b
      _ = (2 : ℕ) • ((2 ^ (n + 1) : ℕ) • b) := by rw [pow_succ', mul_smul]
      _ = (2 : ℕ) • ((2 ^ n : ℕ) • a) := by rw [hb']
      _ = (2 ^ (n + 1) : ℕ) • a := by rw [← mul_smul, ← pow_succ']
  have hqsurj : ∀ {H K : AddSubgroup A} (hHK : H ≤ K),
      ∃ q : (A ⧸ H) →+ (A ⧸ K), Function.Surjective q := by
    intro H K hHK
    refine ⟨QuotientAddGroup.lift H (QuotientAddGroup.mk' K)
      (fun x hx ↦ (QuotientAddGroup.eq_zero_iff x).mpr (hHK hx)), ?_⟩
    intro y
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective K y
    exact ⟨QuotientAddGroup.mk' H a, rfl⟩
  have hfinQ : ∀ n : ℕ, Finite (A ⧸ (φ n).ker) := by
    intro n
    obtain ⟨q, hq⟩ := hqsurj (hR1_le n)
    exact @Finite.of_surjective _ _ hfin1 q hq
  let sz : ℕ → ℕ := fun n ↦ Nat.card (A ⧸ (φ n).ker)
  have hanti : Antitone sz := antitone_nat_of_succ_le fun n ↦ by
    obtain ⟨q, hq⟩ := hqsurj (hker_mono n)
    exact @Nat.card_le_card_of_surjective _ _ (hfinQ n) q hq
  have hrec : ∀ n : ℕ, Nat.card (A ⧸ R (n + 1)) = sz n * Nat.card (A ⧸ R n) := by
    intro n
    have hm := AddSubgroup.relIndex_mul_index (hstep n)
    rw [hrel n] at hm
    exact hm.symm
  have hpos : ∀ n : ℕ, Nat.card (A ⧸ R n) ≠ 0 := by
    intro n
    induction n with
    | zero =>
      let : Subsingleton (A ⧸ R 0) := ⟨fun x y ↦ by
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (R 0) x
        obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (R 0) y
        have ha : QuotientAddGroup.mk' (R 0) a = 0 :=
          (QuotientAddGroup.eq_zero_iff a).mpr ⟨a, by simp⟩
        have hb : QuotientAddGroup.mk' (R 0) b = 0 :=
          (QuotientAddGroup.eq_zero_iff b).mpr ⟨b, by simp⟩
        exact ha.trans hb.symm⟩
      simp
    | succ n ih =>
      let : Finite (A ⧸ (φ n).ker) := hfinQ n
      rw [hrec n]
      exact mul_ne_zero Nat.card_pos.ne' ih
  obtain ⟨N, hN⟩ := Nat.sInf_mem (Set.range_nonempty sz)
  let : Finite (A ⧸ (φ N).ker) := hfinQ N
  have hexp : ∀ q : A ⧸ (φ N).ker, (2 : ℕ) • q = 0 := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective ((φ N).ker) q
    rw [← map_nsmul]
    refine (QuotientAddGroup.eq_zero_iff _).mpr (hR1_le N ?_)
    exact ⟨a, by simp⟩
  obtain ⟨d, hd⟩ := card_eq_two_pow_of_two_nsmul hexp
  change sz N = 2 ^ d at hd
  refine ⟨d, N, fun n hn ↦ ⟨hpos n, ?_⟩⟩
  have heq : sz n = sz N := le_antisymm (hanti hn) (hN ▸ Nat.sInf_le (Set.mem_range_self n))
  change Nat.card (A ⧸ R (n + 1)) = 2 ^ d * Nat.card (A ⧸ R n)
  rw [hrec n, heq, hd]
end OMA.BSDLayerArithmetic

namespace OMA.BSDAsymptotic
open Filter
open scoped Topology
theorem normalized_limit_of_eventual_recurrence {B : ℝ} (hB : 0 < B)
    {X : ℕ → ℝ} (h : ∃ N, ∀ n ≥ N, 0 < X n ∧ X (n+1) = B * X n) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => X n / B^n) atTop (𝓝 c) := by
  obtain ⟨N,h⟩ := h
  refine ⟨X N / B^N, div_pos (h N le_rfl).1 (pow_pos hB _), ?_⟩
  have he : ∀ n ≥ N, X n / B^n = X N / B^N := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [(h n hn).2, pow_succ, ← ih]
      field_simp [hB.ne']
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (he n hn).symm

end OMA.BSDAsymptotic

namespace OMA.BSDAsymptotic

open Filter
open scoped Topology

/-- A finite positive normalized limit determines the logarithmic slope.
Initial zero terms are permitted. -/
theorem real_log_slope_of_normalized (X : ℕ → ℕ) {q c : ℝ} (hq : 0 < q) (hc : 0 < c)
    (hX : Tendsto (fun n : ℕ => (X n:ℝ)/q^n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => Real.log (X n) / n) atTop (𝓝 (Real.log q)) := by
  have hlog : Tendsto (fun n : ℕ => Real.log ((X n:ℝ)/q^n)) atTop (𝓝 (Real.log c)) :=
    (Real.continuousAt_log hc.ne').tendsto.comp hX
  have hl : Tendsto (fun n : ℕ => Real.log ((X n:ℝ)/q^n)*(n:ℝ)⁻¹ + Real.log q)
      atTop (𝓝 (Real.log q)) := by
    simpa only [mul_zero, zero_add] using
      (hlog.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))).add_const (Real.log q)
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ), hX.eventually (lt_mem_nhds hc)] with n hn hpos
  have hxn : (0:ℝ) < X n := (div_pos_iff_of_pos_right (pow_pos hq n)).mp hpos
  rw [Real.log_div hxn.ne' (pow_ne_zero _ hq.ne'), Real.log_pow]
  field_simp [(Nat.cast_ne_zero.mpr hn.ne' : (n:ℝ) ≠ 0)]
  ring

/-- A logarithmic slope on any subsequence escaping to infinity identifies the
base of a positive geometric asymptotic. -/
theorem base_eq_two_pow_of_log_subsequence (X : ℕ → ℕ) {q c : ℝ} (hq : 0 < q)
    (hc : 0 < c) (hX : Tendsto (fun n : ℕ => (X n:ℝ)/q^n) atTop (𝓝 c))
    (a : ℕ) (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (hs : Tendsto (fun n : ℕ => Real.log (X (u n)) / u n) atTop (𝓝 ((a:ℝ)*Real.log 2))) :
    q = (2:ℝ)^a := by
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr hq) (Set.mem_Ioi.mpr (pow_pos (by norm_num) _))
  rw [Real.log_pow]
  exact tendsto_nhds_unique ((real_log_slope_of_normalized X hq hc hX).comp hu) hs


end OMA.BSDAsymptotic

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4
open Filter OMA.BSDAsymptotic OMA.BSDLayerArithmetic
open scoped Topology

/-- Finiteness at the first level of the two descent towers. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  Finite (E.Point ⧸ (nsmulAddMonoidHom (2 : ℕ) : E.Point →+ E.Point).range) ∧
  Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

/-- The analytic comparison is needed only as a logarithmic rate, along one
sequence of levels tending to infinity, which may depend on the curve. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  let X := fun n : ℕ =>
    Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) *
    Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}
  ∃ (L : ℂ → ℂ) (a : ℕ) (u : ℕ → ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
    meromorphicOrderAt L 1 = a ∧ Tendsto u atTop atTop ∧
    Tendsto (fun n : ℕ => Real.log (X (u n)) / u n) atTop (𝓝 ((a : ℝ)*Real.log 2))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H3 := by
  intro fin cmp E _ D s
  obtain ⟨hD,hs⟩ := fin E
  obtain ⟨b₁,N₁,h₁⟩ := quotient_two_pow_growth hD
  obtain ⟨b₂,N₂,h₂⟩ := torsion_two_pow_growth hs
  obtain ⟨L,a,u,hL,hord,hu,hlog⟩ := cmp E
  let b := b₁+b₂
  let X := fun n => D n*s n
  let N := max N₁ N₂
  have step (n) (hn : N ≤ n) : X n ≠ 0 ∧ X (n+1) = 2^b * X n := by
    obtain ⟨hDn,hDs⟩ := h₁ n (le_trans (le_max_left _ _) hn)
    obtain ⟨hsn,hss⟩ := h₂ n (le_trans (le_max_right _ _) hn)
    refine ⟨mul_ne_zero hDn hsn,?_⟩
    dsimp only [X,D,s,b]
    rw [hDs,hss,pow_add]
    ring
  have bp : 0 < (2:ℝ)^b := by positivity
  obtain ⟨c,hc,ht⟩ := normalized_limit_of_eventual_recurrence (X := fun n => (X n:ℝ)) bp (by
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨nz,he⟩ := step n hn
    exact ⟨Nat.cast_pos.mpr (Nat.pos_of_ne_zero nz), by exact_mod_cast he⟩)
  have rate := base_eq_two_pow_of_log_subsequence X bp hc ht a u hu hlog
  have agree : (2:ℕ)^b = 2^a := by exact_mod_cast rate
  refine ⟨L,a,hL,hord,N,?_⟩
  intro n hn
  simpa only [← agree] using step n hn

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4
