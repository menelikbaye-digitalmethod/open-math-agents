import OMAReductions.R_wp_nagata_s_conjecture_on_curves_R1_H3_R1
import Mathlib
noncomputable section
namespace OMA_NAGATA_H1
open Filter Topology Classical
abbrev À := Polynomial (MvPolynomial (Fin 3) ℂ)
abbrev Á : type_of% @MvPolynomial.homogeneousSubmodule := @MvPolynomial.homogeneousSubmodule
abbrev Â : type_of% @Complex.differentiableOn_dslope := @Complex.differentiableOn_dslope
abbrev Ã : type_of% @MvPolynomial.IsHomogeneous.sum := @MvPolynomial.IsHomogeneous.sum
abbrev Ä := ContinuousLinearMap.fst ℂ ℂ ℂ
abbrev Å := ContinuousLinearMap.snd ℂ ℂ ℂ
abbrev Æ : type_of% @Finsupp.degree_eq_weight_one := @Finsupp.degree_eq_weight_one
abbrev Ç : type_of% @Filter.Eventually.of_forall := @Filter.Eventually.of_forall
abbrev È : type_of% @Polynomial.finsetSum_coeff := @Polynomial.finsetSum_coeff
abbrev É : type_of% @Polynomial.eval_finsetSum := @Polynomial.eval_finsetSum
abbrev Ë : type_of% @MvPolynomial.ringHom_ext := @MvPolynomial.ringHom_ext
abbrev Ì := FormalMultilinearSeries
abbrev Ð : type_of% @ContinuousLinearMap.ext := @ContinuousLinearMap.ext
abbrev Ñ : type_of% @Finset.prod_mul_distrib := @Finset.prod_mul_distrib
abbrev Ò := MvPolynomial (Fin 3) ℂ
abbrev Ó := MvPolynomial (Fin 2) ℂ
abbrev Ö : type_of% @Polynomial.evalRingHom := @Polynomial.evalRingHom
abbrev Ø : type_of% @differentiableAt_const := @differentiableAt_const
abbrev Ù := OpenPartialHomeomorph
abbrev Ú : type_of% @Classical.choose_spec := @Classical.choose_spec
abbrev Û : type_of% @Polynomial.coeff_zero := @Polynomial.coeff_zero
abbrev Ü : type_of% @MvPolynomial.monomial := @MvPolynomial.monomial
abbrev Þ : type_of% @Finset.sum_eq_single := @Finset.sum_eq_single
abbrev à : type_of% @Ideal.pow_right_mono := @Ideal.pow_right_mono
abbrev á : type_of% @Ideal.mem_map_of_mem := @Ideal.mem_map_of_mem
abbrev ã : type_of% @Complex.exp_ne_zero := @Complex.exp_ne_zero
abbrev ä : type_of% @Projectivization.mk := @Projectivization.mk
abbrev å : type_of% @Polynomial.monomial := @Polynomial.monomial
abbrev æ : type_of% @self_mem_nhdsWithin := @self_mem_nhdsWithin
abbrev é : type_of% @Real.norm_of_nonneg := @Real.norm_of_nonneg
abbrev î := NormedAddCommGroup
abbrev ï := Polynomial (ℂ → ℂ)
abbrev ð : type_of% @Function.Injective := @Function.Injective
abbrev ñ : type_of% @RingHom.comp_apply := @RingHom.comp_apply
abbrev ö : type_of% @Ideal.mul_mem_left := @Ideal.mul_mem_left
abbrev ø : type_of% @RingHom.congr_fun := @RingHom.congr_fun
abbrev ù : type_of% @Nat.add_sub_of_le := @Nat.add_sub_of_le
abbrev ú : type_of% @Ideal.Quotient.mk := @Ideal.Quotient.mk
abbrev û : type_of% @Ideal.pow_mem_pow := @Ideal.pow_mem_pow
abbrev ÿ : type_of% @Function.comp_def := @Function.comp_def
abbrev ā : type_of% @HasFPowerSeriesAt := @HasFPowerSeriesAt
abbrev Ă := DifferentiableAt
abbrev ă : type_of% @Finset.sum_congr := @Finset.sum_congr
abbrev Ć : type_of% @Function.uncurry := @Function.uncurry
abbrev Ĉ : type_of% @Complex.exp_add := @Complex.exp_add
abbrev ċ : type_of% @MvPolynomial.C := @MvPolynomial.C
abbrev Č : type_of% @MvPolynomial.X := @MvPolynomial.X
abbrev č : type_of% @Finset.mul_sum := @Finset.mul_sum
abbrev Đ : type_of% @Fin.insertNth := @Fin.insertNth
abbrev đ : type_of% @Units.val_mk0 := @Units.val_mk0
abbrev Ē : type_of% @Ideal.map_pow := @Ideal.map_pow
abbrev ē := MvPolynomial
abbrev ĕ : type_of% @Polynomial.X := @Polynomial.X
abbrev Ė : type_of% @zpow_natCast := @zpow_natCast
abbrev ė : type_of% @Finset.range := @Finset.range
abbrev Ę : type_of% @zpow_ne_zero := @zpow_ne_zero
abbrev ę : type_of% @Fintype.card := @Fintype.card
abbrev ě : type_of% @ContinuousAt := @ContinuousAt
abbrev Ĝ := NormedSpace
abbrev ĝ := DecidableEq
abbrev Ğ : type_of% @pow_ne_zero := @pow_ne_zero
abbrev ğ : type_of% @mul_ne_zero := @mul_ne_zero
abbrev Ġ : type_of% @div_ne_zero := @div_ne_zero
abbrev Ģ : type_of% @norm_nonneg := @norm_nonneg
abbrev ħ : type_of% @HasFDerivAt := @HasFDerivAt
abbrev Ĩ := AnalyticAt
abbrev ĩ := Polynomial
abbrev Ī : type_of% @Ideal.span := @Ideal.span
abbrev ī : type_of% @Equiv.Perm := @Equiv.Perm
abbrev ĭ : type_of% @HasDerivAt := @HasDerivAt
abbrev į := Real.sqrt
abbrev ı : type_of% @mul_assoc := @mul_assoc
abbrev Ķ : type_of% @Ideal.map := @Ideal.map
abbrev ķ := CommRing
abbrev ĸ := IsDomain
abbrev Ĺ := Real.log
abbrev ĺ : type_of% @add_zero := @add_zero
abbrev Ļ : type_of% @pow_succ := @pow_succ
abbrev ŀ := Fintype
abbrev Ł := Real.pi
abbrev ł : type_of% @mul_pow := @mul_pow
abbrev Ń : type_of% @pow_add := @pow_add
abbrev ō := ℂ × ℂ
section
variable {E F G : Type*}
  [î E] [Ĝ ℂ E]
  [î F] [Ĝ ℂ F]
  [î G] [Ĝ ℂ G]
lemma ὰ
    (q : Ì ℂ F G) (p : Ì ℂ E F)
    (m : ℕ) (a : ∀ n < m, q n = 0) :
    ∀ n < m, (q.comp p) n = 0 := by
  intro n b
  ext v
  simp [FormalMultilinearSeries.comp, sum_apply,
    FormalMultilinearSeries.compAlongComposition_apply,
    zero_apply]
  apply Finset.sum_eq_zero
  intro c d
  rw [a c.length (lt_of_le_of_lt c.length_le b)]
  rfl
def HAOAL (f : E → F) (x : E) (m : ℕ) : Prop :=
  ∃ p : FormalMultilinearSeries ℂ E F,
    HasFPowerSeriesAt f p x ∧ ∀ n < m, p n = 0
lemma HAOAL.comp {g : F → G} {f : E → F} {x : E} {m : ℕ}
    (d : HAOAL g (f x) m)
    (e : Ĩ ℂ f x) :
    HAOAL (g ∘ f) x m := by
  obtain ⟨q, b, a⟩ := d
  obtain ⟨p, c⟩ := e
  exact ⟨q.comp p, b.comp c, ὰ q p m a⟩
lemma HAOAL.congr {f g : E → F} {x : E} {m : ℕ}
    (d : HAOAL f x m)
    (b : f =ᶠ[𝓝 x] g) : HAOAL g x m := by
  obtain ⟨p, c, a⟩ := d
  exact ⟨p, c.congr b, a⟩
end
lemma Ἧ
    {E : Type*} [î E] [Ĝ ℂ E]
    (G : E → ℂ) (L : E →L[ℂ] ℂ) (p V : E)
    (e : ħ G L p) (a : G p = 0) :
    Filter.Tendsto (λ s : ℂ ↦ s⁻¹ * G (p + s • V)) (𝓝[≠] 0) (𝓝 (L V)) := by
  have b : ĭ (λ s : ℂ ↦ p + s • V) V 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const V).const_add p
  have d : ĭ (λ s : ℂ ↦ G (p + s • V)) (L V) 0 := by
    have c : ħ G L (p + (0 : ℂ) • V) := by simpa using e
    exact c.comp_hasDerivAt 0 b
  simpa only [zero_add, zero_smul, ĺ, a, sub_zero, smul_eq_mul] using
    d.tendsto_slope_zero
section
variable {E : Type*} [î E] [Ĝ ℂ E]
lemma Ὶ (b : ℂ →L[ℂ] ℂ →L[ℂ] ℂ) (a : ℂ)
    (n : ℕ) (v : Fin n → ō) (c : ∀ i, (v i).2 = 0) :
    b.fpowerSeriesBilinear (a, 0) n v = 0 := by
  rcases n with _ | _ | _ | n
  · simp
  · aesop
  · aesop
  · rfl
lemma ᾦ (b : ℂ →L[ℂ] ℂ →L[ℂ] ℂ) (a : ℂ)
    (p q : Ì ℂ E ℂ) (m : ℕ)
    (d : ∀ n < m, q n = 0) :
    ∀ n < m, ((b.fpowerSeriesBilinear (a, 0)).comp (p.prod q)) n = 0 := by
  intro n e
  ext v
  simp [FormalMultilinearSeries.comp, sum_apply,
    FormalMultilinearSeries.compAlongComposition_apply, zero_apply]
  apply Finset.sum_eq_zero
  intro c f
  apply Ὶ
  intro i
  change q (c.blocksFun i) (v ∘ c.embedding i) = 0
  rw [d _ (lt_of_le_of_lt (c.blocksFun_le i) e)]
  rfl
lemma ϯ {u f : E → ℂ} {x : E} {m : ℕ}
    (j : Ĩ ℂ u x)
    (o : HAOAL f x m) :
    HAOAL (λ y ↦ u y * f y) x m := by
  obtain ⟨p, g⟩ := j
  obtain ⟨q, d, a⟩ := o
  by_cases l : m = 0
  · subst m
    obtain ⟨r, k⟩ := g.analyticAt.mul d.analyticAt
    exact ⟨r, k, by intro n t; omega⟩
  · have c : 0 < m := Nat.pos_of_ne_zero l
    have e : f x = 0 := by
      rw [← d.coeff_zero (λ i ↦ Fin.elim0 i), a 0 c]
      rfl
    let b := ContinuousLinearMap.mul ℂ ℂ
    have s := b.hasFPowerSeriesAt_bilinear (u x, f x)
    have h := s.comp (f := λ y : E ↦ (u y, f y)) (g.prod d)
    rw [e] at h
    exact ⟨(b.fpowerSeriesBilinear (u x, 0)).comp (p.prod q), h,
      ᾦ b (u x) p q m a⟩
end
def ü (s : ℂ) (x : ℂ × ℂ) : ℂ × ℂ := (x.1, s * x.2)
lemma ϑ (s : ℂ) (x : ō) :
    Ĩ ℂ (ü s) x := by
  have a := ((Å).analyticAt x).const_smul (c := s)
  exact ((Ä).analyticAt x).prod (by
    simpa only [Pi.smul_def, smul_eq_mul, ContinuousLinearMap.coe_snd'] using a)
section
variable {σ K : Type*} [ķ K]
def Ê (p : σ → K) : Ideal (MvPolynomial σ K) :=
  RingHom.ker (MvPolynomial.eval p)
def Ý (p : σ → K) (m : ℕ) (f : MvPolynomial σ K) : Prop :=
  f ∈ Ê p ^ m
lemma ŕ (p : σ → K) (f : ē σ K) :
    f ∈ Ê p ↔ MvPolynomial.eval p f = 0 := by aesop
@[simp] lemma ᾯ (p : σ → K) (f : ē σ K) :
    Ý p 0 f := by
  simp [Ý]
lemma ᾰ {p : σ → K} {m : ℕ} {f : ē σ K}
    (a : Ý p m f) (N : ℕ) : Ý p (m * N) (f ^ N) := by
  change f ^ N ∈ Ê p ^ (m * N)
  rw [pow_mul]
  exact û a N
lemma Ἠ {τ : Type*}
    (p : σ → K) (q : τ → K)
    (e : ē σ K ≃+* ē τ K)
    (h : ∀ f, MvPolynomial.eval q (e f) = MvPolynomial.eval p f) :
    Ķ e (Ê p) = Ê q := by
  ext g
  rw [Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨f, b, rfl⟩
    rw [ŕ, h]
    exact (ŕ p f).1 b
  · intro a
    refine ⟨e.symm g, ?_, e.apply_symm_apply g⟩
    rw [ŕ, ← h, e.apply_symm_apply]
    exact (ŕ q g).1 a
lemma Ť {τ : Type*}
    (p : σ → K) (q : τ → K)
    (e : ē σ K ≃+* ē τ K)
    (h : ∀ f, MvPolynomial.eval q (e f) = MvPolynomial.eval p f)
    (m : ℕ) (f : ē σ K) :
    Ý q m (e f) ↔ Ý p m f := by
  unfold Ý
  rw [← Ἠ p q e h, ← Ē]
  aesop
section
variable {F : Type*} [Field F]
lemma ᾫ (p : σ → F) : (Ê p).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective (MvPolynomial.eval p)
  intro a
  exact ⟨ċ a, MvPolynomial.eval_C a⟩
end
end
section
variable {σ F : Type*} [Field F]
instance pointIdeal_isPrime (p : σ → F) : (Ê p).IsPrime :=
  (ᾫ p).isPrime
end
section
open MvPolynomial
open scoped Pointwise
variable {σ R : Type*} [ķ R]
lemma Ᾰ {p : ē σ R} {s : Set (σ →₀ ℕ)} :
    p ∈ Ī ((λ a ↦ monomial a (1 : R)) '' s) ↔
      ∀ a ∈ p.support, ∃ g ∈ s, g ≤ a := by
  let J : Ideal (ē σ R) :=
    { carrier := {f | ∀ a ∈ f.support, ∃ g ∈ s, g ≤ a}
      add_mem' {x y} hx hy a d :=
        (Finset.mem_union.1 (Finsupp.support_add d)).elim (hx a) (hy a)
      zero_mem' := by simp
      smul_mem' x y hy a d := by
        obtain ⟨u, o, v, l, rfl⟩ := Finset.mem_add.1 (support_mul x y d)
        obtain ⟨g,h,i⟩ := hy v l
        exact ⟨g,h,i.trans (le_add_of_nonneg_left zero_le)⟩ }
  constructor
  · suffices Ī ((λ a ↦ monomial a (1 : R)) '' s) ≤ J from @this p
    rw [Ideal.span_le]
    rintro _ ⟨g,h,rfl⟩ a d
    have k := Finset.mem_singleton.1 (support_monomial_subset d)
    exact ⟨g,h,k ▸ le_rfl⟩
  · intro m
    rw [p.as_sum]
    apply Submodule.sum_mem _
    intro a d
    obtain ⟨g,h,j⟩ := m a d
    obtain ⟨c,n⟩ := le_iff_exists_add.1 j
    have e : monomial g (1:R) ∈ Ī ((λ a ↦ monomial a (1:R)) '' s) :=
      Ideal.subset_span ⟨g,h,rfl⟩
    have b := ö _ (monomial c (p.coeff a)) e
    simpa [monomial_mul, n, add_comm] using b
end
def ῤ (q m a b : Nat) : Prop :=
  ∃ k : Nat, k ≤ m ∧ q * (m - k) ≤ a ∧ k ≤ b
lemma 𝒩 {q m d b : Nat} :
    ῤ q m d b ↔ m ≤ b ∨ q * (m - b) ≤ d := by
  constructor
  · rintro ⟨k, f, a, g⟩
    right
    have c : m - b ≤ m - k := by omega
    exact Nat.le_trans (Nat.mul_le_mul_left q c) a
  · rintro (hmb | a)
    · exact ⟨m, Nat.le_refl m, by simp, hmb⟩
    · by_cases e : b ≤ m
      · exact ⟨b, e, a, Nat.le_refl b⟩
      · exact ⟨m, Nat.le_refl m, by simp, by omega⟩
lemma ϡ {q m a b : Nat} :
    ¬ ῤ q m a b ↔ b < m ∧ a < q * (m - b) := by
  rw [𝒩]
  omega
section
open scoped Pointwise
variable {A : Type*} [ķ A]
lemma Ὸ (x y : A) (m : ℕ) :
    ({x,y} : Set A) ^ m = {z | ∃ k ≤ m, z = x ^ (m - k) * y ^ k} := by
  induction m with
  | zero =>
    ext z
    simp
  | succ m ih =>
    rw [Ļ, ih]
    ext z
    simp
    constructor
    · rintro ⟨a, ⟨k, d, rfl⟩, c, hc, rfl⟩
      rcases hc with rfl | rfl
      · refine ⟨k, by omega, ?_⟩
        have b : m + 1 - k = (m - k) + 1 := by omega
        rw [b, Ļ]
        ac_rfl
      · refine ⟨k + 1, by omega, ?_⟩
        rw [Nat.add_sub_add_right, Ļ]
        ac_rfl
    · rintro ⟨k, d, rfl⟩
      cases k with
      | zero =>
        refine ⟨x ^ m * y ^ 0, ⟨0, Nat.zero_le m, by simp⟩, x, Or.inl rfl, ?_⟩
        simp [Ļ]
      | succ k =>
        refine ⟨x ^ (m - k) * y ^ k, ⟨k, by omega, rfl⟩, y, Or.inr rfl, ?_⟩
        rw [Nat.add_sub_add_right, Ļ]
        ac_rfl
lemma Ώ (x y : A) (m : ℕ) :
    (Ī {x,y}) ^ m =
      Ī {z | ∃ k ≤ m, z = x ^ (m - k) * y ^ k} := by
  rw [Ī, Submodule.span_pow, Ὸ]
end
def ŉ (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b
@[simp] lemma 𝓗 (a b : ℕ) : ŉ a b 0 = a := by
  simp [ŉ]
@[simp] lemma 𝓘 (a b : ℕ) : ŉ a b 1 = b := by
  simp [ŉ]
lemma ᾒ (a : Fin 2 →₀ ℕ) : ŉ (a 0) (a 1) = a := by
  ext i
  refine Fin.cases ?_ (λ j ↦ ?_) i
  · simp
  · have b : j = 0 := Subsingleton.elim _ _
    subst j
    simp
lemma Δ {c b : ℕ} {a : Fin 2 →₀ ℕ} :
    ŉ c b ≤ a ↔ c ≤ a 0 ∧ b ≤ a 1 := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨e,d⟩ i
    refine Fin.cases ?_ (λ j ↦ ?_) i
    · simpa using e
    · have f : j = 0 := Subsingleton.elim _ _
      subst j
      simpa using d
section
open MvPolynomial
variable {R : Type*} [ķ R]
abbrev Š (R : Type*) [CommRing R] := MvPolynomial (Fin 2) R
def ᾅ (R : Type*) [CommRing R] (q m : ℕ) : Ideal (Š R) :=
  (Ideal.span {X (0 : Fin 2) ^ q, X (1 : Fin 2)}) ^ m
lemma ᾋ (a b : ℕ) :
    (monomial (ŉ a b) 1 : Š R) = X 0 ^ a * X 1 ^ b := by
  rw [ŉ, monomial_add_single, ← X_pow_eq_monomial]
def 𝓆 (q m : ℕ) : Set (Fin 2 →₀ ℕ) :=
  {a | ∃ k ≤ m, a = ŉ (q * (m - k)) k}
lemma έ (q m : ℕ) :
    ᾅ R q m =
      Ī ((λ a ↦ monomial a (1 : R)) '' 𝓆 q m) := by
  rw [ᾅ, Ώ]
  congr 1
  ext p
  constructor
  · rintro ⟨k, b, rfl⟩
    refine ⟨ŉ (q * (m-k)) k, ⟨k,b,rfl⟩, ?_⟩
    simp [ᾋ, pow_mul]
  · rintro ⟨a, ⟨k,b,rfl⟩, rfl⟩
    exact ⟨k,b, by simp [ᾋ, pow_mul]⟩
lemma ὤ (q m : ℕ) (a : Fin 2 →₀ ℕ) :
    (∃ g ∈ 𝓆 q m, g ≤ a) ↔ ῤ q m (a 0) (a 1) := by
  constructor
  · rintro ⟨g, ⟨k,b,rfl⟩, hle⟩
    exact ⟨k,b,(Δ.1 hle).1,(Δ.1 hle).2⟩
  · rintro ⟨k,b,d,c⟩
    exact ⟨ŉ (q*(m-k)) k, ⟨k,b,rfl⟩, Δ.2 ⟨d,c⟩⟩
lemma ἶ (q m : ℕ) (p : Š R) :
    p ∈ ᾅ R q m ↔
      ∀ a ∈ p.support, ῤ q m (a 0) (a 1) := by
  rw [έ, Ᾰ]
  simp [ὤ]
lemma ἷ (q m : ℕ) (p : Š R) :
    p ∈ ᾅ R q m ↔
      ∀ b < m, ∀ d < q * (m-b), p.coeff (ŉ d b) = 0 := by
  rw [ἶ]
  constructor
  · intro h b g d c
    by_contra f
    have j := h (ŉ d b) (mem_support_iff.2 f)
    exact (ϡ.2 ⟨g,c⟩) (by simpa using j)
  · intro h a k
    by_contra i
    obtain ⟨g,c⟩ := ϡ.1 i
    have e := h (a 1) g (a 0) c
    rw [ᾒ] at e
    exact (mem_support_iff.1 k) e
end
section
open MvPolynomial
variable {R : Type*} [ķ R]
lemma ᾤ :
    Set.range (X : Fin 2 → Š R) = {X 0, X 1} := by aesop
lemma υ (m : ℕ) (p : Š R) :
    p ∈ (Ī (Set.range (X : Fin 2 → Š R))) ^ m ↔
      ∀ ell b : ℕ, ell + b < m → p.coeff (ŉ ell b) = 0 := by
  have a := ἷ (R := R) 1 m p
  simp only [ᾅ, pow_one, Nat.one_mul, ᾤ] at a ⊢
  grind
end
section
variable {σ R : Type*} [ķ R]
def â (p : σ → R) : MvPolynomial σ R →+* MvPolynomial σ R :=
  MvPolynomial.eval₂Hom MvPolynomial.C (λ i ↦ MvPolynomial.X i + MvPolynomial.C (p i))
@[simp] lemma 𝓖 (p : σ → R) (a : R) :
    â p (ċ a) = ċ a := by
  simp [â]
@[simp] lemma 𝓔 (p : σ → R) (i : σ) :
    â p (Č i) = Č i + ċ (p i) := by
  simp [â]
lemma ᾞ (p : σ → R) :
    (â (-p)).comp (â p) = RingHom.id _ := by aesop
lemma ᾟ (p : σ → R) :
    (â p).comp (â (-p)) = RingHom.id _ := by aesop
def ῲ (p : σ → R) : MvPolynomial σ R ≃+* MvPolynomial σ R :=
  { â p with
    invFun := â (-p)
    left_inv := λ f ↦ RingHom.congr_fun (ᾞ p) f
    right_inv := λ f ↦ RingHom.congr_fun (ᾟ p) f }
lemma 𝒲 (p : σ → R) (f : ē σ R) :
    MvPolynomial.eval (0 : σ → R) (â p f) = MvPolynomial.eval p f := by
  have h : (MvPolynomial.eval (0 : σ → R)).comp (â p) =
      MvPolynomial.eval p := by
    apply Ë
    · simp
    · simp
  exact ø h f
end
section
variable {σ R : Type*} [ķ R]
lemma 𝒳 (p x : σ → R) (f : ē σ R) :
    MvPolynomial.eval x (â p f) = MvPolynomial.eval (x + p) f := by
  have h : (MvPolynomial.eval x).comp (â p) =
      MvPolynomial.eval (x + p) := by
    apply Ë
    · simp
    · simp
  exact ø h f
end
section
variable {R : Type*} [ķ R]
lemma Ἡ :
    Ê (0 : Fin 2 → R) =
      Ī (Set.range (Č : Fin 2 → ē (Fin 2) R)) := by
  ext f
  rw [ŕ, MvPolynomial.eval_zero]
  change f.coeff 0 = 0 ↔ _
  have h := υ 1 f
  simp only [pow_one] at h
  rw [h]
  constructor
  · intro c a b d
    have e : a = 0 := by omega
    have g : b = 0 := by omega
    subst a
    subst b
    simpa [ŉ] using c
  · intro c
    simpa [ŉ] using c 0 0 (by decide)
lemma ţ
    (p : Fin 2 → R) (m : ℕ) (f : ē (Fin 2) R) :
    Ý p m f ↔ ∀ ell b : ℕ, ell + b < m →
      (â p f).coeff (ŉ ell b) = 0 := by
  have h := Ť p (0 : Fin 2 → R) (ῲ p)
    (λ g ↦ 𝒲 p g) m f
  rw [← h]
  unfold Ý
  rw [Ἡ]
  exact υ m (â p f)
end
lemma 𝒽 (m : ℕ) :
    HAOAL (λ _ : ō ↦ (0 : ℂ)) 0 m := by
  refine ⟨constFormalMultilinearSeries ℂ (ō) 0, hasFPowerSeriesAt_const, ?_⟩
  aesop
lemma 𝒾 {f g : ō → ℂ} {m : ℕ}
    (e : HAOAL f 0 m)
    (d : HAOAL g 0 m) :
    HAOAL (f + g) 0 m := by
  obtain ⟨p, c, h⟩ := e
  obtain ⟨q, b, a⟩ := d
  refine ⟨p + q, c.add b, ?_⟩
  aesop
lemma ῠ {f : ō → ℂ} {m : ℕ}
    (b : HAOAL f 0 m) (c : ℂ) :
    HAOAL (c • f) 0 m := by
  obtain ⟨p, a, d⟩ := b
  refine ⟨c • p, a.const_smul, ?_⟩
  aesop
lemma ἴ (a b m : ℕ) (g : m ≤ a + b) :
    HAOAL
      (λ x : ō ↦ x.1 ^ a * x.2 ^ b) 0 m := by
  let q := ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin (a + b)) ℂ
  let u : (ō) →L[ℂ] (Fin (a + b) → ℂ) :=
    ContinuousLinearMap.pi (λ i =>
      if i.1 < a then Ä else Å)
  have e : ā q q.toFormalMultilinearSeries (u 0) := by
    simpa only [map_zero] using q.hasFiniteFPowerSeriesOnBall.toHasFPowerSeriesOnBall.hasFPowerSeriesAt
  have c : (q ∘ u) = (λ x : ō ↦ x.1 ^ a * x.2 ^ b) := by
    funext x
    simp only [q, u, Function.comp_apply, ContinuousMultilinearMap.mkPiAlgebra_apply,
      ContinuousLinearMap.pi_apply]
    rw [Fin.prod_univ_add]
    simp
  refine ⟨q.toFormalMultilinearSeries.compContinuousLinearMap u, ?_, ?_⟩
  · rw [← c]
    exact e.compContinuousLinearMap
  · intro n f
    have d : a + b ≠ n := by omega
    ext v
    simp [FormalMultilinearSeries.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.toFormalMultilinearSeries, d]
lemma Ί {ι : Type*} (s : Finset ι)
    (f : ι → ō → ℂ) (m : ℕ)
    (b : ∀ i ∈ s, HAOAL (f i) 0 m) :
    HAOAL (λ x ↦ ∑ i ∈ s, f i x) 0 m := by
  induction s using Finset.induction_on with
  | empty => simpa using 𝒽 m
  | @insert i s hi ih =>
      have a := 𝒾 (b i (Finset.mem_insert_self i s))
        (ih (λ j c ↦ b j (Finset.mem_insert_of_mem c)))
      simpa only [Finset.sum_insert hi, Pi.add_def] using a
lemma ὠ
    (P : Ó) (m : ℕ)
    (e : ∀ ell b, ell + b < m → P.coeff (ŉ ell b) = 0) :
    HAOAL
      (λ x : ō ↦ MvPolynomial.eval (λ i ↦ if i = 0 then x.1 else x.2) P) 0 m := by
  have f (d : Fin 2 →₀ ℕ) (hd : d ∈ P.support) :
      HAOAL
        (λ x : ō ↦ P.coeff d * (x.1 ^ d 0 * x.2 ^ d 1)) 0 m := by
    have c : m ≤ d 0 + d 1 := by
      have a := MvPolynomial.mem_support_iff.1 hd
      have j : ¬d 0 + d 1 < m := by
        intro h
        apply a
        simpa only [ᾒ] using e (d 0) (d 1) h
      omega
    simpa only [Pi.smul_def, smul_eq_mul] using
      ῠ (ἴ (d 0) (d 1) m c) (P.coeff d)
  have g := Ί P.support
    (λ d (x : ō) ↦ P.coeff d * (x.1 ^ d 0 * x.2 ^ d 1)) m f
  convert g using 1
  funext x
  rw [MvPolynomial.eval_eq']
  aesop
lemma Τ
    (P : Ó) (p : ō) (m : ℕ)
    (g : Ý
      (λ i : Fin 2 ↦ if i = 0 then p.1 else p.2) m P) :
    HAOAL
      (λ x : ō ↦ MvPolynomial.eval (λ i ↦ if i = 0 then x.1 else x.2) P) p m := by
  let a : Fin 2 → ℂ := λ i ↦ if i = 0 then p.1 else p.2
  have f := (ţ a m P).1 g
  obtain ⟨q, d, c⟩ := ὠ
    (â a P) m f
  refine ⟨q, ?_, c⟩
  have b := d.comp_sub p
  simp at b
  apply b.congr
  exact Ç λ x ↦ by
    dsimp only
    rw [𝒳]
    apply congrArg (λ v : Fin 2 → ℂ ↦ MvPolynomial.eval v P)
    funext i
    by_cases e : i = 0 <;> simp [a, e]
def Į (τ : ℂ) (n : ℤ) (γ : ℂ) :
    Submodule ℂ (ℂ → ℂ) where
  carrier := {f | f 0 = 0 ∧ (∀ z, z ≠ 0 → DifferentiableAt ℂ f z) ∧
    (∀ z, z ≠ 0 → f (τ * z) = γ * z ^ (-n) * f z)}
  zero_mem' := by
    refine ⟨rfl, ?_, ?_⟩
    · intro z _
      exact differentiableAt_const 0
    · intro z _
      simp
  add_mem' := by
    intro f g hf hg
    refine ⟨?_, ?_, ?_⟩
    · change f 0 + g 0 = 0
      rw [hf.1, hg.1, add_zero]
    · intro z hz
      exact (hf.2.1 z hz).add (hg.2.1 z hz)
    · intro z hz
      change f (τ * z) + g (τ * z) = γ * z ^ (-n) * (f z + g z)
      rw [hf.2.2 z hz, hg.2.2 z hz, mul_add]
  smul_mem' := by
    intro a f hf
    refine ⟨?_, ?_, ?_⟩
    · change a * f 0 = 0
      rw [hf.1, mul_zero]
    · intro z hz
      exact (hf.2.1 z hz).const_smul a
    · intro z hz
      change a * f (τ * z) = γ * z ^ (-n) * (a * f z)
      rw [hf.2.2 z hz]
      ac_rfl
def ą (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else f z
@[simp] lemma ᾶ (f : ℂ → ℂ) : ą f 0 = 0 := by
  simp [ą]
@[simp] lemma ť (f : ℂ → ℂ) {z : ℂ} (a : z ≠ 0) :
    ą f z = f z := by
  simp [ą, a]
lemma ἳ (f : ℂ → ℂ) {z : ℂ} (c : z ≠ 0) :
    ą f =ᶠ[𝓝 z] f :=
  (eventually_ne_nhds c).mono λ b a ↦ ť f (z := b) a
lemma ς {τ γ : ℂ} {n : ℤ}
    (hτ : τ ≠ 0) (f : ℂ → ℂ)
    (b : ∀ z, z ≠ 0 → Ă ℂ f z)
    (c : ∀ z, z ≠ 0 → f (τ * z) = γ * z ^ (-n) * f z) :
    ą f ∈ Į τ n γ := by
  refine ⟨ᾶ f, ?_, ?_⟩
  · intro z a
    exact ((λ f a ↦ (ἳ f a).differentiableAt_iff) f a).2 (b z a)
  · aesop
def ᾉ {τ γ : ℂ} {n : ℤ}
    (hτ : τ ≠ 0) (f : ℂ → ℂ)
    (a : ∀ z, z ≠ 0 → DifferentiableAt ℂ f z)
    (b : ∀ z, z ≠ 0 → f (τ * z) = γ * z ^ (-n) * f z) :
    Į τ n γ :=
  ⟨ą f, ς hτ f a b⟩
universe u
def ᾌ (P : ℂ → ℂ) (e : ℕ) :
    (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ) where
  toFun f z := P z ^ e * f z
  map_add' f g := by funext z; simp [mul_add]
  map_smul' a f := by funext z; simp; ring
def ŭ (b a : ℂ) : ℂ := b ^ 3 / a
def ᾄ (τ a b : ℂ) (d m j : ℤ) (P : ℂ → ℂ) :
    Submodule ℂ (ℂ → ℂ) :=
  if j ≤ m then
    Į τ (3 * (d - 3 * m))
      (a ^ (d - 3 * m) * ŭ a b ^ (m - j))
  else
    (Į τ (3 * (d - 3 * j)) (a ^ (d - 3 * j))).map
      (ᾌ P (j - m).toNat)
def ᾁ (τ f e : ℂ) (d m : ℤ) (P : ℂ → ℂ) :
    Submodule ℂ (Polynomial (ℂ → ℂ)) where
  carrier := {F | (∀ j : ℕ, (d / 3).toNat < j → F.coeff j = 0) ∧
    ∀ j : ℕ, F.coeff j ∈ ᾄ τ f e d m (j : ℤ) P}
  zero_mem' := by
    constructor
    · intro j _; simp
    · intro j; simp
  add_mem' := by
    intro F G b g
    constructor
    · intro j c
      simp [Polynomial.coeff_add, b.1 j c, g.1 j c, add_zero]
    · intro j
      simpa only [Polynomial.coeff_add] using
        (ᾄ τ f e d m (j : ℤ) P).add_mem (b.2 j) (g.2 j)
  smul_mem' := by
    intro a F b
    constructor
    · intro j c
      simp [Polynomial.coeff_smul, b.1 j c, smul_zero]
    · intro j
      simpa only [Polynomial.coeff_smul] using
        (ᾄ τ f e d m (j : ℤ) P).smul_mem a (b.2 j)
def Ő (F : Polynomial (ℂ → ℂ)) (z v : ℂ) : ℂ :=
  F.sum λ j f ↦ f z * v ^ j
section
variable {E : Type*} [î E] [Ĝ ℂ E]
end
section
variable {E : Type} [î E] [Ĝ ℂ E]
lemma ῌ
    {F : Type} [î F] [Ĝ ℂ F]
    (P : Ì ℂ E F) (n : ℕ) (a : P (n + 1) = 0) :
    P.derivSeries n = 0 := by
  have hz' : ∀ j, j = n + 1 → P j = 0 := by aesop
  have b := hz' (1 + n) (Nat.add_comm 1 n)
  ext v w
  simp [FormalMultilinearSeries.derivSeries,
    ContinuousLinearMap.compFormalMultilinearSeries_apply,
    FormalMultilinearSeries.changeOriginSeries,
    FormalMultilinearSeries.changeOriginSeriesTerm, b]
lemma Ὁ (n : ℕ) :
    ∀ {F : Type} [î F] [Ĝ ℂ F] [CompleteSpace F]
      {H : E → F} {p : E} {P : Ì ℂ E F},
      ā H P p → P n = 0 → iteratedFDeriv ℂ n H p = 0 := by
  induction n with
  | zero =>
    intro F _ _ _ H p P b a
    ext v
    simpa [a] using (b.coeff_zero v).symm
  | succ n ih =>
    intro F _ _ _ H p P b a
    obtain ⟨r, c⟩ := b
    have e := ῌ P n a
    have d := ih (F := E →L[ℂ] F) c.fderiv.hasFPowerSeriesAt e
    apply norm_eq_zero.1
    rw [← norm_iteratedFDeriv_fderiv, d, norm_zero]
lemma Ἂ
    {H : E → ℂ} {p : E} {P : Ì ℂ E ℂ}
    (c : ā H P p) (m : ℕ) (a : ∀ n < m, P n = 0) :
    ∀ n < m, iteratedFDeriv ℂ n H p = 0 := λ n b ↦ Ὁ n c (a n b)
end
abbrev ῦ (τ γL γP : ℂ) (d : ℤ) (m : ℕ) (P : ℂ → ℂ) :=
  ᾁ τ γL γP d (m : ℤ) P
def Ų {τ b a : ℂ} {d : ℤ} {m : ℕ} {P : ℂ → ℂ}
    (F : ῦ τ b a d m P) (z₀ x y : ℂ) : ℂ :=
  Ő F.1 (z₀ * Complex.exp x) (Complex.exp y)
section
open Module
section
variable {R V I : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
  [ŀ I] [ĝ I]
end
end
section
open Module
section
variable {R A : Type*} [Semiring R] [Semiring A] [Module R A]
def ᾑ (u : ℕ) (S : ℕ → Submodule R A)
    (a : (j : Fin (u + 1)) → S j.1) : Polynomial A :=
  ∑ j, Polynomial.monomial j.1 (a j).1
@[simp] lemma 𝓇 (u : ℕ) (S : ℕ → Submodule R A)
    (a : (j : Fin (u + 1)) → S j.1) (j : Fin (u + 1)) :
    (ᾑ u S a).coeff j.1 = (a j).1 := by
  simp [ᾑ, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, Fin.val_inj]
end
end
def ϓ {G : Type*} [CommGroup G] (τ : G) : Setoid G where
  r z a := ∃ k : ℤ, τ ^ k * z = a
  iseqv := {
    refl := λ z ↦ ⟨0, by rw [zpow_zero, one_mul]⟩
    symm := by
      intro z a h
      obtain ⟨k, b⟩ := h
      refine ⟨-k, ?_⟩
      rw [← b, ← mul_assoc, ← zpow_add, Int.add_left_neg, zpow_zero, one_mul]
    trans := by
      intro z a c h e
      obtain ⟨k, b⟩ := h
      obtain ⟨l, d⟩ := e
      exact ⟨l + k, by rw [zpow_add, mul_assoc, b, d]⟩ }
def ϖ {G : Type*} [CommGroup G] (τ : G) : Type _ :=
  Quotient (ϓ τ)
def Ď {G : Type*} [CommGroup G] (τ z : G) : ϖ τ :=
  Quotient.mk _ z
instance {G : Type*} [CommGroup G] (τ : G) : Nonempty (ϖ τ) :=
  ⟨Ď τ 1⟩
lemma ĳ {R : Type*} [CommGroupWithZero R] (τ z b : Rˣ) :
    ϓ τ z b ↔ ∃ k : ℤ, (b : R) = (τ : R) ^ k * (z : R) := by
  constructor
  · rintro ⟨k, a⟩
    refine ⟨k, ?_⟩
    simpa using
      (congrArg (λ u : Rˣ ↦ (u : R)) a).symm
  · rintro ⟨k, a⟩
    refine ⟨k, Units.ext ?_⟩
    simpa using a.symm
section
variable {R : Type*} [CommMonoid R] [TopologicalSpace R] [TopologicalSpace Rˣ]
  [IsTopologicalGroup Rˣ] [ContinuousSMul Rˣ R]
end
abbrev ŵ := Projectivization ℂ (Fin 3 → ℂ)
abbrev 𝓀 (r : ℕ) :=
  {p : Fin r → ŵ // Function.Injective p}
abbrev ϳ (c : Fin 3) := {j : Fin 3 // j ≠ c}
def ľ (c : Fin 3) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (ϳ c) ℂ :=
  MvPolynomial.eval₂ MvPolynomial.C
    (λ j ↦ if h : j = c then 1 else MvPolynomial.X ⟨j, h⟩) F
def Ŭ (c : Fin 3) (p : ŵ) : ϳ c → ℂ :=
  λ j ↦ p.rep j.1 / p.rep c
lemma 𝒻 (c : Fin 3) (v : Fin 3 → ℂ) (b : v ≠ 0) :
    Ŭ c (Projectivization.mk ℂ v b) =
      λ j : ϳ c ↦ v j.1 / v c := by
  obtain ⟨a, d⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v b
  funext j
  simp [Ŭ, ← d, Pi.smul_apply, Units.smul_def, smul_eq_mul]
  exact mul_div_mul_left _ _ a.ne_zero
def ġ (F : MvPolynomial (Fin 3) ℂ)
    (p : ŵ) (m : ℕ) : Prop :=
  ∀ c : Fin 3, p.rep c ≠ 0 →
    Ý (Ŭ c p) m (ľ c F)
lemma 𝓎 (c : Fin 3) (F : Ò) (N : ℕ) :
    ľ c (F ^ N) = ľ c F ^ N := MvPolynomial.eval₂_pow _ _
lemma Ά {F : Ò}
    {p : ŵ} {m : ℕ} (b : ġ F p m) (N : ℕ) :
    ġ (F ^ N) p (m * N) := by
  intro c a
  rw [𝓎]
  exact ᾰ (b c a) N
def Ŀ (c : Fin 3) : Fin 2 ≃ ϳ c :=
  Equiv.ofBijective (λ j ↦ ⟨c.succAbove j, Fin.succAbove_ne c j⟩) (by
    constructor
    · intro i j h
      exact Fin.succAbove_right_injective (congrArg Subtype.val h)
    · intro j
      obtain ⟨i, a⟩ := Fin.exists_succAbove_eq j.property
      exact ⟨i, Subtype.ext a⟩)
@[simp] lemma 𝓈 (c : Fin 3) (j : Fin 2) :
    (Ŀ c j).1 = c.succAbove j := rfl
@[simp] lemma 𝓃 (c : Fin 3) (j : Fin 2) :
    (Ŀ c).symm ⟨c.succAbove j, Fin.succAbove_ne c j⟩ = j :=
  (Ŀ c).symm_apply_apply j
def Ş (c : Fin 3) (p : ŵ) : Fin 2 → ℂ :=
  λ j ↦ Ŭ c p (Ŀ c j)
def ᾖ (c : Fin 3) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.rename (Ŀ c).symm (ľ c F)
lemma ή (c : Fin 3)
    (F : Ò) :
    ᾖ c F =
      MvPolynomial.eval₂ ċ (c.insertNth 1 Č) F := by
  let e : Ò →+* Ó :=
    (MvPolynomial.rename (Ŀ c).symm).toRingHom.comp
      (MvPolynomial.eval₂Hom ċ
        (λ j ↦ if h : j = c then 1 else Č ⟨j, h⟩))
  have d : e = MvPolynomial.eval₂Hom ċ (c.insertNth 1 Č) := by
    apply Ë
    · intro a
      simp [e]
    · intro j
      by_cases b : j = c
      · subst j
        simp [e]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq b
        simp [e]
  exact ø d F
lemma Ἤ (c : Fin 3) (p : ŵ)
    (F : Ò) (m : ℕ) :
    Ý (Ş c p) m (ᾖ c F) ↔
      Ý (Ŭ c p) m (ľ c F) := by
  let e := (MvPolynomial.renameEquiv ℂ (Ŀ c).symm).toRingEquiv
  have b : ∀ f, MvPolynomial.eval (Ş c p) (e f) =
      MvPolynomial.eval (Ŭ c p) f := by
    intro f
    change MvPolynomial.eval (Ş c p)
      (MvPolynomial.rename (Ŀ c).symm f) = _
    rw [MvPolynomial.eval_rename]
    have a : Ş c p ∘ (Ŀ c).symm =
        Ŭ c p := by
      funext j
      simp [Ş]
    rw [a]
  exact Ť
    (Ŭ c p) (Ş c p) e b m (ľ c F)
def Ŵ (c : Fin 3) (z : Fin 2 → ℂ) : Fin 3 → ℂ := c.insertNth 1 z
lemma ŗ (c : Fin 3) (z : Fin 2 → ℂ) : Ŵ c z ≠ 0 := by
  intro h
  have a := congrFun h c
  simp [Ŵ] at a
def ő (c : Fin 3) (z : Fin 2 → ℂ) : ŵ :=
  Projectivization.mk ℂ (Ŵ c z) (ŗ c z)
lemma ά (c : Fin 3) (z : Fin 2 → ℂ) :
    (ő c z).rep c ≠ 0 := by
  obtain ⟨a, d⟩ := Projectivization.exists_smul_eq_mk_rep ℂ
    (Ŵ c z) (ŗ c z)
  have b : (ő c z).rep c = (a : ℂ) := by
    change (ä ℂ (Ŵ c z) (ŗ c z)).rep c = _
    rw [← d]
    simp [Ŵ, Units.smul_def]
  aesop
lemma Ῑ (c : Fin 3) (z : Fin 2 → ℂ) :
    Ş c (ő c z) = z := by
  funext j
  change Ŭ c (ä ℂ (Ŵ c z)
    (ŗ c z)) (Ŀ c j) = z j
  rw [𝒻]
  simp [Ŵ]
abbrev 𝓓 (r : ℕ) := Fin r → Fin 3
def ń {r : ℕ} (c : 𝓓 r)
    (z : Fin r × Fin 2 → ℂ) : Fin r → ŵ :=
  λ i ↦ ő (c i) (λ j ↦ z (i, j))
abbrev ϗ := MvPolynomial (Fin 3) ℂ
lemma Ϲ {σ K : Type*} [CommSemiring K]
    {F : ē σ K} {d : ℕ} (c : F.IsHomogeneous d)
    (x : σ → K) (a : K) :
    MvPolynomial.eval (λ i ↦ a * x i) F = a ^ d * MvPolynomial.eval x F := by
  simp [MvPolynomial.eval_eq, č]
  apply ă rfl
  intro u b
  simp [ł, Ñ, Finset.prod_pow_eq_pow_sum]
  rw [← c.degree_eq_sum_deg_support b]
  ac_rfl
structure ἁ (d : ℕ) where
  polynomial : ϗ
  homogeneous : polynomial.IsHomogeneous d
  nonzero : polynomial ≠ 0
def ῥ (k : ℕ) := {d : Fin 3 →₀ ℕ // d.degree = k}
instance degreeExponentFintype (k : ℕ) : ŀ (ῥ k) :=
  ((Finsupp.finite_of_degree_le (σ := Fin 3) k).subset
    (λ _ h ↦ le_of_eq h)).fintype
def ᾐ (R : Type*) [CommRing R] (k : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin 3) R k ≃ₗ[R] (ῥ k →₀ R) :=
  (LinearEquiv.ofEq _ _
    (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported (Fin 3) R k)).trans
      (AddMonoidAlgebra.supportedEquivFinsupp {d : Fin 3 →₀ ℕ | d.degree = k})
@[simp] lemma 𝓂 (R : Type*) [ķ R]
    (k : ℕ) (e : ῥ k) (c : R) :
    (((ᾐ R k).symm (Finsupp.single e c)) :
      ē (Fin 3) R) = Ü e.1 c := by
  apply AddMonoidAlgebra.coeff_injective
  change (((Finsupp.supportedEquivFinsupp (R := R)
    {d : Fin 3 →₀ ℕ | d.degree = k}).symm (Finsupp.single e c)) :
      (Fin 3 →₀ ℕ) →₀ R) = Finsupp.single e.1 c
  exact Finsupp.supportedEquivFinsupp_symm_single _ e c
section
open MvPolynomial
abbrev ᾂ (r : ℕ) (m : Fin r → ℕ) :=
  (i : Fin r) × {ab : Fin (m i) × Fin (m i) // ab.1.1 + ab.2.1 < m i}
end
section
open MvPolynomial
section
variable {R : Type*} [ķ R]
variable {σ κ ρ : Type*} [ŀ κ]
def ŷ (A : Matrix ρ κ (MvPolynomial σ R))
    (p : σ → R) (c : κ → R) (a : ρ) : R :=
  ∑ col, eval p (A a col) * c col
lemma 𝒹 (A : Matrix ρ κ (ē σ R))
    (p : σ → R) (c b : κ → R) (a : ρ) :
    ŷ A p (c + b) a =
      ŷ A p c a + ŷ A p b a := by
  simp [ŷ, mul_add, Finset.sum_add_distrib]
lemma 𝒸 (A : Matrix ρ κ (MvPolynomial σ R))
    (p : σ → R) (a : R) (c : κ → R) (b : ρ) :
    ŷ A p (a • c) b = a * ŷ A p c b := by
  simp [ŷ, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  grind
def Ż (A : Matrix ρ κ (MvPolynomial σ R)) (p : σ → R) :
    (κ → R) →ₗ[R] (ρ → R) where
  toFun c row := ŷ A p c row
  map_add' c c' := funext (𝒹 A p c c')
  map_smul' a c := funext (𝒸 A p a c)
end
end
section
open MvPolynomial
abbrev ņ (d : ℕ) := ῥ d
variable {R : Type*} [ķ R]
def ĉ (d : ℕ) :
    homogeneousSubmodule (Fin 3) R d ≃ₗ[R] (ņ d → R) :=
  (ᾐ R d).trans
    (Finsupp.linearEquivFunOnFinite R R (ņ d))
lemma ὔ (d : ℕ)
    (F : homogeneousSubmodule (Fin 3) R d) :
    ĉ d F ≠ 0 ↔ F.1 ≠ 0 := by simp
lemma ὓ (d : ℕ)
    (c : ņ d → R) :
    ((ĉ d).symm c).1 ≠ 0 ↔ c ≠ 0 := by simp
end
section
open MvPolynomial
variable {ι R : Type*} [ķ R]
def ᾀ (i : ι) :
    MvPolynomial (Fin 2) R →+*
      MvPolynomial (Fin 2) (MvPolynomial (ι × Fin 2) R) :=
  eval₂Hom (C.comp C) (λ j ↦ X j + C (X (i, j)))
def ĥ (i : ι) (s : Fin 2 →₀ ℕ)
    (f : MvPolynomial (Fin 2) R) : MvPolynomial (ι × Fin 2) R :=
  (ᾀ i f).coeff s
lemma 𝒞 (p : ι × Fin 2 → R) (i : ι)
    (f : ē (Fin 2) R) :
    MvPolynomial.map (eval p) (ᾀ i f) =
      eval₂Hom C (λ j ↦ X j + C (p (i, j))) f := by
  have h : (MvPolynomial.map (eval p)).comp (ᾀ i) =
      eval₂Hom C (λ j ↦ X j + C (p (i, j))) := by
    apply Ë
    · intro a
      simp [ᾀ]
    · intro j
      simp [ᾀ]
  exact ø h f
lemma ϧ (p : ι × Fin 2 → R) (i : ι)
    (s : Fin 2 →₀ ℕ) (f : ē (Fin 2) R) :
    eval p (ĥ i s f) =
      (eval₂Hom C (λ j ↦ X j + C (p (i, j))) f).coeff s := by
  rw [ĥ, ← coeff_map, 𝒞]
lemma ᾛ (i : ι) (s : Fin 2 →₀ ℕ)
    (f g : ē (Fin 2) R) :
    ĥ i s (f + g) =
      ĥ i s f + ĥ i s g := by
  simp [ĥ]
lemma Ἁ (i : ι) (s : Fin 2 →₀ ℕ)
    (a : R) (f : ē (Fin 2) R) :
    ĥ i s (C a * f) =
      C a * ĥ i s f := by
  simp [ĥ, ᾀ, coeff_C_mul]
end
section
open MvPolynomial
variable {R : Type*} [ķ R]
def Í (c : Fin 3) : MvPolynomial (Fin 3) R →+* MvPolynomial (Fin 2) R :=
  eval₂Hom C (Fin.insertNth (α := λ _ : Fin 3 ↦ MvPolynomial (Fin 2) R) c 1 X)
def ϫ (c : Fin 3) :
    MvPolynomial (Fin 3) R →ₗ[R] MvPolynomial (Fin 2) R where
  toFun := Í c
  map_add' := (Í c).map_add
  map_smul' a f := by simp [smul_eq_C_mul, Í]
def ϝ {ι : Type*} (i : ι) (s : Fin 2 →₀ ℕ) :
    MvPolynomial (Fin 2) R →ₗ[R] MvPolynomial (ι × Fin 2) R where
  toFun := ĥ i s
  map_add' := ᾛ i s
  map_smul' a f := by
    simp [smul_eq_C_mul, Ἁ, RingHom.id_apply]
lemma ὀ {κ M : Type*} [ŀ κ] [ĝ κ]
    [AddCommMonoid M] [Module R M] (L : (κ → R) →ₗ[R] M) (x : κ → R) :
    L x = ∑ j, x j • L (Pi.single j 1) := by
  have a : x = ∑ j, x j • (Pi.single j (1 : R) : κ → R) := by
    funext j
    simp [Pi.single_apply]
  conv_lhs => rw [a]
  simp
end
section
open MvPolynomial
variable {r : ℕ} {R : Type*} [ķ R]
def Ϸ {m : Fin r → ℕ} (a : ᾂ r m) : Fin 2 →₀ ℕ :=
  ŉ a.2.1.1.1 a.2.1.2.1
lemma ί (p : Fin r × Fin 2 → R)
    (m : Fin r → ℕ) (f : Fin r → ē (Fin 2) R) :
    (∀ i, Ý (λ j ↦ p (i, j)) (m i) (f i)) ↔
      ∀ a : ᾂ r m,
        eval p (ĥ a.1 (Ϸ a) (f a.1)) = 0 := by
  constructor
  · intro h a
    rw [ϧ]
    exact (ţ
      _ _ _).1 (h a.1) a.2.1.1.1 a.2.1.2.1 a.2.2
  · intro h i
    apply (ţ _ _ _).2
    intro u v b
    have e : u < m i := by omega
    have d : v < m i := by omega
    let a : ᾂ r m := ⟨i, ⟨(⟨u, e⟩, ⟨v, d⟩), b⟩⟩
    have c := h a
    rw [ϧ] at c
    exact c
end
section
open MvPolynomial
variable {R : Type*} [ķ R]
variable {r : ℕ}
def Η (c : Fin r → Fin 3) (d : ℕ) (m : Fin r → ℕ)
    (a : ᾂ r m) :
    homogeneousSubmodule (Fin 3) R d →ₗ[R] MvPolynomial (Fin r × Fin 2) R :=
  (ϝ a.1 (Ϸ a)).comp
    ((ϫ (c a.1)).comp (homogeneousSubmodule (Fin 3) R d).subtype)
def Ĕ (c : Fin r → Fin 3) (d : ℕ) (m : Fin r → ℕ) :
    Matrix (ᾂ r m) (ņ d) (MvPolynomial (Fin r × Fin 2) R) :=
  λ a b ↦ Η c d m a
    ((ĉ d).symm (Pi.single b 1))
lemma ὴ (c : Fin r → Fin 3)
    (d : ℕ) (m : Fin r → ℕ) (p : Fin r × Fin 2 → R)
    (F : homogeneousSubmodule (Fin 3) R d) (a : ᾂ r m) :
    ŷ (Ĕ c d m) p (ĉ d F) a =
      eval p (ĥ a.1 (Ϸ a)
        (Í (c a.1) F.1)) := by
  have h := ὀ
    ((Η c d m a).comp (ĉ d).symm.toLinearMap)
    (ĉ d F)
  have b := congrArg (eval p) h
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, map_sum, smul_eval,
    Ĕ, Η, ϝ,
    ϫ, Submodule.coe_subtype, LinearMap.coe_mk,
    AddHom.coe_mk, ŷ, mul_comm] using b.symm
lemma Ζ (c : Fin r → Fin 3)
    (d : ℕ) (m : Fin r → ℕ) (p : Fin r × Fin 2 → R)
    (F : homogeneousSubmodule (Fin 3) R d) :
    (∀ i, Ý (λ j ↦ p (i, j)) (m i)
      (Í (c i) F.1)) ↔
      Ż (Ĕ c d m) p (ĉ d F) = 0 := by
  rw [ί]
  change (∀ a, _) ↔ (λ a ↦ ŷ _ _ _ a) = (λ _ ↦ 0)
  rw [funext_iff]
  exact forall_congr' λ a ↦ by rw [ὴ]
lemma Ὓ (c : Fin r → Fin 3)
    (d : ℕ) (m : Fin r → ℕ) (p : Fin r × Fin 2 → R) :
    (∃ F : homogeneousSubmodule (Fin 3) R d, F.1 ≠ 0 ∧
      ∀ i, Ý (λ j ↦ p (i, j)) (m i)
        (Í (c i) F.1)) ↔
      ∃ v : ņ d → R, v ≠ 0 ∧
        Ż (Ĕ c d m) p v = 0 := by
  constructor
  · rintro ⟨F, f, a⟩
    exact ⟨ĉ d F,
      (ὔ d F).2 f,
      (Ζ c d m p F).1 a⟩
  · rintro ⟨v, e, b⟩
    refine ⟨(ĉ d).symm v,
      (ὓ d v).2 e, ?_⟩
    apply (Ζ c d m p _).2
    simpa using b
end
abbrev Ï := ℂ × ℂ
def Î (G : MvPolynomial (Fin 2) ℂ) (z : Ï) : ℂ :=
  MvPolynomial.eval (λ i ↦ if i = 0 then z.1 else z.2) G
def ê (G : MvPolynomial (Fin 2) ℂ)
    (z : Ï) : Ï := (z.1, Î G z)
lemma Ţ (G : Ó)
    (p : Ï) : Ĩ ℂ (Î G) p := by
  obtain ⟨q, a, b⟩ := Τ G p 0
    (ᾯ _ _)
  exact a.analyticAt
lemma ἧ (G : Ó)
    (p : Ï) : Ĩ ℂ (ê G) p := ((Ä).analyticAt p).prod
    (Ţ G p)
lemma Ή
    (G : Ó) (p : Ï)
    (a : (fderiv ℂ (ê G) p).det ≠ 0) :
    ∃ e : Ù Ï Ï,
      (e : Ï → Ï) = ê G ∧
      p ∈ e.source ∧
      Ĩ ℂ e.symm (ê G p) := by
  let D := fderiv ℂ (ê G) p
  let L := D.toContinuousLinearEquivOfDetNeZero a
  have g : (L : Ï →L[ℂ] Ï) = D :=
    D.coe_toContinuousLinearEquivOfDetNeZero a
  have f := ἧ G p
  have d : HasStrictFDerivAt (ê G)
      (L : Ï →L[ℂ] Ï) p := by
    rw [g]
    exact f.hasStrictFDerivAt
  let e := d.toOpenPartialHomeomorph (ê G)
  have b : (e : Ï → Ï) = ê G := rfl
  have c := d.mem_toOpenPartialHomeomorph_source
  refine ⟨e, b, c, ?_⟩
  have h := e.analyticAt_symm' c (by simpa only [b] using f) (by simpa only [b] using g.symm)
  aesop
lemma ἡ
    (P : Ó)
    (e : Ù Ï Ï)
    (s : ℂ) (q : Ï) (m : ℕ)
    (a : Ĩ ℂ e.symm (ü s q))
    (b : Ý
      (λ i : Fin 2 ↦ if i = 0 then (e.symm (ü s q)).1
        else (e.symm (ü s q)).2) m P) :
    HAOAL
      ((Î P ∘ e.symm) ∘ ü s) q m := by
  have h := Τ P (e.symm (ü s q)) m b
  exact (h.comp a).comp (ϑ s q)
def ó (G : MvPolynomial (Fin 2) ℂ) (p : Ï) :
    Ï →L[ℂ] ℂ :=
  Î (MvPolynomial.pderiv 0 G) p • ContinuousLinearMap.fst ℂ ℂ ℂ +
  Î (MvPolynomial.pderiv 1 G) p • ContinuousLinearMap.snd ℂ ℂ ℂ
lemma Χ (G : Ó)
    (p : Ï) :
    ħ (Î G) (ó G p) p := by
  induction G using MvPolynomial.induction_on with
  | C a =>
      have c : Î (ċ a) = λ _ : Ï ↦ a := by
        funext z
        simp [Î]
      have b : ó (ċ a) p = 0 := by
        apply Ð
        intro z
        simp [ó, Î]
      rw [c, b]
      exact hasFDerivAt_const (𝕜 := ℂ) a p
  | add P Q hP hQ =>
      have c : Î (P + Q) = λ z ↦ Î P z + Î Q z := by
        funext z
        simp [Î]
      have b : ó (P + Q) p = ó P p + ó Q p := by
        apply Ð
        intro z
        simp [ó, Î]
        ring
      rw [c, b]
      exact hP.add hQ
  | mul_X P i hP =>
      fin_cases i
      · have c : Î (P * Č 0) = λ z ↦ Î P z * z.1 := by
          funext z
          simp [Î]
        have b : ó (P * Č 0) p =
            Î P p • Ä +
              p.1 • ó P p := by
          apply Ð
          intro z
          simp [ó, Î]
          ring
        change ħ (Î (P * Č (0 : Fin 2))) (ó (P * Č (0 : Fin 2)) p) p
        rw [c, b]
        exact hP.mul ((Ä).hasFDerivAt (x := p))
      · have c : Î (P * Č 1) = λ z ↦ Î P z * z.2 := by
          funext z
          simp [Î]
        have b : ó (P * Č 1) p =
            Î P p • Å +
              p.2 • ó P p := by
          apply Ð
          intro z
          simp [ó, Î]
          ring
        change ħ (Î (P * Č (1 : Fin 2))) (ó (P * Č (1 : Fin 2)) p) p
        rw [c, b]
        exact hP.mul ((Å).hasFDerivAt (x := p))
lemma ἦ
    (G : Ó) (p : Ï) :
    ħ (ê G)
      ((Ä).prod (ó G p)) p :=
  ((Ä).hasFDerivAt).prodMk
    (Χ G p)
lemma ᾪ
    (G : Ó) (p : Ï) :
    (fderiv ℂ (ê G) p).det =
      Î (MvPolynomial.pderiv 1 G) p := by
  rw [(ἦ G p).fderiv]
  change LinearMap.det
    (((Ä).prod (ó G p)).toLinearMap) = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℂ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, ó,
    Module.Basis.coe_finTwoProd_repr]
lemma ὦ
    (G : Ó) (p : Ï)
    (a : Î (MvPolynomial.pderiv 1 G) p ≠ 0) :
    ∃ e : Ù Ï Ï,
      (e : Ï → Ï) = ê G ∧
      p ∈ e.source ∧
      Ĩ ℂ e.symm (ê G p) := by
  apply Ή G p
  rwa [ᾪ]
lemma ᾼ
    (G : Ó)
    (e : Ù Ï Ï)
    (b : (e : Ï → Ï) = ê G)
    (q : Ï) (a : q ∈ e.target) : Î G (e.symm q) = q.2 := by
  have h := congrArg Prod.snd (e.right_inv a)
  simpa only [b, ê] using h
lemma Ἓ
    (G : Ó)
    (e : Ù Ï Ï)
    (b : (e : Ï → Ï) = ê G)
    (s : ℂ) (q : Ï) (a : ü s q ∈ e.target) :
    Î G (e.symm (ü s q)) = s * q.2 :=
  ᾼ G e b (ü s q) a
lemma Ὦ {R : Type*} [Semiring R]
    (s : Finset ℕ) (j : ℕ → ℕ) (c : ℕ → R)
    (d : Set.InjOn j (↑s : Set ℕ)) (a : ℕ) (h : a ∈ s) :
    (∑ b ∈ s, å (j b) (c b)).coeff (j a) = c a := by
  rw [È, Þ a]
  · simp
  · intro b g e
    apply Polynomial.coeff_monomial_of_ne
    intro f
    exact e (d g h f.symm)
  · grind
lemma ὃ {R : Type*} [Semiring R]
    (s : Finset ℕ) (j : ℕ → ℕ) (c : ℕ → R)
    (e : Set.InjOn j (↑s : Set ℕ))
    (d : ∃ a ∈ s, c a ≠ 0) :
    (∑ b ∈ s, å (j b) (c b)) ≠ 0 := by
  obtain ⟨a, h, f⟩ := d
  intro g
  apply f
  calc
    c a = (∑ b ∈ s, å (j b) (c b)).coeff (j a) :=
      (Ὦ s j c e a h).symm
    _ = 0 := by rw [g, Û]
lemma ὧ {R : Type*} [Semiring R]
    (s : Finset ℕ) (j : ℕ → ℕ) (c : ℕ → R) (u : ℕ)
    (d : ∀ a ∈ s, a + j a = u)
    (f : s.Nonempty) (e : ∀ a ∈ s, c a ≠ 0) :
    (∑ b ∈ s, å (j b) (c b)) ≠ 0 := by
  obtain ⟨a, g⟩ := f
  exact ὃ s j c
    ((λ s j u d ↦ by
      intro a g b i h
      grind) s j u d) ⟨a, g, e a g⟩
lemma Ὲ {R : Type*} [Semiring R]
    (s : Finset ℕ) (j : ℕ → ℕ) (c : ℕ → R)
    (g : s.Nonempty) (f : ∀ a ∈ s, c a ≠ 0) :
    ∃ u : ℕ,
      (∀ a ∈ s, u ≤ a + j a) ∧
      (s.filter (λ a ↦ a + j a = u)).Nonempty ∧
      (∑ b ∈ s.filter (λ a ↦ a + j a = u),
        å (j b) (c b)) ≠ 0 := by
  obtain ⟨a, h, e⟩ := s.exists_min_image (λ b ↦ b + j b) g
  let u := a + j a
  have d : (s.filter (λ b ↦ b + j b = u)).Nonempty :=
    ⟨a, Finset.mem_filter.2 ⟨h, rfl⟩⟩
  refine ⟨u, e, d, ?_⟩
  apply ὧ _ j c u
  · simp
  · omega
  · grind
lemma ῼ {K ι : Type*} [Field K]
    (p : ι → ĩ K) (j : p ≠ 0) :
    ∃ n : ℕ, ∃ q : ι → ĩ K,
      (∀ i, p i = ĕ ^ n * q i) ∧
      ∃ i, (q i).coeff 0 ≠ 0 := by
  have d : ∃ n : ℕ, ∃ i, (p i).coeff n ≠ 0 := by
    by_contra h
    apply j
    funext i
    apply Polynomial.ext
    intro n
    have f : (p i).coeff n = 0 := by
      by_contra f
      exact h ⟨n, i, f⟩
    simpa using f
  let n := Nat.find d
  have b : ∀ k < n, ∀ i, (p i).coeff k = 0 := by aesop
  have e : ∀ i, ĕ ^ n ∣ p i := by
    intro i
    exact Polynomial.X_pow_dvd_iff.2 (λ k l ↦ b k l i)
  choose q hq using e
  refine ⟨n, q, hq, ?_⟩
  obtain ⟨i, m⟩ := Nat.find_spec d
  refine ⟨i, ?_⟩
  intro c
  obtain ⟨r, g⟩ := Polynomial.X_dvd_iff.2 c
  have a : ĕ ^ (n + 1) ∣ p i := by
    refine ⟨r, ?_⟩
    rw [hq i, g, Ļ, ı]
  exact m (Polynomial.X_pow_dvd_iff.1 a n (Nat.lt_succ_self n))
lemma 𝒜 {K ι κ : Type*} [Field K] [ŀ ι]
    (A : Matrix κ ι (ĩ K)) (p : ι → ĩ K)
    (e : p ≠ 0) (c : A.mulVec p = 0) :
    ∃ n : ℕ, ∃ q : ι → ĩ K,
      (∀ i, p i = ĕ ^ n * q i) ∧
      (∃ i, (q i).coeff 0 ≠ 0) ∧ A.mulVec q = 0 := by
  obtain ⟨n, q, d, a⟩ := ῼ p e
  refine ⟨n, q, d, a, ?_⟩
  have b : p = (ĕ : ĩ K) ^ n • q := by aesop
  rw [b, Matrix.mulVec_smul] at c
  aesop
lemma ᾓ {R : Type*} [ķ R] [ĸ R]
    {ι : Type*} [Finite ι] (v : ι → FractionRing R) :
    ∃ d : R, d ≠ 0 ∧ ∃ p : ι → R,
      ∀ i, algebraMap R (FractionRing R) (p i) =
        algebraMap R (FractionRing R) d * v i := by
  obtain ⟨d, a⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors R) v
  choose p hp using a
  refine ⟨d, nonZeroDivisors.coe_ne_zero d, p, ?_⟩
  intro i
  simpa only [Algebra.smul_def] using hp i
lemma ᾊ {R K : Type*} [CommRing R] [CommRing K]
    {ι : Type*} [DecidableEq ι] (f : R →+* K) (d : R) :
    (d • (1 : Matrix ι ι R)).map f = f d • (1 : Matrix ι ι K) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.map_apply, h, smul_eq_mul]
lemma ᾥ {R : Type*} [ķ R] [ĸ R]
    {ι κ : Type*} [ŀ ι] [ŀ κ] [ĝ ι] [ĝ κ]
    (A : Matrix κ ι R)
    (a : ð (A.map (algebraMap R (FractionRing R))).mulVec) :
    ∃ d : R, d ≠ 0 ∧ ∃ D : Matrix ι κ R, D * A = d • (1 : Matrix ι ι R) := by
  let f := algebraMap R (FractionRing R)
  obtain ⟨g, c⟩ := (Matrix.toLin' (A.map f)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 a)
  let C := LinearMap.toMatrix' g
  have j : C * A.map f = 1 := by
    simpa only [C, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_id] using congrArg LinearMap.toMatrix' c
  obtain ⟨d, e, p, b⟩ := ᾓ (λ z : ι × κ ↦ C z.1 z.2)
  let D : Matrix ι κ R := λ i k ↦ p (i, k)
  have h : D.map f = f d • C := by
    ext i k
    exact b (i, k)
  refine ⟨d, e, D, ?_⟩
  apply Matrix.map_injective (IsFractionRing.injective R (FractionRing R))
  change (D * A).map f = (d • (1 : Matrix ι ι R)).map f
  rw [Matrix.map_mul, h, Matrix.smul_mul, j, ᾊ]
lemma 𝒷 {R : Type*} [ķ R] [ĸ R]
    {ι κ : Type*} [ŀ ι] (A : Matrix κ ι R)
    (v : ι → FractionRing R) (h : v ≠ 0)
    (e : (A.map (algebraMap R (FractionRing R))).mulVec v = 0) :
    ∃ p : ι → R, p ≠ 0 ∧ A.mulVec p = 0 := by
  let f := algebraMap R (FractionRing R)
  obtain ⟨d, l, p, g⟩ := ᾓ v
  have c : f d ≠ 0 := by aesop
  have b : f ∘ p = f d • v := by
    funext i
    exact g i
  refine ⟨p, ?_, ?_⟩
  · intro a
    apply h
    funext i
    have j : f d * v i = 0 := by
      rw [← g i, a]
      exact map_zero f
    exact (mul_eq_zero.1 j).resolve_left c
  · funext k
    apply IsFractionRing.injective R (FractionRing R)
    rw [RingHom.map_mulVec, b, Matrix.mulVec_smul, e]
    simp
lemma ῴ {K ι κ : Type*} [Field K] [ŀ ι]
    (A : Matrix κ ι (ĩ K)) (p : ι → ĩ K)
    (a : A.mulVec p = 0) (s : K) :
    (A.map (Ö s)).mulVec (λ i ↦ (p i).eval s) = 0 := by
  funext k
  have h := RingHom.map_mulVec (Ö s) A p k
  aesop
lemma ῆ {K : Type*} [Field K] [Infinite K]
    (E : Finset K) (d : ĩ K) (b : d ≠ 0) :
    ∃ s : K, s ∉ E ∧ d.eval s ≠ 0 := by
  obtain ⟨s, a⟩ := (E.finite_toSet.union (Polynomial.finite_setOfPred_isRoot b)).exists_notMem
  exact ⟨s, λ h ↦ a (Or.inl h), λ h ↦ a (Or.inr h)⟩
lemma Ἒ
    {K : Type*} [Field K] [Infinite K]
    {ι κ : Type*} [ŀ ι] [ŀ κ] [ĝ ι] [ĝ κ]
    (A : Matrix κ ι (ĩ K)) (E : Finset K)
    (a : ∀ s ∉ E, ∃ v : ι → K, v ≠ 0 ∧
      (A.map (Ö s)).mulVec v = 0) :
    ∃ v : ι → FractionRing (ĩ K), v ≠ 0 ∧
      (A.map (algebraMap (ĩ K) (FractionRing (ĩ K)))).mulVec v = 0 := by
  by_contra e
  have j : ð
      (A.map (algebraMap (ĩ K) (FractionRing (ĩ K)))).mulVec := by
    have i : LinearMap.ker
        (Matrix.mulVecLin (A.map (algebraMap (ĩ K)
          (FractionRing (ĩ K))))) = ⊥ := by
      apply Matrix.ker_mulVecLin_eq_bot_iff.2
      intro v o
      by_contra l
      exact e ⟨v, l, o⟩
    exact LinearMap.ker_eq_bot.1 i
  obtain ⟨d, q, D, m⟩ := ᾥ A j
  obtain ⟨s, k, p⟩ := ῆ E d q
  obtain ⟨v, o, n⟩ := a s k
  let c := Ö s
  have b : D.map c * A.map c = d.eval s • (1 : Matrix ι ι K) := by
    have h := congrArg (λ M : Matrix ι ι (ĩ K) ↦ M.map c) m
    rw [Matrix.map_mul (f := c), ᾊ] at h
    exact h
  have g :=  by
    calc
      d.eval s • v = (d.eval s • (1 : Matrix ι ι K)).mulVec v := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (D.map c * A.map c).mulVec v := by rw [b]
      _ = (D.map c).mulVec ((A.map c).mulVec v) :=
        (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [n, Matrix.mulVec_zero]
  aesop
lemma ἣ
    {K : Type*} [Field K] [Infinite K]
    {ι κ : Type*} [ŀ ι] [ŀ κ] [ĝ ι] [ĝ κ]
    (A : Matrix κ ι (ĩ K)) (E : Finset K)
    (a : ∀ s ∉ E, ∃ v : ι → K, v ≠ 0 ∧
      (A.map (Ö s)).mulVec v = 0) :
    ∃ p : ι → ĩ K, p ≠ 0 ∧ A.mulVec p = 0 := by
  obtain ⟨v, c, b⟩ := Ἒ A E a
  exact 𝒷 A v c b
lemma Ἦ
    {K : Type*} [Field K] [Infinite K]
    {ι κ : Type*} [ŀ ι] [ŀ κ] [ĝ ι] [ĝ κ]
    (A : Matrix κ ι (ĩ K)) (E : Finset K)
    (a : ∀ s ∉ E, ∃ v : ι → K, v ≠ 0 ∧
      (A.map (Ö s)).mulVec v = 0) :
    ∃ q : ι → ĩ K, (∃ i, (q i).coeff 0 ≠ 0) ∧ A.mulVec q = 0 := by
  obtain ⟨p, e, d⟩ := ἣ A E a
  obtain ⟨n, q, _, b, c⟩ := 𝒜 A p e d
  exact ⟨q, b, c⟩
lemma Ὑ {x y : ℝ} (l : 0 < x) (j : x < 1)
    (i : 0 < y) (h : y < 1) (k : ℤ) (m : x - y = k) : x = y := by
  have f : (-1 : ℝ) < (k : ℝ) := by linarith
  have g : (k : ℝ) < 1 := by linarith
  have d : (-1 : ℤ) < k := by exact_mod_cast f
  have e : k < (1 : ℤ) := by exact_mod_cast g
  have b : 0 ≤ k := by simpa using Int.add_one_le_iff.2 d
  have a : k ≤ 0 := Int.lt_add_one_iff.1 e
  have c : k = 0 := le_antisymm a b
  rw [c, Int.cast_zero] at m
  linarith
lemma 𝒥 {a δ : ℝ} (e : 0 < a) (d : a < 1)
    (hδa : δ ≤ a) (hδ1 : δ ≤ 1 - a) (k : ℤ) : δ ≤ |(k : ℝ) - a| := by
  by_cases c : k ≤ 0
  · have b : (k : ℝ) ≤ 0 := by exact_mod_cast c
    rw [abs_of_nonpos (by linarith : (k : ℝ) - a ≤ 0)]
    linarith
  · have b : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    rw [abs_of_nonneg (by linarith : 0 ≤ (k : ℝ) - a)]
    linarith
lemma ᾎ {R L : ℝ} (d : 0 < R) (e : 2 * R < |L|)
    (k : ℤ) (c : |(k : ℝ) * L| < 2 * R) : k = 0 := by
  rw [abs_mul] at c
  have a : |(k : ℝ)| < 1 := by nlinarith
  have b :=  by exact_mod_cast a
  grind
lemma 𝒶 {R : ℝ} {x y : ℂ} (c : ‖x‖ < R) (b : ‖y‖ < R) :
    |(y - x).re| < 2 * R ∧ |(y - x).im| < 2 * R := by
  have a : ‖y - x‖ < 2 * R := lt_of_le_of_lt (norm_sub_le y x) (by linarith)
  exact ⟨(Complex.abs_re_le_norm _).trans_lt a,
    (Complex.abs_im_le_norm _).trans_lt a⟩
lemma ῗ {R L : ℝ} (i : 0 < R)
    (h : R < Ł / 2) (o : 2 * R < |L|) {x y : ℂ}
    (l : ‖x‖ < R) (j : ‖y‖ < R) (a b : ℤ)
    (k : y - x = (a : ℂ) * (L : ℂ) + (b : ℂ) * (2 * Ł * Complex.I)) :
    a = 0 ∧ b = 0 ∧ y = x := by
  obtain ⟨f, g⟩ := 𝒶 l j
  have d : (y - x).re = (a : ℝ) * L := by aesop
  have e : (y - x).im = (b : ℝ) * (2 * Ł) := by aesop
  have n := ᾎ i o a (d ▸ f)
  have c : 2 * R < |2 * Ł| := by grind
  have m := ᾎ i c b (e ▸ g)
  refine ⟨n, m, ?_⟩
  apply sub_eq_zero.1
  aesop
def Ĥ (τ : ℝ) (hτ : 0 < τ) : ℂˣ :=
  Units.mk0 (τ : ℂ) (by exact_mod_cast ne_of_gt hτ)
def Ĵ (τ s : ℝ) : ℂˣ :=
  Units.mk0 (Complex.exp ((s * Real.log τ : ℝ) : ℂ)) (Complex.exp_ne_zero _)
def ģ (τ a : ℝ) (x : ℂ) : ℂˣ :=
  Units.mk0 (Complex.exp ((a * Real.log τ : ℝ) : ℂ) * Complex.exp x)
    (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
def ϒ (τ : ℝ) (hτ : 0 < τ) (a : ℝ) (x : ℂ) :
    ϖ (Ĥ τ hτ) :=
  Ď (Ĥ τ hτ) (ģ τ a x)
lemma ϻ {τ : ℝ} (hτ : 0 < τ) (x y : ℂ) (a : ℤ)
    (h : Complex.exp y = (τ : ℂ) ^ a * Complex.exp x) :
    ∃ b : ℤ, y - x = (a : ℂ) * (Ĺ τ : ℂ) +
      (b : ℂ) * (2 * Ł * Complex.I) := by
  have c : Complex.exp y = Complex.exp ((a : ℂ) * (Ĺ τ : ℂ) + x) := by
    rw [Ĉ, Complex.exp_int_mul, ← Complex.ofReal_exp, Real.exp_log hτ]
    exact h
  obtain ⟨b, d⟩ := Complex.exp_eq_exp_iff_exists_int.1 c
  grind
lemma ἓ {τ R : ℝ} (hτ : 0 < τ) (m : 0 < R)
    (e : R < Ł / 2) (d : 2 * R < |Ĺ τ|) (f : ℝ) :
    Set.InjOn (ϒ τ hτ f) {x : ℂ | ‖x‖ < R} := by
  intro x i y h g
  have c : ϓ (Ĥ τ hτ)
      (ģ τ f x) (ģ τ f y) := Quotient.exact g
  obtain ⟨a, l⟩ := (ĳ _ _ _).1 c
  have j : Complex.exp y = (τ : ℂ) ^ a * Complex.exp x := by
    apply mul_left_cancel₀ (ã ((f * Ĺ τ : ℝ) : ℂ))
    simpa only [ģ, Ĥ, đ, ı, mul_left_comm] using l
  obtain ⟨b, k⟩ := ϻ hτ x y a j
  exact (ῗ m e d i h a b k).2.2.symm
lemma ᾠ {τ R δ d c : ℝ} (hτ : 0 < τ)
    (l : 0 < d - c) (k : d - c < 1)
    (hδa : δ ≤ d - c) (hδ1 : δ ≤ 1 - (d - c))
    (g : R < δ * |Ĺ τ|) {x : ℂ} (n : ‖x‖ < R) :
    ϒ τ hτ d x ≠
      Ď (Ĥ τ hτ) (Ĵ τ c) := by
  intro p
  have e : ϓ (Ĥ τ hτ)
      (ģ τ d x) (Ĵ τ c) := Quotient.exact p
  obtain ⟨a, r⟩ := (ĳ _ _ _).1 e
  have i : Complex.exp ((c * Ĺ τ : ℝ) : ℂ) =
      (τ : ℂ) ^ a * Complex.exp (((d * Ĺ τ : ℝ) : ℂ) + x) := by
    simpa only [ģ, Ĥ, Ĵ, đ, Ĉ] using r
  obtain ⟨b, q⟩ := ϻ hτ
    (((d * Ĺ τ : ℝ) : ℂ) + x) ((c * Ĺ τ : ℝ) : ℂ) a i
  have o : c * Ĺ τ - (d * Ĺ τ + x.re) = (a : ℝ) * Ĺ τ := by
    simpa using congrArg Complex.re q
  have f : x.re = ((-a : ℤ) - (d - c)) * Ĺ τ := by grind
  have h := 𝒥 l k hδa hδ1 (-a)
  have m : δ * |Ĺ τ| ≤ |x.re| := by
    rw [f, abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  have j := (Complex.abs_re_le_norm x).trans_lt n
  linarith
def ź (b : ℝ) (a : Fin 9 → ℝ) : Finset ℝ := Finset.univ.image (λ i ↦ min (b - a i) (1 - (b - a i)))
lemma ϣ (b : ℝ) (a : Fin 9 → ℝ) :
    (ź b a).Nonempty := ⟨_, Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩⟩
def Ϝ (b : ℝ) (a : Fin 9 → ℝ) : ℝ :=
  (ź b a).min' (ϣ b a)
lemma 𝒢 (b : ℝ) (a : Fin 9 → ℝ)
    (h : ∀ i, 0 < b - a i ∧ b - a i < 1) : 0 < Ϝ b a := by
  have c := Finset.min'_mem (ź b a) (ϣ b a)
  obtain ⟨i, _, d⟩ := Finset.mem_image.1 c
  change 0 < (ź b a).min' _
  grind
lemma ᾍ (b : ℝ) (a : Fin 9 → ℝ) (i : Fin 9) :
    Ϝ b a ≤ b - a i ∧ Ϝ b a ≤ 1 - (b - a i) := by
  have d : min (b - a i) (1 - (b - a i)) ∈ ź b a :=
    Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  have c : Ϝ b a ≤ min (b - a i) (1 - (b - a i)) :=
    Finset.min'_le _ _ d
  grind
lemma Ō {τ : ℝ} (hτ : 0 < τ) (s : ℝ) :
    (Ĵ τ s : ℂ) = ((τ ^ s : ℝ) : ℂ) := by
  simp [Ĵ, Units.val_mk0, Real.rpow_def_of_pos hτ, Complex.ofReal_exp]
  ring_nf
lemma ώ {τ : ℝ} (hτ : 0 < τ) (a : ℝ) (x : ℂ) :
    (ģ τ a x : ℂ) = ((τ ^ a : ℝ) : ℂ) * Complex.exp x := by
  change (Ĵ τ a : ℂ) * Complex.exp x = _
  rw [Ō hτ]
section
variable {R : Type*} [CommMonoid R]
section
variable [TopologicalSpace R] [TopologicalSpace Rˣ]
  [IsTopologicalGroup Rˣ] [ContinuousSMul Rˣ R]
end
end
lemma Ο {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) :
    Set.InjOn (λ s : ℝ ↦ Ď (Ĥ τ hτ) (Ĵ τ s))
      (Set.Ioo 0 1) := by
  intro x g y f e
  have c := Quotient.exact e
  obtain ⟨a, l⟩ := (ĳ _ _ _).1 c
  have j : Complex.exp ((y * Ĺ τ : ℝ) : ℂ) =
      (τ : ℂ) ^ a * Complex.exp ((x * Ĺ τ : ℝ) : ℂ) := by
    simpa only [Ĥ, Ĵ, đ] using l
  obtain ⟨b, k⟩ := ϻ hτ
    ((x * Ĺ τ : ℝ) : ℂ) ((y * Ĺ τ : ℝ) : ℂ) a j
  have i : y * Ĺ τ - x * Ĺ τ = (a : ℝ) * Ĺ τ := by
    simpa using congrArg Complex.re k
  have h := ne_of_lt (Real.log_neg hτ hτ1)
  have d : y - x = (a : ℝ) := by grind
  exact (Ὑ f.1 f.2 g.1 g.2 a d).symm
def ϲ (τ b : ℝ) (a : Fin 9 → ℝ) {q : ℕ} (ξ : Fin q → ℂ) :
    Fin (9 + q) → ℂˣ :=
  λ t ↦ Sum.elim (λ i ↦ Ĵ τ (a i)) (λ j ↦ ģ τ b (ξ j))
    ((finSumFinEquiv : Fin 9 ⊕ Fin q ≃ Fin (9 + q)).symm t)
def Ŷ (τ : ℝ) (hτ : 0 < τ) (b : ℝ) (a : Fin 9 → ℝ)
    {q : ℕ} (ξ : Fin q → ℂ) : Fin (9 + q) → ϖ (Ĥ τ hτ) :=
  λ t ↦ Ď (Ĥ τ hτ) (ϲ τ b a ξ t)
@[simp] lemma ᾕ (τ b : ℝ) (a : Fin 9 → ℝ)
    {q : ℕ} (ξ : Fin q → ℂ) (i : Fin 9) :
    ϲ τ b a ξ (finSumFinEquiv (Sum.inl i)) = Ĵ τ (a i) := by
  simp [ϲ]
@[simp] lemma ᾔ (τ a : ℝ) (b : Fin 9 → ℝ)
    {q : ℕ} (ξ : Fin q → ℂ) (i : Fin q) :
    ϲ τ a b ξ (finSumFinEquiv (Sum.inr i)) = ģ τ a (ξ i) := by
  simp [ϲ]
@[simp] lemma Ὺ (τ : ℝ) (hτ : 0 < τ) (b : ℝ) (a : Fin 9 → ℝ)
    {q : ℕ} (ξ : Fin q → ℂ) (i : Fin 9) :
    Ŷ τ hτ b a ξ (finSumFinEquiv (Sum.inl i)) =
      Ď (Ĥ τ hτ) (Ĵ τ (a i)) := by
  unfold Ŷ
  rw [ᾕ]
@[simp] lemma Ῡ (τ : ℝ) (hτ : 0 < τ) (a : ℝ) (b : Fin 9 → ℝ)
    {q : ℕ} (ξ : Fin q → ℂ) (i : Fin q) :
    Ŷ τ hτ a b ξ (finSumFinEquiv (Sum.inr i)) = ϒ τ hτ a (ξ i) := by
  unfold Ŷ ϒ
  rw [ᾔ]
lemma ᾜ (τ : ℝ) (hτ : 0 < τ) (b : ℝ) (a : Fin 9 → ℝ)
    {q : ℕ} (ξ : Fin q → ℂ) (t : Fin (9 + q)) :
    Ŷ τ hτ b a ξ t =
      Sum.elim (λ i : Fin 9 ↦ Ď (Ĥ τ hτ) (Ĵ τ (a i)))
        (λ j : Fin q ↦ ϒ τ hτ b (ξ j))
        ((finSumFinEquiv : Fin 9 ⊕ Fin q ≃ Fin (9 + q)).symm t) := by
  unfold Ŷ ϲ
  cases (finSumFinEquiv : Fin 9 ⊕ Fin q ≃ Fin (9 + q)).symm t <;> rfl
lemma Ύ {τ R : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (h : Fin 9 → ℝ) (p : ð h)
    (c : ∀ i, 0 < h i ∧ h i < 1 / 2)
    (r : 0 < R) (o : R < Ł / 2) (n : 2 * R < |Ĺ τ|)
    (g : R < Ϝ (1 / 2) h * |Ĺ τ|)
    {q : ℕ} (ξ : Fin q → ℂ) (hξ : ð ξ) (hξR : ∀ j, ‖ξ j‖ < R) :
    ð (Ŷ τ hτ (1 / 2) h ξ) := by
  have k : ð (λ i : Fin 9 =>
      Ď (Ĥ τ hτ) (Ĵ τ (h i))) := by
    intro i j l
    apply p
    exact Ο hτ hτ1
      ⟨(c i).1, by linarith [(c i).2]⟩
      ⟨(c j).1, by linarith [(c j).2]⟩ l
  have f : ð (λ j : Fin q ↦ ϒ τ hτ (1 / 2) (ξ j)) := by
    intro i j l
    exact hξ (ἓ hτ r o n (1 / 2) (hξR i) (hξR j) l)
  have d : ∀ i : Fin 9, ∀ j : Fin q,
      ϒ τ hτ (1 / 2) (ξ j) ≠
        Ď (Ĥ τ hτ) (Ĵ τ (h i)) := by
    intro i j
    have s := c i
    exact ᾠ hτ (by linarith) (by linarith)
      (ᾍ (1 / 2) h i).1 (ᾍ (1 / 2) h i).2 g (hξR j)
  have m : ð (Sum.elim
      (λ i : Fin 9 ↦ Ď (Ĥ τ hτ) (Ĵ τ (h i)))
      (λ j : Fin q ↦ ϒ τ hτ (1 / 2) (ξ j))) := by
    intro a b e
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (k e)
      | inr j => exact False.elim (d i j e.symm)
    | inr i =>
      cases b with
      | inl j => exact False.elim (d j i e)
      | inr j => exact congrArg Sum.inr (f e)
  intro a b e
  apply (finSumFinEquiv : Fin 9 ⊕ Fin q ≃ Fin (9 + q)).symm.injective
  apply m
  simpa only [ᾜ] using e
lemma Θ {τ γ : ℂ} {n : ℤ}
    (f : Į τ n γ) {z : ℂ} (a : z ≠ 0) :
    Ĩ ℂ f.1 z := by
  have c : DifferentiableOn ℂ f.1 {w : ℂ | w ≠ 0} :=
    λ w b ↦ (f.2.2.1 w b).differentiableWithinAt
  exact c.analyticAt (isOpen_ne.mem_nhds a)
def ò (τ z : ℂ) : ℂ :=
  ∏' n : ℕ, (1 - τ ^ n * z)
def Ā (τ z : ℂ) : ℂ :=
  ò τ z * ò τ (τ * z⁻¹)
lemma Ῥ {τ : ℂ} (hτ : ‖τ‖ < 1) (z : ℂ) :
    Multipliable (λ n : ℕ ↦ 1 - τ ^ n * z) := by
  simpa only [mul_neg, sub_eq_add_neg] using
    Complex.multipliable_one_add_of_summable
      ((summable_geometric_of_norm_lt_one hτ).mul_right (-z))
lemma ϴ {τ : ℂ} (hτ : ‖τ‖ < 1) (z : ℂ) :
    ò τ z = (1 - z) * ò τ (τ * z) := by
  have a : Multipliable (λ n : ℕ ↦ 1 - τ ^ (n + 1) * z) := by
    simpa only [Ļ, ı] using Ῥ hτ (τ * z)
  simpa only [ò, pow_zero, one_mul, Ļ, ı] using
    tprod_eq_zero_mul' (f := λ n : ℕ ↦ 1 - τ ^ n * z) a
lemma ϵ {τ z : ℂ} (hτ : ‖τ‖ < 1)
    (hτ0 : τ ≠ 0) (c : z ≠ 0) :
    Ā τ (τ * z) = -z⁻¹ * Ā τ z := by
  have a : τ * (τ * z)⁻¹ = z⁻¹ := by grind
  have b : 1 - z⁻¹ = -z⁻¹ * (1 - z) := by grind
  unfold Ā
  rw [a, ϴ hτ z⁻¹, b]
  calc
    ò τ (τ * z) * ((-z⁻¹ * (1 - z)) * ò τ (τ * z⁻¹)) =
        -z⁻¹ * (((1 - z) * ò τ (τ * z)) *
          ò τ (τ * z⁻¹)) := by ac_rfl
    _ = -z⁻¹ * (ò τ z * ò τ (τ * z⁻¹)) := by
      rw [← ϴ hτ z]
lemma ᾝ {τ a z : ℂ} (hτ : ‖τ‖ < 1)
    (hτ0 : τ ≠ 0) (c : a ≠ 0) (b : z ≠ 0) :
    Ā τ ((τ * z) / a) = (-a) * z⁻¹ * Ā τ (z / a) := by
  simpa only [div_eq_mul_inv, ı, mul_inv_rev, inv_inv, neg_mul] using
    ϵ hτ hτ0 (Ġ b c)
lemma Μ {τ : ℂ} (hτ : ‖τ‖ < 1) (z : ℂ)
    (c : ∀ n : ℕ, 1 - τ ^ n * z ≠ 0) : ò τ z ≠ 0 := by
  have a : Summable (λ n : ℕ ↦ ‖-(τ ^ n * z)‖) := by
    simpa only [norm_neg, norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (Ģ τ) hτ).mul_right ‖z‖
  have b : ∀ n : ℕ, 1 + -(τ ^ n * z) ≠ 0 := by omega
  simpa only [ò, sub_eq_add_neg] using
    tprod_one_add_ne_zero_of_summable b a
lemma Ű {τ : ℂ} (hτ : ‖τ‖ < 1) (z : ℂ) :
    ò τ z = 0 ↔ ∃ n : ℕ, τ ^ n * z = 1 := by
  constructor
  · intro b
    by_contra c
    have a : ∀ n : ℕ, 1 - τ ^ n * z ≠ 0 := by
      intro n a
      apply c
      exact ⟨n, (sub_eq_zero.1 a).symm⟩
    exact Μ hτ z a b
  · rintro ⟨n, a⟩
    exact tprod_of_exists_eq_zero (f := λ n : ℕ ↦ 1 - τ ^ n * z)
      ⟨n, by change 1 - τ ^ n * z = 0; rw [a, sub_self]⟩
lemma Ϛ {τ : ℂ} (hτ : ‖τ‖ < 1) (z : ℂ) :
    Ā τ z = 0 ↔
      (∃ n : ℕ, τ ^ n * z = 1) ∨ (∃ n : ℕ, τ ^ n * (τ * z⁻¹) = 1) := by
  rw [Ā, mul_eq_zero, Ű hτ z,
    Ű hτ (τ * z⁻¹)]
lemma Ἅ {α : Type*} [TopologicalSpace α]
    {τ : ℂ} (hτ : ‖τ‖ < 1) {K : Set α} (h : IsCompact K)
    (g : α → ℂ) (c : ContinuousOn g K) (R : ℝ)
    (f : ∀ x ∈ K, ‖g x‖ ≤ R) :
    HasProdUniformlyOn (λ (n : ℕ) x ↦ 1 - τ ^ n * g x)
      (λ x ↦ ò τ (g x)) K := by
  have b : Summable (λ n : ℕ ↦ ‖τ‖ ^ n * R) :=
    (summable_geometric_of_lt_one (Ģ τ) hτ).mul_right R
  have e : ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, ‖-(τ ^ n * g x)‖ ≤ ‖τ‖ ^ n * R := Eventually.of_forall λ n x a ↦ by
      rw [norm_neg, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (f x a) (pow_nonneg (Ģ τ) n)
  have d : ∀ n : ℕ, ContinuousOn (λ x ↦ -(τ ^ n * g x)) K :=
    λ n ↦ (continuousOn_const.mul c).neg
  simpa only [sub_eq_add_neg, ò] using
    Summable.hasProdUniformlyOn_nat_one_add h b e d
lemma Ἆ {τ : ℂ} (hτ : ‖τ‖ < 1) :
    HasProdLocallyUniformlyOn (λ (n : ℕ) (z : ℂ) ↦ 1 - τ ^ n * z)
      (ò τ) Set.univ := by
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _ a
  obtain ⟨R, b⟩ := a.isBounded.exists_norm_le
  exact Ἅ hτ a (λ z ↦ z)
    continuousOn_id R b
lemma ᾇ {τ : ℂ} (hτ : ‖τ‖ < 1) :
    Differentiable ℂ (ò τ) := by
  have hlim := (Ἆ hτ).tendstoLocallyUniformlyOn_finsetRange
  have hd : ∀ N : ℕ, DifferentiableOn ℂ
      (λ z ↦ ∏ n ∈ ė N, (1 - τ ^ n * z)) Set.univ := by
    intro N
    exact DifferentiableOn.fun_finsetProd λ n _ ↦
      (differentiableOn_const (1 : ℂ)).sub ((differentiableOn_const (τ ^ n)).mul differentiableOn_id)
  exact differentiableOn_univ.1
    (hlim.differentiableOn (Eventually.of_forall hd) isOpen_univ)
lemma Ň {τ z : ℂ} (hτ : ‖τ‖ < 1) (b : z ≠ 0) :
    Ă ℂ (Ā τ) z := by
  have a := ᾇ hτ
  exact (a z).mul ((a (τ * z⁻¹)).fun_comp' z
    ((Ø τ).mul (differentiableAt_inv b)))
lemma Ἄ {τ : ℂ} (hτ : ‖τ‖ < 1) :
    ò τ τ ≠ 0 := by
  apply Μ hτ τ
  intro n b
  have c : τ ^ (n + 1) = 1 := by grind
  have a : ‖τ ^ (n + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (Ģ τ) hτ (Nat.succ_ne_zero n)
  aesop
lemma Ἇ {τ : ℂ} (hτ : ‖τ‖ < 1) :
    ĭ (Ā τ) (-(ò τ τ) ^ 2) 1 := by
  have b := ᾇ hτ
  have c : Ă ℂ
      (λ z : ℂ ↦ ò τ (τ * z) * ò τ (τ * z⁻¹)) 1 :=
    ((b (τ * 1)).fun_comp' 1 ((Ø τ).mul differentiableAt_id)).mul
      ((b (τ * (1 : ℂ)⁻¹)).fun_comp' 1
        ((Ø τ).mul (differentiableAt_inv one_ne_zero)))
  have a : Ā τ = λ z : ℂ ↦
      (1 - z) * (ò τ (τ * z) * ò τ (τ * z⁻¹)) := by
    funext z
    rw [Ā, ϴ hτ z]
    exact ı _ _ _
  rw [a]
  apply (((hasDerivAt_id' (x := (1 : ℂ))).const_sub 1).mul c.hasDerivAt).congr_deriv
  ring_nf
lemma Ν {τ : ℂ} (hτ : ‖τ‖ < 1) :
    deriv (Ā τ) 1 ≠ 0 := by
  rw [(Ἇ hτ).deriv]
  exact neg_ne_zero.2 (Ğ 2 (Ἄ hτ))
lemma ϙ {τ z : ℂ} (hτ : ‖τ‖ < 1)
    (hτ0 : τ ≠ 0) (a : z ≠ 0) :
    Ā τ z = 0 ↔
      (∃ n : ℕ, z = (τ ^ n)⁻¹) ∨ (∃ n : ℕ, z = τ ^ (n + 1)) := by
  rw [Ϛ hτ z]
  constructor
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · exact Or.inl ⟨n, ((mul_eq_one_iff_inv_eq₀ (Ğ n hτ0)).1 hn).symm⟩
    · have b : τ ^ (n + 1) * z⁻¹ = 1 := by
        simpa only [Ļ, ı] using hn
      exact Or.inr ⟨n, ((mul_inv_eq_one₀ a).1 b).symm⟩
  · grind
lemma ŋ {τ z : ℂ} (hτ : ‖τ‖ < 1)
    (hτ0 : τ ≠ 0) (a : z ≠ 0) :
    Ā τ z = 0 ↔ ∃ k : ℤ, z = τ ^ k := by
  rw [ϙ hτ hτ0 a]
  constructor
  · rintro (⟨n, hn⟩ | ⟨n, hn⟩)
    · exact ⟨-(n : ℤ), by simpa only [zpow_neg, Ė] using hn⟩
    · exact ⟨((n + 1 : ℕ) : ℤ), by simpa only [Ė] using hn⟩
  · rintro ⟨k, rfl⟩
    cases k with
    | ofNat n =>
      cases n with
      | zero => exact Or.inl ⟨0, by simp⟩
      | succ n => exact Or.inr ⟨n, Ė τ (n + 1)⟩
    | negSucc n => exact Or.inl ⟨n + 1, by simp [zpow_negSucc]⟩
lemma š {τ a z : ℂ} (hτ : ‖τ‖ < 1)
    (hτ0 : τ ≠ 0) (c : a ≠ 0) (b : z ≠ 0) :
    Ā τ (z / a) = 0 ↔ ∃ k : ℤ, z = a * τ ^ k := by
  rw [ŋ hτ hτ0 (Ġ b c)]
  grind
lemma Κ {τ : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0)
    (k : ℤ) : Ā τ (τ ^ k) = 0 :=
  (ŋ hτ hτ0 (Ę k hτ0)).2 ⟨k, rfl⟩
lemma ἑ {τ z : ℂ} (hτ : ‖τ‖ < 1)
    (hτ0 : τ ≠ 0) (a : z ≠ 0) (b : Ā τ z = 0) :
    deriv (Ā τ) (τ * z) * τ = -z⁻¹ * deriv (Ā τ) z := by
  have f := (Ň hτ (ğ hτ0 a)).hasDerivAt.comp z
    (hasDerivAt_const_mul τ (x := z))
  have e := (hasDerivAt_inv a).neg.mul
    (Ň hτ a).hasDerivAt
  have c : (λ w : ℂ ↦ Ā τ (τ * w)) =ᶠ[𝓝 z]
      (λ w : ℂ ↦ -w⁻¹ * Ā τ w) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds a) λ w d ↦
      ϵ hτ hτ0 d
  have g := (f.congr_of_eventuallyEq c.symm).unique e
  aesop
lemma Ξ {τ z : ℂ} (hτ : ‖τ‖ < 1)
    (hτ0 : τ ≠ 0) (b : z ≠ 0) (a : Ā τ z = 0) :
    deriv (Ā τ) (τ * z) ≠ 0 ↔ deriv (Ā τ) z ≠ 0 := by
  have c := ἑ hτ hτ0 b a
  grind
lemma ἐ {τ : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0)
    (n : ℕ) : deriv (Ā τ) (τ ^ n) ≠ 0 := by
  induction n with
  | zero => simpa only [pow_zero] using Ν hτ
  | succ n ih =>
    have a :=  by
      simpa only [Ė] using Κ hτ hτ0 (n : ℤ)
    have b := (Ξ hτ hτ0 (Ğ n hτ0) a).2 ih
    simpa only [pow_succ', Nat.succ_eq_add_one] using b
lemma ἒ {τ : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0)
    (n : ℕ) : deriv (Ā τ) ((τ ^ n)⁻¹) ≠ 0 := by
  induction n with
  | zero => simpa only [pow_zero, inv_one] using Ν hτ
  | succ n ih =>
    have a : Ā τ ((τ ^ (n + 1))⁻¹) = 0 := by
      simpa only [zpow_neg, Ė] using
        Κ hτ hτ0 (-((n + 1 : ℕ) : ℤ))
    have b : τ * (τ ^ (n + 1))⁻¹ = (τ ^ n)⁻¹ := by grind
    have c : deriv (Ā τ) (τ * (τ ^ (n + 1))⁻¹) ≠ 0 := by
      rwa [b]
    exact (Ξ hτ hτ0
      (inv_ne_zero (Ğ (n + 1) hτ0)) a).1 c
lemma Ι {τ z : ℂ} (hτ : ‖τ‖ < 1)
    (hτ0 : τ ≠ 0) (b : z ≠ 0) (a : Ā τ z = 0) :
    deriv (Ā τ) z ≠ 0 := by
  obtain ⟨k, rfl⟩ := (ŋ hτ hτ0 b).1 a
  cases k with
  | ofNat n =>
    simpa using ἐ hτ hτ0 n
  | negSucc n =>
    simpa using ἒ hτ hτ0 (n + 1)
def ý {ι : Type*} [Fintype ι] (τ : ℂ) (a : ι → ℂ)
    (z : ℂ) : ℂ := ∏ i, Ā τ (z / a i)
lemma Λ {τ a z : ℂ} (hτ : ‖τ‖ < 1)
    (c : a ≠ 0) (b : z ≠ 0) : Ă ℂ (λ w ↦ Ā τ (w / a)) z :=
  (Ň (τ := τ) (z := z / a) hτ (Ġ b c)).fun_comp' z
    ((differentiableAt_id (𝕜 := ℂ) (x := z)).div_const a)
lemma ŧ {ι : Type*} [ŀ ι]
    {τ : ℂ} {a : ι → ℂ} {z : ℂ} (hτ : ‖τ‖ < 1) (c : ∀ i, a i ≠ 0)
    (b : z ≠ 0) : Ă ℂ (ý τ a) z := DifferentiableAt.fun_finsetProd λ i _ ↦
    Λ hτ (c i) b
lemma Ŧ {ι : Type*} [Fintype ι]
    {τ : ℂ} {a : ι → ℂ} {z : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0)
    (c : ∀ i, a i ≠ 0) (b : z ≠ 0) :
    ý τ a z = 0 ↔ ∃ i, ∃ k : ℤ, z = a i * τ ^ k := by
  simp [ý, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    š hτ hτ0 (c _) b]
lemma Ἃ {τ a z : ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (b : a ≠ 0) (c : z ≠ 0)
    (e : Ā τ (z / a) = 0) :
    deriv (λ w ↦ Ā τ (w / a)) z ≠ 0 := by
  have d := (Ň hτ (Ġ c b)).hasDerivAt.comp z
    ((hasDerivAt_id z).div_const a)
  change ĭ (λ w ↦ Ā τ (w / a))
    (deriv (Ā τ) (z / a) * (1 / a)) z at d
  rw [d.deriv]
  exact ğ (Ι hτ hτ0 (Ġ c b) e)
    (Ġ one_ne_zero b)
lemma ὖ {ι : Type*} [ŀ ι]
    (f : ι → ℂ → ℂ) (z : ℂ) (d : ∀ i, Ă ℂ (f i) z)
    (i : ι) (k : f i z = 0) (h : deriv (f i) z ≠ 0)
    (a : ∀ j, j ≠ i → f j z ≠ 0) :
    deriv (λ w ↦ ∏ j, f j w) z ≠ 0 := by
  let g : ℂ → ℂ := λ w ↦ ∏ j ∈ Finset.univ.erase i, f j w
  have l : Ă ℂ g z :=
    DifferentiableAt.fun_finsetProd λ j _ ↦ d j
  have c : g z ≠ 0 := Finset.prod_ne_zero_iff.2 λ j b ↦
    a j (Finset.mem_erase.1 b).1
  have e : (λ w ↦ ∏ j, f j w) = (λ w ↦ f i w * g w) := by
    funext w
    exact (Finset.mul_prod_erase Finset.univ (λ j ↦ f j w) (Finset.mem_univ i)).symm
  aesop
lemma Ἲ {ι : Type*} {τ : ℂ} {a : ι → ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (e : ∀ i, a i ≠ 0)
    (b : Pairwise (λ i j ↦ ∀ k : ℤ, a i ≠ a j * τ ^ k))
    {z : ℂ} (d : z ≠ 0) {i j : ι} (c : i ≠ j)
    (m : Ā τ (z / a i) = 0) : Ā τ (z / a j) ≠ 0 := by
  intro h
  obtain ⟨k, g⟩ := (š hτ hτ0 (e i) d).1 m
  obtain ⟨l, f⟩ := (š hτ hτ0 (e j) d).1 h
  apply b c (l - k)
  apply mul_right_cancel₀ (Ę k hτ0)
  rw [← g, ı, ← zpow_add₀ hτ0, sub_add_cancel, ← f]
lemma χ {ι : Type*} [ŀ ι]
    {τ : ℂ} {a : ι → ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0)
    (f : ∀ i, a i ≠ 0)
    (b : Pairwise (λ i j ↦ ∀ k : ℤ, a i ≠ a j * τ ^ k))
    {z : ℂ} (d : z ≠ 0) (c : ý τ a z = 0) :
    deriv (ý τ a) z ≠ 0 := by
  obtain ⟨i, _, e⟩ := Finset.prod_eq_zero_iff.1 c
  exact ὖ (λ j w ↦ Ā τ (w / a j)) z
    (λ j ↦ Λ hτ (f j) d) i e
    (Ἃ hτ hτ0 (f i) d e)
    (λ j g ↦ Ἲ hτ hτ0 f b d g.symm e)
lemma Ὰ {ι : Type*} [ŀ ι]
    {τ : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (a : ι → ℂ) (c : ∀ i, a i ≠ 0)
    {z : ℂ} (b : z ≠ 0) :
    ý τ a (τ * z) =
      (∏ i, -a i) * z ^ (-(ę ι : ℤ)) * ý τ a z := by
  unfold ý
  simp_rw [ᾝ hτ hτ0 (c _) b]
  rw [Ñ, Ñ]
  simp
def Ÿ {ι : Type*} [Fintype ι]
    {τ : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (a : ι → ℂ) (c : ∀ i, a i ≠ 0) :
    Į τ (Fintype.card ι : ℤ) (∏ i, -a i) :=
  ᾉ hτ0 (ý τ a)
    (λ _ b ↦ ŧ hτ c b)
    (λ _ b ↦ Ὰ hτ hτ0 a c b)
@[simp] lemma Ϣ {ι : Type*} [ŀ ι]
    {τ : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (a : ι → ℂ) (c : ∀ i, a i ≠ 0)
    {z : ℂ} (b : z ≠ 0) :
    (Ÿ hτ hτ0 a c).1 z = ý τ a z := by
  change ą (ý τ a) z = ý τ a z
  exact ť _ b
lemma Ἱ {ι : Type*} [ŀ ι]
    {τ : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (a : ι → ℂ) (b : ∀ i, a i ≠ 0)
    {z : ℂ} (c : z ≠ 0) :
    (Ÿ hτ hτ0 a b).1 z = 0 ↔ ∃ i, ∃ k : ℤ, z = a i * τ ^ k := by
  rw [Ϣ hτ hτ0 a b c]
  exact Ŧ hτ hτ0 b c
@[simp] lemma 𝓁 {ι : Type*} [ŀ ι]
    {τ : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (a : ι → ℂ) (b : ∀ i, a i ≠ 0)
    (i : ι) : (Ÿ hτ hτ0 a b).1 (a i) = 0 :=
  (Ἱ hτ hτ0 a b (b i)).2 ⟨i, 0, by simp⟩
section
open Module
end
abbrev è (τ s : ℝ) : ℂ := ((τ ^ s : ℝ) : ℂ)
lemma Ž {τ : ℝ} (hτ : 0 < τ) (s : ℝ) : è τ s ≠ 0 :=
  Complex.ofReal_ne_zero.2 (ne_of_gt (Real.rpow_pos_of_pos hτ s))
lemma ᾴ {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (L : V →ₗ[K] K) (hL : L ≠ 0) :
    Function.Surjective L := by
  obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra hn
    apply hL
    apply LinearMap.ext
    intro v
    exact Classical.not_not.1 (λ h ↦ hn ⟨v, h⟩)
  intro c
  refine ⟨(c / L v) • v, ?_⟩
  aesop
lemma ὗ {K ι : Type*} [Field K]
    (u v : ι → K) (g : v ≠ 0)
    (e : ∀ a b, u a * v b - u b * v a = 0) :
    ∃ c : K, c • v = u := by
  obtain ⟨b, f⟩ : ∃ b, v b ≠ 0 := by
    by_contra d
    apply g
    funext b
    exact Classical.not_not.1 (λ f ↦ d ⟨b, f⟩)
  refine ⟨u b / v b, ?_⟩
  funext a
  simp
  grind
lemma ᾷ {K ι : Type*} [Field K]
    (u v : ι → K) (c : K) (d : c • v = u) (a b : ι) :
    u a * v b - u b * v a = 0 := by
  have f : c * v a = u a := congrFun d a
  have e : c * v b = u b := congrFun d b
  grind
lemma Ὕ {K ι : Type*} [Field K]
    (u v : ι → K) (e : u ≠ 0) (d : v ≠ 0)
    (h : ä K u e ≠ ä K v d) :
    ∃ a b, u a * v b - u b * v a ≠ 0 := by
  by_contra f
  have c : ∀ a b, u a * v b - u b * v a = 0 := by grind
  apply h
  exact (Projectivization.mk_eq_mk_iff' K u v e d).2
    (ὗ u v d c)
lemma ἢ {K ι : Type*} [Field K]
    (u v : ι → K) (g : u ≠ 0) (f : v ≠ 0) (a b : ι)
    (d : u a * v b - u b * v a ≠ 0) :
    ä K u g ≠ ä K v f := by
  intro e
  obtain ⟨c, h⟩ := (Projectivization.mk_eq_mk_iff' K u v g f).1 e
  exact d (ᾷ u v c h a b)
lemma ῡ (G : Ó)
    (p : Ï)
    (a : Î (MvPolynomial.pderiv 0 G) p ≠ 0 ∨
      Î (MvPolynomial.pderiv 1 G) p ≠ 0) :
    Function.Surjective (ó G p) := by
  apply ᾴ
    (ó G p).toLinearMap
  intro b
  rcases a with c | h1
  · have h := LinearMap.congr_fun b (1, 0)
    apply c
    simpa [ó] using h
  · have h := LinearMap.congr_fun b (0, 1)
    apply h1
    simpa [ó] using h
def ű {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1) (ξ : Fin 9 → ℝ) :=
  Ÿ
    (τ := (τ : ℂ))
    (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ] using hτone)
    (Complex.ofReal_ne_zero.2 hτ.ne')
    (λ i ↦ ((τ ^ ξ i : ℝ) : ℂ))
    (λ i ↦ Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hτ (ξ i)).ne')
section
variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
    [TopologicalSpace V] [T2Space V] [Zero V]
lemma Ὥ
    (f : 𝕜 → V) (x : 𝕜) (a : Finset 𝕜)
    (g : ě f x)
    (c : ∀ᶠ s in 𝓝 x, s ∉ a → f s = 0) : f x = 0 := by
  have h : ∀ᶠ s in 𝓝[≠] x, s ∉ a :=
    a.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite x)
  have b : ∀ᶠ s in 𝓝[≠] x, s ∉ a → f s = 0 :=
    c.filter_mono nhdsWithin_le_nhds
  have e : f =ᶠ[𝓝[≠] x] λ _ ↦ 0 :=
    (h.and b).mono λ s d ↦ d.2 d.1
  exact tendsto_nhds_unique_of_eventuallyEq
    (g.mono_left nhdsWithin_le_nhds) tendsto_const_nhds e
variable {E F : Type*}
    [î E] [Ĝ 𝕜 E]
    [î F] [Ĝ 𝕜 F]
lemma Ἶ
    (b : 𝕜 → E → F) (c : 𝕜 → E) (x : 𝕜)
    (a : Finset 𝕜) (m : Nat)
    (d : ∀ n < m,
      ě (λ s ↦ iteratedFDeriv 𝕜 n (b s) (c s)) x)
    (e : ∀ᶠ s in 𝓝 x, s ∉ a → ∀ n < m,
      iteratedFDeriv 𝕜 n (b s) (c s) = 0) :
    ∀ n < m, iteratedFDeriv 𝕜 n (b x) (c x) = 0 := by
  intro n f
  exact Ὥ
    (λ s ↦ iteratedFDeriv 𝕜 n (b s) (c s)) x a
    (d n f) (e.mono λ s g h ↦ g h n f)
end
section
variable {E F : Type*}
  [î E] [Ĝ ℂ E]
  [î F] [Ĝ ℂ F] [CompleteSpace F]
lemma ἥ
    {f : E → F} {x : E} {p : Ì ℂ E F} {n : ℕ}
    (c : ā f p x) (d : iteratedFDeriv ℂ n f x = 0) (v : E) :
    p n (λ _ ↦ v) = 0 := by
  obtain ⟨r, b⟩ := c
  have e := b.iteratedFDeriv_eq_sum_of_completeSpace (λ _ : Fin n ↦ v)
  have a :=  by
    simpa only [d, zero_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using e.symm
  have hz' : (n.factorial : ℂ) • p n (λ _ ↦ v) = 0 := by
    simpa only [Nat.cast_smul_eq_nsmul] using a
  exact (smul_eq_zero.1 hz').resolve_left (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))
lemma Ϗ
    {f : E → F} {x : E} (h : Ĩ ℂ f x) (m : ℕ)
    (e : ∀ n < m, iteratedFDeriv ℂ n f x = 0) :
    HAOAL f x m := by
  obtain ⟨p, r, c⟩ := h
  let q := λ n ↦ if n < m then 0 else p n
  have a : ∀ n, ‖q n‖ ≤ ‖p n‖ := by aesop
  have b : ∀ n v, q n (λ _ ↦ v) = p n (λ _ ↦ v) := by
    intro n v
    by_cases d : n < m
    · simp [q, d, ἥ
        c.hasFPowerSeriesAt (e n d) v]
    · simp [q, d]
  refine ⟨q, ⟨r, ?_⟩, ?_⟩
  · refine ⟨c.r_le.trans (FormalMultilinearSeries.radius_le_of_le a), c.r_pos, ?_⟩
    intro y g
    simpa only [b] using c.hasSum g
  · grind
end
section
variable {E F : Type*}
  [î E] [Ĝ ℂ E]
  [î F] [Ĝ ℂ F]
lemma ϐ {f : E → F} {x : E} {m : Nat}
    (b : HAOAL f x m) (c : ℂ) :
    HAOAL (c • f) x m := by
  obtain ⟨p, a, d⟩ := b
  refine ⟨c • p, a.const_smul, ?_⟩
  aesop
lemma ὸ (f : E → F) (x : E) (m : Nat)
    (c : ℂ) (b : c ≠ 0) :
    HAOAL (c • f) x m ↔
      HAOAL f x m := by
  constructor
  · intro h
    have a := ϐ h c⁻¹
    simpa only [smul_smul, inv_mul_cancel₀ b, one_smul] using a
  · intro h
    exact ϐ h c
lemma ό (f : E → ℂ) (x : E) (m : Nat)
    (c : ℂ) (a : c ≠ 0) :
    HAOAL (λ y ↦ c * f y) x m ↔
      HAOAL f x m :=
  ὸ f x m c a
end
section
open scoped ContDiff
variable {𝕜 P E F : Type*} [NontriviallyNormedField 𝕜]
    [î P] [Ĝ 𝕜 P]
    [î E] [Ĝ 𝕜 E]
    [î F] [Ĝ 𝕜 F]
lemma ὶ
    (a : P → E → F) (p : P × E)
    (e : ContDiffAt 𝕜 ∞ (Ć a) p) (n : Nat) :
    ContDiffAt 𝕜 ∞ (λ q : P × E ↦ iteratedFDeriv 𝕜 n (a q.1) q.2) p := by
  induction n with
  | zero =>
    simpa only [iteratedFDeriv_zero_eq_comp, ÿ,
      LinearIsometryEquiv.coe_coe'', Function.uncurry_def] using
      e.continuousLinearMap_comp
        ((continuousMultilinearCurryFin0 𝕜 E F).symm :
          F →L[𝕜] E [×0]→L[𝕜] F)
  | succ n d =>
    have b : ContDiffAt 𝕜 ∞
        (λ q : (P × E) × E ↦ (q.1.1, q.2)) (p, p.2) :=
      contDiffAt_fst.fst.prodMk contDiffAt_snd
    have c : ContDiffAt 𝕜 ∞
        (λ q : (P × E) × E ↦ iteratedFDeriv 𝕜 n (a q.1.1) q.2) (p, p.2) :=
      by
        have ih' : ContDiffAt 𝕜 ∞
            (λ q : P × E ↦ iteratedFDeriv 𝕜 n (a q.1) q.2) (p.1, p.2) := by
          simpa only [Prod.eta] using d
        simpa only [ÿ] using ih'.comp (p, p.2) b
    have f : ContDiffAt 𝕜 ∞
        (λ q : P × E ↦ fderiv 𝕜 (iteratedFDeriv 𝕜 n (a q.1)) q.2) p :=
      c.fderiv contDiffAt_snd (by simp)
    simpa only [iteratedFDeriv_succ_eq_comp_left, ÿ] using
      (continuousMultilinearCurryLeftEquiv 𝕜 (λ _ : Fin (n + 1) ↦ E) F).symm.contDiff.contDiffAt.comp
        p f
lemma ὺ [CompleteSpace F]
    (b : P → E → F) (a : P → E) (s₀ : P)
    (e : Ĩ 𝕜 (Ć b) (s₀, a s₀))
    (g : ě a s₀) (n : Nat) :
    ě (λ s ↦ iteratedFDeriv 𝕜 n (b s) (a s)) s₀ := by
  have c : ě
      (λ q : P × E ↦ iteratedFDeriv 𝕜 n (b q.1) q.2) (s₀, a s₀) :=
    (ὶ b (s₀, a s₀) e.contDiffAt n).continuousAt
  have d : ě (λ s : P ↦ (s, a s)) s₀ :=
    continuousAt_id.prodMk g
  simpa only [ÿ] using c.comp (f := λ s : P ↦ (s, a s)) d
lemma ύ [CompleteSpace F]
    (b : 𝕜 → E → F) (a : 𝕜 → E) (s₀ : 𝕜)
    (c : Finset 𝕜) (m : Nat)
    (e : Ĩ 𝕜 (Ć b) (s₀, a s₀))
    (f : ě a s₀)
    (d : ∀ᶠ s in nhds s₀, s ∉ c → ∀ n < m,
      iteratedFDeriv 𝕜 n (b s) (a s) = 0) :
    ∀ n < m, iteratedFDeriv 𝕜 n (b s₀) (a s₀) = 0 := Ἶ b a s₀ c m
    (λ n _ ↦ ὺ b a s₀ e f n) d
end
def ĵ (z : ℂ × Ï) : Ï := (z.2.1, z.1 * z.2.2)
def œ (I : Finset ℕ) (j : ℕ → ℕ)
    (R : ℕ → MvPolynomial (Fin 2) ℂ) (u : ℕ) (κ : Ï → Ï)
    (z : ℂ × Ï) : ℂ :=
  ∑ α ∈ I, z.1 ^ (α + j α - u) * z.2.2 ^ j α *
    Î (R α) (κ (ĵ z))
lemma Ὤ
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → Ó)
    (u : ℕ) (κ : Ï → Ï) (z : ℂ × Ï)
    (hκ : Ĩ ℂ κ (ĵ z)) :
    Ĩ ℂ (œ I j R u κ) z := by
  have c := (ContinuousLinearMap.fst ℂ ℂ Ï).analyticAt z
  have a := (ContinuousLinearMap.snd ℂ ℂ Ï).analyticAt z
  have b := ((Å).analyticAt z.2).comp a
  have e := hκ.comp ((λ z ↦ by
      have c := (ContinuousLinearMap.fst ℂ ℂ Ï).analyticAt z
      have a := (ContinuousLinearMap.snd ℂ ℂ Ï).analyticAt z
      have d := ((Ä).analyticAt z.2).comp a
      have b := ((Å).analyticAt z.2).comp a
      exact d.prod (c.mul b)) z)
  apply I.analyticAt_fun_sum
  intro α hα
  exact ((c.pow (α + j α - u)).mul (b.pow (j α))).mul
    ((Ţ (R α) (κ (ĵ z))).comp (f := κ ∘ ĵ) e)
lemma Ἣ
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → Ó)
    (u : ℕ) (a : ∀ α ∈ I, u ≤ α + j α)
    (G : Ó) (κ : Ï → Ï)
    (z : ℂ × Ï)
    (c : Î G (κ (ĵ z)) = z.1 * z.2.2) :
    (∑ α ∈ I, z.1 ^ α * Î G (κ (ĵ z)) ^ j α *
      Î (R α) (κ (ĵ z))) =
      z.1 ^ u * œ I j R u κ z := by
  unfold œ
  rw [č]
  apply ă rfl
  intro α hα
  have b := ù (a α hα)
  rw [c, ł]
  simp [← ı, ← Ń, b]
lemma ῒ
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → Ó)
    (u : ℕ) (c : ∀ α ∈ I, u ≤ α + j α)
    (κ : Ï → Ï) (q : Ï) :
    œ I j R u κ (0, q) =
      ∑ α ∈ I.filter (λ α ↦ α + j α = u),
        q.2 ^ j α * Î (R α) (κ (q.1, 0)) := by
  unfold œ
  rw [Finset.sum_filter]
  apply ă rfl
  intro α hα
  by_cases a : α + j α = u
  · simp [a, ĵ]
  · have b : 0 < α + j α - u := Nat.sub_pos_of_lt
      (lt_of_le_of_ne (c α hα) (Ne.symm a))
    simp [a, zero_pow (Nat.ne_of_gt b)]
def Ε (G : Ï → ℂ) (L : Ï →L[ℂ] ℂ)
    (p V : Ï) : ℂ → ℂ :=
  Function.update (λ s : ℂ ↦ s⁻¹ * G (p + s • V)) 0 (L V)
def Ŋ (G : Ï → ℂ) (L : Ï →L[ℂ] ℂ)
    (p V : Ï) (s : ℂ) : Ï :=
  ((p + s • V).1, Ε G L p V s)
lemma ῐ (G : Ï → ℂ)
    (L : Ï →L[ℂ] ℂ) (p V : Ï) :
    Ŋ G L p V 0 = (p.1, L V) := by
  simp [Ŋ, Ε]
lemma Ὡ
    (G : Ï → ℂ) (L : Ï →L[ℂ] ℂ) (p V : Ï)
    (c : ħ G L p) (a : G p = 0) :
    ě (Ŋ G L p V) 0 := by
  have b := continuousAt_update_same.2 (Ἧ G L p V c a)
  exact ((continuous_const.add (continuous_id.smul continuous_const)).fst.continuousAt).prodMk b
lemma ž
    (G : Ó) (L : Ï →L[ℂ] ℂ)
    (p V : Ï) (s : ℂ) (a : s ≠ 0) :
    ü s (Ŋ (Î G) L p V s) =
      ê G (p + s • V) := by
  ext <;> simp [ü, Ŋ, Ε,
    ê, a]
lemma ὄ
    (G : Ó)
    (e : Ù Ï Ï)
    (c : (e : Ï → Ï) = ê G)
    (L : Ï →L[ℂ] ℂ) (p V : Ï) (s : ℂ) (b : s ≠ 0)
    (a : p + s • V ∈ e.source) :
    e.symm (ü s (Ŋ (Î G) L p V s)) =
      p + s • V := by
  rw [ž G L p V s b, ← c]
  exact e.left_inv a
lemma ὢ
    (G : Ó)
    (e : Ù Ï Ï)
    (k : (e : Ï → Ï) = ê G)
    (L : Ï →L[ℂ] ℂ) (p V : Ï)
    (h : p ∈ e.source) (j : Ĩ ℂ e.symm (e p)) :
    ∀ᶠ s : ℂ in 𝓝 0, s ≠ 0 →
      p + s • V ∈ e.source ∧
      ü s (Ŋ (Î G) L p V s) ∈ e.target ∧
      Ĩ ℂ e.symm
        (ü s (Ŋ (Î G) L p V s)) := by
  have i : ě (λ s : ℂ ↦ p + s • V) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have d : ∀ᶠ s : ℂ in 𝓝 0, p + s • V ∈ e.source := by
    apply i.preimage_mem_nhds
    simpa using e.open_source.mem_nhds h
  have g := e.continuousAt h
  have hm' : ě (λ s : ℂ ↦ e (p + s • V)) 0 := by
    have l : ě e (p + (0 : ℂ) • V) := by simpa using g
    exact l.comp (f := λ s : ℂ ↦ p + s • V) i
  have c : ∀ᶠ s : ℂ in 𝓝 0, Ĩ ℂ e.symm (e (p + s • V)) := by
    have a : ∀ᶠ y in 𝓝 (e (p + (0 : ℂ) • V)), Ĩ ℂ e.symm y := by
      simpa using j.eventually_analyticAt
    exact hm'.tendsto.eventually a
  filter_upwards [d, c] with s d j b
  refine ⟨d, ?_, ?_⟩
  · rw [ž G L p V s b, ← k]
    exact e.map_source d
  · rwa [ž G L p V s b, ← k]
def þ (I : Finset ℕ) (j : ℕ → ℕ)
    (R : ℕ → MvPolynomial (Fin 2) ℂ) (G : MvPolynomial (Fin 2) ℂ)
    (s : ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ α ∈ I, MvPolynomial.C (s ^ α) * (G ^ j α * R α)
lemma Ὴ (I : Finset ℕ) (j : ℕ → ℕ)
    (R : ℕ → Ó) (G : Ó)
    (s : ℂ) (p : Ï) :
    Î (þ I j R G s) p =
      ∑ α ∈ I, s ^ α * Î G p ^ j α * Î (R α) p := by
  simp [þ, Î, ı]
lemma ὕ
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → Ó)
    (u : ℕ) (b : ∀ α ∈ I, u ≤ α + j α)
    (G : Ó)
    (e : Ù Ï Ï)
    (k : (e : Ï → Ï) = ê G)
    (s : ℂ) (g : s ≠ 0) (q : Ï) (m : ℕ)
    (a : ü s q ∈ e.target)
    (c : Ĩ ℂ e.symm (ü s q))
    (l : Ý
      (λ i : Fin 2 ↦ if i = 0 then (e.symm (ü s q)).1
        else (e.symm (ü s q)).2)
      m (þ I j R G s)) :
    HAOAL
      (λ x ↦ œ I j R u e.symm (s, x)) q m := by
  have h := ἡ
    (þ I j R G s) e s q m c l
  apply (ό
    (λ x ↦ œ I j R u e.symm (s, x)) q m
    (s ^ u) (Ğ _ g)).1
  apply h.congr
  have f : ∀ᶠ x in 𝓝 q, ü s x ∈ e.target :=
    (ϑ s q).continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds a)
  exact f.mono λ x d ↦ by
    change Î (þ I j R G s)
      (e.symm (ü s x)) = _
    rw [Ὴ]
    apply Ἣ I j R u b G e.symm (s, x)
    exact Ἓ G e k s x d
lemma ᾲ
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → Ó)
    (u : ℕ) (l : ∀ α ∈ I, u ≤ α + j α)
    (G : Ó)
    (e : Ù Ï Ï)
    (D : (e : Ï → Ï) = ê G)
    (L : Ï →L[ℂ] ℂ) (p V : Ï)
    (d : p ∈ e.source) (N : Ĩ ℂ e.symm (e p))
    (T : ħ (Î G) L p)
    (F : Î G p = 0)
    (b : Finset ℂ) (m : ℕ)
    (f : ∀ᶠ s : ℂ in 𝓝 0, s ∉ b →
      Ý
        (λ i : Fin 2 ↦ if i = 0 then (p + s • V).1 else (p + s • V).2)
        m (þ I j R G s)) :
    ∀ n < m, iteratedFDeriv ℂ n
      (λ q : Ï =>
        ∑ α ∈ I.filter (λ α ↦ α + j α = u),
          q.2 ^ j α * Î (R α) (e.symm (q.1, 0)))
      (p.1, L V) = 0 := by
  let a := Ŋ (Î G) L p V
  let c : ℂ → Ï → ℂ := λ s q ↦ œ I j R u e.symm (s, q)
  have Q : ě a 0 := Ὡ _ L p V T F
  have B : a 0 = (p.1, L V) := ῐ _ L p V
  have C : ĵ (0, a 0) = e p := by
    rw [B, D]
    simp [ĵ, ê, F]
  have O : Ĩ ℂ (Ć c) (0, a 0) := by
    apply Ὤ
    rwa [C]
  have k := ὢ G e D L p V d N
  have t : ∀ᶠ s : ℂ in 𝓝 0, s ∉ insert 0 b → ∀ n < m,
      iteratedFDeriv ℂ n (c s) (a s) = 0 := by
    filter_upwards [k, f] with s J K A
    have r : s ≠ 0 := λ E ↦ A (E ▸ Finset.mem_insert_self _ _)
    have z : s ∉ b := λ h ↦ A (Finset.mem_insert_of_mem h)
    obtain ⟨o, w, v⟩ := J r
    have g := ὄ G e D L p V s r o
    have x : Ý
        (λ i : Fin 2 ↦ if i = 0 then (e.symm (ü s (a s))).1
          else (e.symm (ü s (a s))).2)
        m (þ I j R G s) := by
      simpa only [a, g] using K z
    obtain ⟨P, S, E⟩ := ὕ
      I j R u l G e D s r (a s) m w v x
    exact Ἂ S m E
  have y := ύ
    c a 0 (insert 0 b) m O Q t
  intro n M
  have H := y n M
  simp [c, B] at H
  simpa only [ῒ I j R u l] using H
section
variable {n : ℕ} (G : ἁ n)
structure ᾃ (k : ℕ) where
  x : Fin 3 → ℂ
  x_ne_zero : x ≠ 0
  on_curve : MvPolynomial.eval x G.polynomial = 0
  w : ℂ
variable {G}
def ş {k : ℕ} (a b : ᾃ G k) : Prop :=
  ∃ u : ℂˣ, a.x = (u : ℂ) • b.x ∧ a.w = (u : ℂ) ^ k * b.w
lemma 𝓍 {k : ℕ} (a : ᾃ G k) : ş a a := ⟨1, by simp, by simp⟩
lemma 𝓌 {k : ℕ} {a b : ᾃ G k}
    (h : ş a b) : ş b a := by
  obtain ⟨u, c, d⟩ := h
  refine ⟨u⁻¹, ?_, ?_⟩
  · aesop
  · aesop
lemma 𝓋 {k : ℕ} {a b c : ᾃ G k}
    (i : ş a b) (h : ş b c) : ş a c := by
  obtain ⟨u, f, g⟩ := i
  obtain ⟨v, d, e⟩ := h
  refine ⟨u * v, ?_, ?_⟩
  · rw [f, d, smul_smul]
    rfl
  · rw [g, e]
    simp [ł, ı]
def 𝓐 (G : ἁ n) (k : ℕ) : Setoid (ᾃ G k) where
  r := ş
  iseqv := ⟨𝓍, 𝓌, 𝓋⟩
def 𝓒 (G : ἁ n) (k : ℕ) := Quotient (𝓐 G k)
def mk {k : ℕ} (a : ᾃ G k) : 𝓒 G k := Quotient.mk _ a
def ΰ (s : Finset ℕ) (T : ℕ → ϗ) (j : ℕ → ℕ)
    (x : Fin 3 → ℂ) (w : ℂ) : ℂ :=
  ∑ a ∈ s, MvPolynomial.eval x (T a) * w ^ j a
lemma ῧ (s : Finset ℕ) (T : ℕ → ϗ) (j : ℕ → ℕ)
    (d k : ℕ) (b : ∀ a ∈ s, (T a).IsHomogeneous (d - k * j a))
    (c : ∀ a ∈ s, k * j a ≤ d) (x : Fin 3 → ℂ) (w u : ℂ) :
    ΰ s T j (u • x) (u ^ k * w) = u ^ d * ΰ s T j x w := by
  unfold ΰ
  rw [č]
  apply ă rfl
  intro a e
  change MvPolynomial.eval (λ i ↦ u * x i) (T a) * (u ^ k * w) ^ j a = _
  rw [Ϲ (b a e), ł, ← pow_mul]
  calc
    (u ^ (d - k * j a) * MvPolynomial.eval x (T a)) *
        (u ^ (k * j a) * w ^ j a) =
      (u ^ (d - k * j a) * u ^ (k * j a)) *
        (MvPolynomial.eval x (T a) * w ^ j a) := by ac_rfl
    _ = u ^ d * (MvPolynomial.eval x (T a) * w ^ j a) := by
      rw [← Ń, Nat.sub_add_cancel (c a e)]
end
def Œ (s : Fin 3 → ℂ → ℂ) :
    Ideal (MvPolynomial (Fin 3) ℂ) :=
  ⨅ z : {z : ℂ // z ≠ 0}, RingHom.ker (MvPolynomial.eval (λ i ↦ s i z.1))
@[simp] lemma Ů (s : Fin 3 → ℂ → ℂ)
    (P : Ò) :
    P ∈ Œ s ↔
      ∀ z : ℂ, z ≠ 0 → MvPolynomial.eval (λ i ↦ s i z) P = 0 := by
  simp only [Œ, Ideal.mem_iInf, RingHom.mem_ker]
  exact ⟨λ h z a ↦ h ⟨z, a⟩, λ h z ↦ h z.1 z.2⟩
lemma Ὣ
    {σ : Type*} {τ L : ℂ} {N : ℤ}
    (X : σ → Į τ N L)
    (T : ē σ ℂ) (z : ℂ) (b : z ≠ 0) :
    Ă ℂ (λ w ↦ MvPolynomial.eval (λ i ↦ (X i).1 w) T) z := by
  induction T using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
      simp
      exact hP.add hQ
  | mul_X P i hP =>
      simp
      exact hP.mul ((X i).2.2.1 z b)
lemma ῂ
    {σ : Type*} {τ L : ℂ} {N : ℤ}
    (X : σ → Į τ N L)
    (T : ē σ ℂ) (n : ℕ) (d : T.IsHomogeneous n)
    (z : ℂ) (b : z ≠ 0) :
    MvPolynomial.eval (λ i ↦ (X i).1 (τ*z)) T =
      L^n * z^(-(N*(n:ℤ))) * MvPolynomial.eval (λ i ↦ (X i).1 z) T := by
  have a : (λ i ↦ (X i).1 (τ*z)) =
      λ i ↦ (L*z^(-N)) * (X i).1 z := by
    funext i
    exact (X i).2.2.2 z b
  rw [a, Ϲ d, ł]
  have c : (z^(-N))^n = z^(-(N*(n:ℤ))) := by
    rw [← Ė, ← zpow_mul]
    congr 1
    ring
  rw [c]
lemma ὑ
    {σ : Type*} {τ L : ℂ} {N : ℤ} (hτ : τ ≠ 0)
    (X : σ → Į τ N L)
    (T : ē σ ℂ) (n : ℕ) (b : T.IsHomogeneous n) :
    ą (λ z ↦ MvPolynomial.eval (λ i ↦ (X i).1 z) T) ∈
      Į τ (N*(n:ℤ)) (L^n) := by
  apply ς hτ
  · intro z a
    exact Ὣ X T z a
  · intro z a
    exact ῂ X T n b z a
section
variable {σ : Type*}
def ϰ (X : σ → ℂ → ℂ) (T : MvPolynomial σ ℂ) : ℂ → ℂ :=
  ą (λ z ↦ MvPolynomial.eval (λ i ↦ X i z) T)
@[simp] lemma ῷ (X : σ → ℂ → ℂ) :
    ϰ X 0 = 0 := by
  funext z
  simp [ϰ, ą]
def İ (X : σ → ℂ → ℂ)
    (F : Polynomial (MvPolynomial σ ℂ)) : Polynomial (ℂ → ℂ) :=
  Polynomial.ofFinsupp (AddMonoidAlgebra.ofCoeff
    (F.toFinsupp.coeff.mapRange (ϰ X) (ῷ X)))
@[simp] lemma Ϟ
    (X : σ → ℂ → ℂ) (F : ĩ (ē σ ℂ)) (j : ℕ) :
    (İ X F).coeff j = ϰ X (F.coeff j) := rfl
def 𝓅 (z : ℂ) : (ℂ → ℂ) →+* ℂ where
  toFun f := f z
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
lemma ἠ
    (X : σ → ℂ → ℂ) (F : ĩ (ē σ ℂ)) (z : ℂ) (a : z ≠ 0) :
    (İ X F).map (𝓅 z) =
      F.map (MvPolynomial.eval (λ i ↦ X i z)) := by
  ext j
  simp
  change ą (λ z ↦ MvPolynomial.eval (λ i ↦ X i z) (F.coeff j)) z = _
  aesop
lemma Ἕ
    (X : σ → ℂ → ℂ) (F : ĩ (ē σ ℂ))
    (z w : ℂ) (a : z ≠ 0) :
    Ő (İ X F) z w =
      (F.map (MvPolynomial.eval (λ i ↦ X i z))).eval w := by
  have b : Ő (İ X F) z w =
      Polynomial.eval₂ (𝓅 z) w (İ X F) := by
    rw [Polynomial.eval₂_eq_sum]
    rfl
  rw [b, Polynomial.eval₂_eq_eval_map, ἠ X F z a]
lemma Ἔ
    {τ L : ℂ} (hτ : τ ≠ 0)
    (X : σ → Į τ 3 L)
    (F : ĩ (ē σ ℂ)) (d : ℕ)
    (a : ∀ j, (F.coeff j).IsHomogeneous (d-3*j))
    (b : ∀ j, d/3 < j → F.coeff j = 0) :
    ∀ j : ℕ, (İ (λ i ↦ (X i).1) F).coeff j ∈
      Į τ (3*((d:ℤ)-3*(j:ℤ))) (L^((d:ℤ)-3*(j:ℤ))) := by
  intro j
  by_cases f : j ≤ d/3
  · have c : 3*j ≤ d := by omega
    have e : ((d-3*j:ℕ):ℤ) = (d:ℤ)-3*(j:ℤ) := by omega
    rw [Ϟ, ← e, Ė]
    exact ὑ hτ X (F.coeff j) (d-3*j) (a j)
  · aesop
end
lemma Ϩ (c : Fin 3) (T : Ò)
    (v : Fin 2 → ℂ) :
    MvPolynomial.eval v (Í c T) =
      MvPolynomial.eval (Đ (α := λ _ : Fin 3 ↦ ℂ) c 1 v) T := by
  have d : (MvPolynomial.eval v).comp (Í c) =
      MvPolynomial.eval (Đ (α := λ _ : Fin 3 ↦ ℂ) c 1 v) := by
    apply Ë
    · intro a
      simp [Í]
    · intro a
      by_cases e : a = c
      · subst a
        simp [Í]
      · obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq e
        simp [Í]
  exact ø d T
lemma ᾈ (c : Fin 3) (x : Fin 3 → ℂ) (d : x c ≠ 0) :
    (x c) • Fin.insertNth (α := λ _ : Fin 3 ↦ ℂ) c 1 (λ b ↦ x (c.succAbove b) / x c) = x := by
  funext a
  by_cases e : a = c
  · subst a
    simp
  · obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq e
    simp [smul_eq_mul, mul_div_cancel₀ _ d]
lemma ᾳ
    (I : Finset ℕ) (j : ℕ → ℕ) (T : ℕ → Ò)
    (d k : ℕ) (e : ∀ α ∈ I, (T α).IsHomogeneous (d-k*j α))
    (a : ∀ α ∈ I, k*j α ≤ d)
    (c : Fin 3) (x : Fin 3 → ℂ) (f : x c ≠ 0) (w : ℂ) :
    (∑ α ∈ I, w^j α * MvPolynomial.eval x (T α)) =
      (x c)^d * ∑ α ∈ I, (w/(x c)^k)^j α *
        MvPolynomial.eval (λ b ↦ x (c.succAbove b)/x c)
          (Í c (T α)) := by
  have g := ῧ I T j d k e a
    (Đ (α := λ _ : Fin 3 ↦ ℂ) c 1 (λ b ↦ x (c.succAbove b)/x c)) (w/(x c)^k) (x c)
  rw [ᾈ c x f, mul_div_cancel₀ w (Ğ k f)] at g
  simpa only [ΰ, Ϩ,
    mul_comm] using g
def ç : MvPolynomial (Fin 2) ℂ ≃+* MvPolynomial (Fin 2) ℂ :=
  (MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)).toRingEquiv
lemma ų (P : Ó) (p : Ï) :
    Î (ç P) p = Î P p.swap := by
  change MvPolynomial.eval (λ i : Fin 2 ↦ if i = 0 then p.1 else p.2)
    (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) P) = _
  rw [MvPolynomial.eval_rename]
  apply congrArg (λ v : Fin 2 → ℂ ↦ MvPolynomial.eval v P)
  grind
lemma ᾮ (P : Ó) (p : Ï) (m : ℕ) :
    Ý
      (λ i : Fin 2 ↦ if i = 0 then p.2 else p.1) m (ç P) ↔
    Ý
      (λ i : Fin 2 ↦ if i = 0 then p.1 else p.2) m P := by
  apply Ť _ _ ç
  intro Q
  exact ų Q p.swap
lemma ὼ
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → MvPolynomial (Fin 2) ℂ)
    (G : MvPolynomial (Fin 2) ℂ) (s : ℂ) :
    ç (þ I j R G s) =
      þ I j (λ α ↦ ç (R α)) (ç G) s := by
  simp [þ, ç, map_sum, map_mul, map_pow]
lemma ϟ (G : Ó) (p : Ï) :
    Î (MvPolynomial.pderiv 1 (ç G)) p.swap =
      Î (MvPolynomial.pderiv 0 G) p := by
  have a := MvPolynomial.pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective (0 : Fin 2) G
  have hd' : MvPolynomial.pderiv 1 (ç G) = ç (MvPolynomial.pderiv 0 G) := by aesop
  rw [hd', ų]
  rfl
lemma ᾩ (G : Ó) (p : Ï) :
    Î (MvPolynomial.pderiv 0 (ç G)) p.swap =
      Î (MvPolynomial.pderiv 1 G) p := by
  have a := MvPolynomial.pderiv_rename (Equiv.swap (0 : Fin 2) 1).injective (1 : Fin 2) G
  have hd' : MvPolynomial.pderiv 0 (ç G) = ç (MvPolynomial.pderiv 1 G) := by aesop
  rw [hd', ų]
  rfl
lemma ᾬ (G : Ó) (p V : Ï) :
    ó (ç G) p.swap V.swap = ó G p V := by
  change Î (MvPolynomial.pderiv 0 (ç G)) p.swap * V.2 +
      Î (MvPolynomial.pderiv 1 (ç G)) p.swap * V.1 =
    Î (MvPolynomial.pderiv 0 G) p * V.1 +
      Î (MvPolynomial.pderiv 1 G) p * V.2
  rw [ᾩ, ϟ, add_comm]
def Ś {q : ℕ} (z₀ : ℂ) (ξ : Fin q → ℂ) : Fin q → ℂ × ℂ :=
  λ i ↦ (z₀ * Complex.exp (ξ i), 1)
lemma Ἷ {τ e c : ℂ} {d : ℤ} {m : ℕ} {P : ℂ → ℂ}
    (F : ῦ τ e c d m P) (z₀ ξ : ℂ)
    (a : HAOAL
      (λ y : ō ↦ Ő F.1 y.1 y.2) (z₀ * Complex.exp ξ, 1) m) :
    HAOAL
      (λ y : ō ↦ Ų F z₀ y.1 y.2) (ξ, 0) m := by
  have b : Ĩ ℂ
      (λ y : ō ↦ (z₀ * Complex.exp y.1, Complex.exp y.2)) (ξ, 0) := by
    have i := (Ä).analyticAt (ξ, 0)
    have g := (Å).analyticAt (ξ, 0)
    exact (analyticAt_const.mul i.cexp').prod g.cexp'
  have h : HAOAL
      (λ y : ō ↦ Ő F.1 y.1 y.2)
      (z₀ * Complex.exp ξ, Complex.exp 0) m := by
    simpa using a
  exact h.comp (f := λ y : ō ↦ (z₀ * Complex.exp y.1, Complex.exp y.2)) b
def Ĳ {σ : Type*} (X : σ → ℂ → ℂ)
    (F : Polynomial (MvPolynomial σ ℂ)) (y : ℂ × ℂ) : ℂ :=
  (F.map (MvPolynomial.eval (λ i ↦ X i y.1))).eval y.2
lemma Ρ {σ : Type*} (X : σ → ℂ → ℂ)
    (F : ĩ (ē σ ℂ)) (x : ō) (c : x.1 ≠ 0) (m : ℕ) :
    HAOAL
      (λ y : ō ↦ Ő (İ X F) y.1 y.2) x m ↔
      HAOAL (Ĳ X F) x m := by
  have a : (λ y : ō ↦ Ő (İ X F) y.1 y.2)
      =ᶠ[𝓝 x] Ĳ X F := by
    filter_upwards [continuousAt_fst.eventually_ne c] with y b
    exact Ἕ X F y.1 y.2 b
  exact ⟨λ h ↦ h.congr a, λ h ↦ h.congr a.symm⟩
section
open Module
section
variable {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1) (ξ : Fin 9 → ℝ) (a : ℝ) (d : ℤ) (m : ℕ)
def Ϻ :=
  ῦ (τ : ℂ) (è τ (((∑ i, ξ i) + a) / 3))
    (-è τ (∑ i, ξ i)) d m (ű hτ hτone ξ).1
end
end
def Ź (τ : ℝ) (a : Fin 9 → ℝ) (z : ℂ) : ℂ :=
  ý (τ : ℂ) (λ i ↦ (Ĵ τ (a i) : ℂ)) z
lemma Ἳ {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (b : Fin 9 → ℝ) (z : ℂˣ)
    (a : ∀ i, Ď (Ĥ τ hτ) z ≠
      Ď (Ĥ τ hτ) (Ĵ τ (b i))) :
    Ź τ b (z : ℂ) ≠ 0 := by
  intro c
  obtain ⟨i, k, d⟩ := (Ŧ ((λ hτ hτ1 ↦ by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ] using hτ1) hτ hτ1)
    (Complex.ofReal_ne_zero.2 (ne_of_gt hτ))
    (λ i : Fin 9 ↦ (Ĵ τ (b i)).ne_zero) z.ne_zero).1 c
  apply a i
  apply Eq.symm
  apply Quotient.sound
  apply (ĳ (Ĥ τ hτ) (Ĵ τ (b i)) z).2
  exact ⟨k, by simpa only [Ĥ, đ, mul_comm] using d⟩
lemma Ἰ {τ : ℝ} (hτ : 0 < τ)
    (c : ℝ) (b : Fin 9 → ℝ) {q : ℕ} (ξ : Fin q → ℂ)
    (a : ð (Ŷ τ hτ c b ξ)) (i : Fin 9) (j : Fin q) :
    ϒ τ hτ c (ξ j) ≠ Ď (Ĥ τ hτ) (Ĵ τ (b i)) := by
  intro h
  have e : (finSumFinEquiv : Fin 9 ⊕ Fin q ≃ Fin (9 + q)) (Sum.inr j) =
      finSumFinEquiv (Sum.inl i) := by
    apply a
    rw [Ῡ, Ὺ]
    exact h
  have d := (finSumFinEquiv : Fin 9 ⊕ Fin q ≃ Fin (9 + q)).injective e
  cases d
lemma Ἴ {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (c : ℝ) (b : Fin 9 → ℝ) {q : ℕ} (ξ : Fin q → ℂ)
    (a : ð (Ŷ τ hτ c b ξ)) (j : Fin q) :
    Ź τ b (ģ τ c (ξ j) : ℂ) ≠ 0 :=
  Ἳ hτ hτ1 b (ģ τ c (ξ j))
    (λ i ↦ Ἰ hτ c b ξ a i j)
lemma ὡ {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (c : Fin 9 → ℝ) (g : ð c)
    (a : ∀ i, 0 < c i ∧ c i < 1 / 2) :
    ∃ R : ℝ, 0 < R ∧ ∀ (q : ℕ) (ξ : Fin q → ℂ),
      ð ξ → (∀ j, ‖ξ j‖ < R) →
      ð (Ŷ τ hτ (1 / 2) c ξ) ∧
        ∀ j, Ź τ c (ģ τ (1 / 2) (ξ j) : ℂ) ≠ 0 := by
  have b : 0 < |Ĺ τ| := abs_pos.2 (ne_of_lt (Real.log_neg hτ hτ1))
  have e : 0 < Ϝ (1 / 2) c := by
    apply 𝒢
    intro i
    have h := a i
    constructor <;> linarith
  let R := min (Ł / 4) (min (|Ĺ τ| / 4)
    (Ϝ (1 / 2) c * |Ĺ τ| / 2))
  have m : 0 < R := lt_min (div_pos Real.pi_pos (by norm_num))
    (lt_min (div_pos b (by norm_num))
      (div_pos (mul_pos e b) (by norm_num)))
  have f : R < Ł / 2 :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
  have k : R ≤ |Ĺ τ| / 4 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have l : R ≤ Ϝ (1 / 2) c * |Ĺ τ| / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨R, m, ?_⟩
  intro q ξ hξ hξR
  have d := Ύ hτ hτ1 c g a m f
    (by linarith) (by nlinarith [mul_pos e b]) ξ hξ hξR
  exact ⟨d, λ j ↦ Ἴ hτ hτ1 (1 / 2) c ξ d j⟩
section
variable {K σ : Type*} [ķ K] [ĸ K]
local instance oaiLocInst8 {σ R : Type*} [CommSemiring R] : GradedAlgebra (Á σ R) := MvPolynomial.gradedAlgebra
lemma ῄ {P Q : ē σ K} {k d : Nat}
    (h : P.IsHomogeneous k) (g : (P * Q).IsHomogeneous d)
    (e : P * Q ≠ 0) :
    k ≤ d ∧ Q.IsHomogeneous (d - k) := by
  let H := Á σ K
  have a : (DirectSum.decompose H (P * Q) d : ē σ K) = P * Q :=
    DirectSum.decompose_of_mem_same H g
  have f : k ≤ d := by
    by_contra i
    have b : (DirectSum.decompose H (P * Q) d : ē σ K) = 0 :=
      DirectSum.coe_decompose_mul_of_left_mem_of_not_le H h i
    exact e (a.symm.trans b)
  have c : (DirectSum.decompose H (P * Q) d : ē σ K) =
      P * (DirectSum.decompose H Q (d - k) : ē σ K) :=
    DirectSum.coe_decompose_mul_of_left_mem_of_le H h f
  have j : Q = (DirectSum.decompose H Q (d - k) : ē σ K) :=
    mul_left_cancel₀ (left_ne_zero_of_mul e) (a.symm.trans c)
  refine ⟨f, ?_⟩
  change Q ∈ H (d - k)
  grind
lemma ᾏ {S G T : ē σ K} {d k j : Nat}
    (e : S.IsHomogeneous d) (c : G.IsHomogeneous k)
    (b : S ≠ 0) (a : S = G ^ j * T) :
    k * j ≤ d ∧ T.IsHomogeneous (d - k * j) := by
  apply ῄ (c.pow j)
  · grind
  · grind
lemma ῃ {S G T : ē σ K} {d k j : Nat}
    (e : S.IsHomogeneous d) (f : G.IsHomogeneous k)
    (b : S ≠ 0) (a : S = G ^ j * T) (c : 0 < k) :
    j ≤ d / k := by
  apply (Nat.le_div_iff_mul_le c).2
  simpa [Nat.mul_comm] using (ᾏ e f b a).1
end
lemma ἤ {K σ : Type*} [ķ K] [Nontrivial K]
    {G : ē σ K} {k : ℕ} (d : G.IsHomogeneous k) (c : 0 < k) :
    ¬IsUnit G := by
  have a : MvPolynomial.eval (0 : σ → K) G = 0 := by
    rw [MvPolynomial.eval_zero]
    exact d.coeff_eq_zero (by simpa using Nat.ne_of_lt c)
  intro b
  have e := b.map (MvPolynomial.eval (0 : σ → K))
  aesop
section
variable {A : Type*} [ķ A] [WfDvdMonoid A]
lemma 𝒴 (S : ĩ A) (G : A)
    (e : ¬IsUnit G) :
    ∃ (j : Nat → Nat) (T : Nat → A),
      (∀ α, S.coeff α = G ^ j α * T α) ∧
      (∀ α, S.coeff α ≠ 0 → ¬G ∣ T α) := by
  have a : ∀ α : Nat, ∃ n : Nat, ∃ t : A,
      S.coeff α = G ^ n * t ∧ (S.coeff α ≠ 0 → ¬G ∣ t) := by
    intro α
    by_cases hα : S.coeff α = 0
    · exact ⟨0, 0, by simp [hα], λ d ↦ (d hα).elim⟩
    · obtain ⟨n, t, b, c⟩ := WfDvdMonoid.max_power_factor' hα e
      exact ⟨n, t, c, λ _ ↦ b⟩
  choose j T hfac b using a
  aesop
lemma ῇ
    (S : ĩ A) (G : A) (h : S ≠ 0) (i : ¬IsUnit G) :
    ∃ (j : Nat → Nat) (T : Nat → A) (u : Nat),
      (∀ α, S.coeff α = G ^ j α * T α) ∧
      (∀ α ∈ S.support, ¬G ∣ T α) ∧
      (∀ α ∈ S.support, u ≤ α + j α) ∧
      (S.support.filter (λ α ↦ α + j α = u)).Nonempty ∧
      (∑ α ∈ S.support.filter (λ α ↦ α + j α = u),
        å (j α)
          (ú (Ī ({G} : Set A)) (T α))) ≠ 0 := by
  obtain ⟨j, T, d, e⟩ := 𝒴 S G i
  have b : ∀ α ∈ S.support,
      ú (Ī ({G} : Set A)) (T α) ≠ 0 := by
    intro α hα g
    exact e α (Polynomial.mem_support_iff.1 hα)
      ((Ideal.Quotient.eq_zero_iff_dvd G (T α)).1 g)
  obtain ⟨u, f, a, c⟩ :=
    Ὲ S.support j
      (λ α ↦ ú (Ī ({G} : Set A)) (T α))
      (Polynomial.support_nonempty.2 h) b
  exact ⟨j, T, u, d, λ α hα ↦ e α (Polynomial.mem_support_iff.1 hα),
    f, a, c⟩
omit [WfDvdMonoid A] in
lemma ὁ (S : ĩ A)
    (j : Nat → Nat) (u : Nat) (a : S.coeff 0 ≠ 0)
    (b : ∀ α ∈ S.support, u ≤ α + j α) : u ≤ j 0 := by grind
end
section
variable {A : Type*} [ķ A]
def ļ
    (a : Finset Nat) (j : Nat → Nat) (T : Nat → A) : Polynomial A :=
  ∑ α ∈ a, Polynomial.monomial (j α) (T α)
lemma Ϭ
    (a : Finset Nat) (j : Nat → Nat) (T : Nat → A) (n : Nat) :
    (ļ a j T).coeff n =
      ∑ α ∈ a.filter (λ α ↦ j α = n), T α := by
  simp [ļ, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, Finset.sum_filter]
lemma Ᾱ {B : Type*} [ķ B]
    (a : Finset Nat) (j : Nat → Nat) (T : Nat → A) (f : A →+* B) :
    (ļ a j T).map f =
      ∑ α ∈ a, å (j α) (f (T α)) := by
  simp [ļ, Polynomial.map_sum, Polynomial.map_monomial]
lemma Ὧ
    (a : Finset Nat) (j : Nat → Nat) (T : Nat → A) (b n : Nat)
    (d : ∀ α ∈ a, j α ≤ b) (e : b < n) :
    (ļ a j T).coeff n = 0 := by
  have c : a.filter (λ α ↦ j α = n) = ∅ := by grind
  rw [Ϭ, c, Finset.sum_empty]
end
section
variable {K : Type*} [ķ K]
def Ľ (d : Nat)
    (q : ņ d → Polynomial K) : Polynomial (MvPolynomial (Fin 3) K) :=
  ∑ ν : ņ d, (q ν).map MvPolynomial.C *
    Polynomial.C (MvPolynomial.monomial ν.1 (1 : K))
lemma ϭ (d : Nat)
    (q : ņ d → ĩ K) (α : Nat) :
    (Ľ d q).coeff α =
      ∑ ν : ņ d, Ü ν.1 ((q ν).coeff α) := by
  unfold Ľ
  rw [È]
  apply ă rfl
  aesop
lemma ἵ (d : Nat)
    (q : ņ d → ĩ K) (α : Nat) (ν : ņ d) :
    ((Ľ d q).coeff α).coeff ν.1 = (q ν).coeff α := by
  rw [ϭ, MvPolynomial.coeff_sum]
  simp
  rw [Þ ν]
  · simp
  · intro b e a
    simp
    intro c
    exact (a (Subtype.ext c)).elim
  · simp
lemma ι (d : Nat)
    (q : ņ d → ĩ K) (α : Nat) :
    ((Ľ d q).coeff α).IsHomogeneous d := by
  rw [ϭ]
  apply Ã
  intro ν hν
  exact MvPolynomial.isHomogeneous_monomial _ ν.2
lemma Ὀ (d : Nat)
    (q : ņ d → ĩ K)
    (a : ∃ ν, (q ν).coeff 0 ≠ 0) :
    (Ľ d q).coeff 0 ≠ 0 := by
  obtain ⟨ν, hν⟩ := a
  intro b
  have h := ἵ d q 0 ν
  aesop
lemma Έ (d : Nat)
    (q : ņ d → ĩ K) (s : K) :
    (Ľ d q).eval (ċ s) =
      ∑ ν : ņ d, Ü ν.1 ((q ν).eval s) := by
  unfold Ľ
  rw [É]
  apply ă rfl
  aesop
lemma Ὗ (d : Nat)
    (q : ņ d → ĩ K) (s : K) :
    (Ľ d q).eval (ċ s) =
      ((ĉ d).symm (λ ν ↦ (q ν).eval s)).1 := by
  rw [Έ]
  let F : Á (Fin 3) K d :=
    ⟨∑ ν : ņ d, Ü ν.1 ((q ν).eval s),
      Ã _ _ _
        (λ ν _ ↦ MvPolynomial.isHomogeneous_monomial _ ν.2)⟩
  have a : ĉ d F = λ ν ↦ (q ν).eval s := by
    funext ν
    change F.1.coeff ν.1 = (q ν).eval s
    rw [MvPolynomial.coeff_sum]
    simp
    rw [Þ ν]
    · simp
    · intro b f c
      simp
      intro e
      exact (c (Subtype.ext e)).elim
    · simp
  have g : F = (ĉ d).symm (λ ν ↦ (q ν).eval s) := by
    apply (ĉ d).injective
    rw [LinearEquiv.apply_symm_apply]
    exact a
  grind
end
section
variable {K : Type*} [Field K]
lemma ὣ
    (S : ĩ (ē (Fin 3) K))
    (G : ē (Fin 3) K) (d k : Nat)
    (e : ∀ α, (S.coeff α).IsHomogeneous d)
    (n : G.IsHomogeneous k) (i : ¬IsUnit G) (p : 0 < k)
    (g : S.coeff 0 ≠ 0) :
    ∃ (j : Nat → Nat) (T : Nat → ē (Fin 3) K) (u : Nat),
      (∀ α, S.coeff α = G ^ j α * T α) ∧
      (∀ α ∈ S.support, ¬G ∣ T α) ∧
      (∀ α ∈ S.support, j α ≤ d / k ∧ (T α).IsHomogeneous (d - k * j α)) ∧
      (∀ α ∈ S.support, u ≤ α + j α) ∧
      u ≤ d / k ∧
      (S.support.filter (λ α ↦ α + j α = u)).Nonempty ∧
      (∑ α ∈ S.support.filter (λ α ↦ α + j α = u),
        å (j α)
          (ú
            (Ī ({G} : Set (ē (Fin 3) K))) (T α))) ≠ 0 := by
  have q : S ≠ 0 := by aesop
  obtain ⟨j, T, u, a, l, h, c, f⟩ :=
    ῇ S G q i
  have b : ∀ α ∈ S.support,
      j α ≤ d / k ∧ (T α).IsHomogeneous (d - k * j α) := by
    intro α hα
    have m := Polynomial.mem_support_iff.1 hα
    exact ⟨ῃ (e α) n m (a α) p,
      (ᾏ (e α) n m (a α)).2⟩
  have o : u ≤ d / k :=
    (ὁ S j u g h).trans
      (b 0 (Polynomial.mem_support_iff.2 g)).1
  exact ⟨j, T, u, a, l, b, h, o, c, f⟩
end
section
variable {K σ : Type*} [ķ K]
lemma ὒ
    (a : Finset Nat) (j : Nat → Nat) (T : Nat → ē σ K)
    (d k : Nat) (b : ∀ α ∈ a, (T α).IsHomogeneous (d - k * j α))
    (n : Nat) :
    ((ļ a j T).coeff n).IsHomogeneous (d - k * n) := by
  rw [Ϭ]
  apply Ã
  grind
lemma ἰ
    (a : Finset Nat) (j : Nat → Nat) (T : Nat → ē σ K)
    (b n : Nat) (c : ∀ α ∈ a, j α ≤ b)
    (d : (ļ a j T).coeff n ≠ 0) : n ≤ b := by
  apply Nat.le_of_not_gt
  intro e
  exact d (Ὧ a j T b n c e)
end
lemma ῑ
    (S : À)
    (G : Ò) (j : ℕ → ℕ)
    (T : ℕ → Ò)
    (a : ∀ α, S.coeff α = G ^ j α * T α)
    (c : Fin 3) (s : ℂ) :
    Í c (S.eval (ċ s)) =
      þ S.support j
        (λ α ↦ Í c (T α))
        (Í c G) s := by
  rw [Polynomial.eval_eq_sum]
  unfold Polynomial.sum þ
  rw [map_sum]
  apply ă rfl
  intro α hα
  rw [a, map_mul, map_mul, map_pow, map_pow]
  simp only [Í, MvPolynomial.eval₂Hom_C, map_pow]
  ring
lemma Ϯ
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → Ó) (u : ℕ)
    (κ : Ï → Ï) (ξ c : ℂ)
    (hκ : Ĩ ℂ κ (ξ, 0)) :
    Ĩ ℂ
      (λ q : Ï ↦ ∑ α ∈ I.filter (λ α ↦ α + j α = u),
        q.2 ^ j α * Î (R α) (κ (q.1, 0))) (ξ, c) := by
  have e := (Ä).analyticAt (ξ, c)
  have b := (Å).analyticAt (ξ, c)
  have a : Ĩ ℂ (λ q : Ï ↦ (q.1, (0 : ℂ))) (ξ, c) :=
    e.prod analyticAt_const
  have h := hκ.comp (f := λ q : Ï ↦ (q.1, (0 : ℂ))) a
  apply Finset.analyticAt_fun_sum
  intro α hα
  have d : Ĩ ℂ (λ q : Ï ↦ Î (R α) (κ (q.1, 0))) (ξ, c) :=
    AnalyticAt.comp (g := Î (R α))
      (f := λ q : Ï ↦ κ (q.1, 0))
      (Ţ (R α) (κ (ξ, 0))) h
  exact (b.pow (j α)).mul d
lemma ὂ
    (G : Ó)
    (e : Ù Ï Ï)
    (h : (e : Ï → Ï) = ê G)
    (p : ℂ → Ï) (z₀ : ℂ) (d : ě p z₀)
    (a : p z₀ ∈ e.source)
    (i : ∀ᶠ z in 𝓝 z₀, Î G (p z) = 0) :
    ∀ᶠ z in 𝓝 z₀, e.symm ((p z).1, 0) = p z := by
  have c := d.preimage_mem_nhds (e.open_source.mem_nhds a)
  filter_upwards [c, i] with z b g
  have f := e.left_inv b
  simpa only [h, ê, g] using f
def ἀ (p : ℂ → Ï) (a : ℂ → ℂ) (k : ℕ)
    (q : Ï) : Ï := ((p q.1).1, q.2 / a q.1 ^ k)
lemma ὲ
    (p : ℂ → Ï) (a : ℂ → ℂ) (k : ℕ) (z₀ w₀ : ℂ)
    (i : Ĩ ℂ p z₀) (j : Ĩ ℂ a z₀) (d : a z₀ ≠ 0) :
    Ĩ ℂ (ἀ p a k) (z₀, w₀) := by
  have e := (Ä).analyticAt (z₀, w₀)
  have g := (Å).analyticAt (z₀, w₀)
  have b := i.comp (f := Prod.fst) e
  have h := ((Ä).analyticAt (p z₀)).comp (f := λ q : Ï ↦ p q.1) b
  have c := j.comp (f := Prod.fst) e
  exact h.prod (g.div (c.pow k) (Ğ k d))
lemma Υ
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → Ó)
    (G : Ó)
    (e : Ù Ï Ï)
    (t : (e : Ï → Ï) = ê G)
    (p : ℂ → Ï) (a : ℂ → ℂ) (d k : ℕ) (z₀ w₀ : ℂ)
    (n : Ĩ ℂ p z₀) (r : Ĩ ℂ a z₀) (i : a z₀ ≠ 0)
    (b : p z₀ ∈ e.source)
    (v : ∀ᶠ z in 𝓝 z₀, Î G (p z) = 0)
    (m : ℕ)
    (c : HAOAL
      (λ q : Ï ↦ ∑ α ∈ I,
        q.2 ^ j α * Î (R α) (e.symm (q.1, 0)))
      ((p z₀).1, w₀ / a z₀ ^ k) m) :
    HAOAL
      (λ q : Ï ↦ a q.1 ^ d * ∑ α ∈ I,
        (q.2 / a q.1 ^ k) ^ j α * Î (R α) (p q.1)) (z₀, w₀) m := by
  have u := c.comp (f := ἀ p a k) (ὲ p a k z₀ w₀ n r i)
  have s := ὂ G e t p z₀ n.continuousAt b v
  have o := (Ä).analyticAt (z₀, w₀)
  have h := o.continuousAt.tendsto.eventually s
  have g : HAOAL
      (λ q : Ï ↦ ∑ α ∈ I,
        (q.2 / a q.1 ^ k) ^ j α * Î (R α) (p q.1)) (z₀, w₀) m := by
    apply u.congr
    exact h.mono λ q l ↦ by
      change e.symm ((p q.1).1, 0) = p q.1 at l
      simp [Function.comp_apply, ἀ, l]
  exact ϯ
    ((r.comp (f := Prod.fst) o).pow d) g
def Õ (X : Fin 3 → ℂ → ℂ) (c : Fin 3) (z : ℂ) : Ï :=
  (X (c.succAbove 0) z / X c z, X (c.succAbove 1) z / X c z)
lemma ο
    (X : Fin 3 → ℂ → ℂ) (c : Fin 3) (z₀ : ℂ)
    (a : ∀ i, Ĩ ℂ (X i) z₀) (b : X c z₀ ≠ 0) :
    Ĩ ℂ (Õ X c) z₀ :=
  ((a (c.succAbove 0)).div (a c) b).prod
    ((a (c.succAbove 1)).div (a c) b)
lemma Β
    (G : Ò) (k : ℕ) (i : G.IsHomogeneous k)
    (X : Fin 3 → ℂ → ℂ) (c : Fin 3) (z : ℂ)
    (e : X c z ≠ 0) (b : MvPolynomial.eval (λ a ↦ X a z) G = 0) :
    Î (Í c G) (Õ X c z) = 0 := by
  let x := λ a ↦ X a z
  let v := λ a ↦ x (c.succAbove a) / x c
  let y := Đ (α := λ _ : Fin 3 ↦ ℂ) c 1 v
  have g : (λ a ↦ x c * y a) = x := ᾈ c x e
  have d := Ϲ i y (x c)
  rw [g, b] at d
  have f : MvPolynomial.eval y G = 0 :=
    (mul_eq_zero.1 d.symm).resolve_left (Ğ k e)
  have h : Î (Í c G) (Õ X c z) =
      MvPolynomial.eval v (Í c G) := by
    apply congrArg (λ a : Fin 2 → ℂ ↦ MvPolynomial.eval a (Í c G))
    funext a
    fin_cases a <;> rfl
  rw [h, Ϩ]
  exact f
lemma ζ
    (G : Ò) (k : ℕ) (h : G.IsHomogeneous k)
    (X : Fin 3 → ℂ → ℂ) (c : Fin 3) (z₀ : ℂ)
    (g : ě (X c) z₀) (f : X c z₀ ≠ 0)
    (b : ∀ᶠ z in 𝓝 z₀, MvPolynomial.eval (λ a ↦ X a z) G = 0) :
    ∀ᶠ z in 𝓝 z₀, Î (Í c G)
      (Õ X c z) = 0 := by
  filter_upwards [g.eventually_ne f, b] with z d e
  exact Β G k h X c z d e
lemma ό
    (I : Finset ℕ) (j : ℕ → ℕ) (T : ℕ → Ò)
    (d k : ℕ) (hhom : ∀ α ∈ I, (T α).IsHomogeneous (d-k*j α))
    (hbound : ∀ α ∈ I, k*j α ≤ d)
    (X : Fin 3 → ℂ → ℂ) (c : Fin 3) (z w : ℂ) (hc : X c z ≠ 0) :
    (∑ α ∈ I, w ^ j α * MvPolynomial.eval (λ a ↦ X a z) (T α)) =
      (X c z)^d * ∑ α ∈ I, (w/(X c z)^k)^j α *
        Î (Í c (T α)) (Õ X c z) := by
  rw [ᾳ I j T d k hhom hbound c (λ a ↦ X a z) hc w]
  congr 1
  apply ă rfl
  intro α hα
  congr 1
  apply congrArg (λ v : Fin 2 → ℂ ↦ MvPolynomial.eval v (Í c (T α)))
  funext a
  fin_cases a <;> rfl
lemma ὐ
    (I : Finset ℕ) (j : ℕ → ℕ) (T : ℕ → Ò)
    (d k : ℕ) (n : ∀ α ∈ I, (T α).IsHomogeneous (d-k*j α))
    (i : ∀ α ∈ I, k*j α ≤ d)
    (G : Ò) (w : G.IsHomogeneous k)
    (X : Fin 3 → ℂ → ℂ) (c : Fin 3) (z₀ w₀ : ℂ)
    (p : ∀ a, Ĩ ℂ (X a) z₀) (o : X c z₀ ≠ 0)
    (l : ∀ᶠ z in 𝓝 z₀, MvPolynomial.eval (λ a ↦ X a z) G = 0)
    (e : Ù Ï Ï)
    (v : (e : Ï → Ï) = ê (Í c G))
    (b : Õ X c z₀ ∈ e.source) (m : ℕ)
    (f : HAOAL
      (λ q : Ï ↦ ∑ α ∈ I,
        q.2 ^ j α * Î (Í c (T α)) (e.symm (q.1, 0)))
      ((Õ X c z₀).1, w₀ / X c z₀ ^ k) m) :
    HAOAL
      (λ q : Ï ↦ ∑ α ∈ I,
        q.2 ^ j α * MvPolynomial.eval (λ a ↦ X a q.1) (T α)) (z₀, w₀) m := by
  have t := ο X c z₀ p o
  have g := ζ G k w X c z₀ (p c).continuousAt o l
  have h := Υ I j
    (λ α ↦ Í c (T α)) (Í c G)
    e v (Õ X c) (X c) d k z₀ w₀ t (p c) o b g m f
  apply h.congr
  have r := (p c).continuousAt.eventually_ne o
  have u : ě (Prod.fst : Ï → ℂ) (z₀, w₀) := continuousAt_fst
  exact (u.tendsto.eventually r).mono λ q s ↦ by
    exact (ό I j T d k n i X c q.1 q.2 s).symm
lemma Ὅ
    (I : Finset ℕ) (j : ℕ → ℕ) (T : ℕ → Ò)
    (d k : ℕ) (o : ∀ α ∈ I, (T α).IsHomogeneous (d-k*j α))
    (l : ∀ α ∈ I, k*j α ≤ d)
    (G : Ò) (y : G.IsHomogeneous k)
    (X : Fin 3 → ℂ → ℂ) (c : Fin 3) (z₀ w₀ : ℂ)
    (t : ∀ a, Ĩ ℂ (X a) z₀) (s : X c z₀ ≠ 0)
    (n : ∀ᶠ z in 𝓝 z₀, MvPolynomial.eval (λ a ↦ X a z) G = 0)
    (e : Ù Ï Ï)
    (x : (e : Ï → Ï) = ê
      (ç (Í c G)))
    (b : (Õ X c z₀).swap ∈ e.source) (m : ℕ)
    (g : HAOAL
      (λ q : Ï ↦ ∑ α ∈ I,
        q.2 ^ j α * Î
          (ç (Í c (T α))) (e.symm (q.1, 0)))
      ((Õ X c z₀).2, w₀ / X c z₀ ^ k) m) :
    HAOAL
      (λ q : Ï ↦ ∑ α ∈ I,
        q.2 ^ j α * MvPolynomial.eval (λ a ↦ X a q.1) (T α)) (z₀, w₀) m := by
  have r := (λ p z₀ r ↦ by
      exact (((Å).analyticAt (p z₀)).comp (f := p) r).prod
        (((Ä).analyticAt (p z₀)).comp (f := p) r)) (Õ X c) z₀
    (ο X c z₀ t s)
  have i : ∀ᶠ z in 𝓝 z₀,
      Î (ç (Í c G))
        (Õ X c z).swap = 0 := by
    simpa only [ų, Prod.swap_swap] using
      ζ G k y X c z₀ (t c).continuousAt s n
  have h := Υ I j
    (λ α ↦ ç (Í c (T α)))
    (ç (Í c G))
    e x (λ z ↦ (Õ X c z).swap) (X c) d k z₀ w₀
    r (t c) s b i m g
  simp [ų, Prod.swap_swap] at h
  apply h.congr
  have u := (t c).continuousAt.eventually_ne s
  have w : ě (Prod.fst : Ï → ℂ) (z₀, w₀) := continuousAt_fst
  exact (w.tendsto.eventually u).mono λ q v ↦ by
    exact (ό I j T d k o l X c q.1 q.2 v).symm
lemma ύ
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → Ó)
    (u : ℕ) (f : ∀ α ∈ I, u ≤ α + j α)
    (G : Ó) (p V : Ï)
    (h : Î G p = 0)
    (c : Î (MvPolynomial.pderiv 1 G) p ≠ 0)
    (a : Finset ℂ) (m : ℕ)
    (d : ∀ᶠ s : ℂ in 𝓝 0, s ∉ a →
      Ý
        (λ i : Fin 2 ↦ if i = 0 then (p + s • V).1 else (p + s • V).2)
        m (þ I j R G s)) :
    ∃ e : Ù Ï Ï,
      (e : Ï → Ï) = ê G ∧
      p ∈ e.source ∧ Ĩ ℂ e.symm (e p) ∧
      ∀ n < m, iteratedFDeriv ℂ n
        (λ q : Ï =>
          ∑ α ∈ I.filter (λ α ↦ α + j α = u),
            q.2 ^ j α * Î (R α) (e.symm (q.1, 0)))
        (p.1, ó G p V) = 0 := by
  obtain ⟨e, g, b, k⟩ := ὦ G p c
  have hi' : Ĩ ℂ e.symm (e p) := by simpa only [g] using k
  refine ⟨e, g, b, hi', ?_⟩
  exact ᾲ I j R u f G e g
    (ó G p) p V b hi' (Χ G p)
    h a m d
lemma 𝒦
    (I : Finset ℕ) (j : ℕ → ℕ) (T : ℕ → Ò)
    (u : ℕ) (r : ∀ α ∈ I, u ≤ α + j α)
    (d k : ℕ) (t : ∀ α ∈ I, (T α).IsHomogeneous (d-k*j α))
    (n : ∀ α ∈ I, k*j α ≤ d)
    (G : Ò) (B : G.IsHomogeneous k)
    (X : Fin 3 → ℂ → ℂ) (c : Fin 3) (z₀ w₀ : ℂ)
    (E : ∀ a, Ĩ ℂ (X a) z₀) (y : X c z₀ ≠ 0)
    (i : ∀ᶠ z in 𝓝 z₀, MvPolynomial.eval (λ a ↦ X a z) G = 0)
    (g : Î (MvPolynomial.pderiv 1 (Í c G))
      (Õ X c z₀) ≠ 0)
    (V : Ï)
    (f : ó (Í c G)
      (Õ X c z₀) V = w₀ / X c z₀ ^ k)
    (b : Finset ℂ) (m : ℕ)
    (l : ∀ᶠ s : ℂ in 𝓝 0, s ∉ b →
      Ý
        (λ a : Fin 2 ↦ if a = 0 then (Õ X c z₀ + s • V).1
          else (Õ X c z₀ + s • V).2)
        m (þ I j (λ α ↦ Í c (T α))
          (Í c G) s)) :
    HAOAL
      (λ q : Ï ↦ ∑ α ∈ I.filter (λ α ↦ α + j α = u),
        q.2 ^ j α * MvPolynomial.eval (λ a ↦ X a q.1) (T α)) (z₀, w₀) m := by
  let p := Õ X c z₀
  let A := Í c G
  let R : ℕ → Ó := λ α ↦ Í c (T α)
  have w : Î A p = 0 :=
    Β G k B X c z₀ y i.self_of_nhds
  obtain ⟨e, x, C, D, o⟩ := ύ
    I j R u r A p V w g b m l
  have hi' : Ĩ ℂ e.symm (p.1, 0) := by
    have v : e p = (p.1, (0 : ℂ)) := by
      rw [x]
      change (p.1, Î A p) = (p.1, 0)
      rw [w]
    rwa [v] at D
  have h : HAOAL
      (λ q : Ï ↦ ∑ α ∈ I.filter (λ α ↦ α + j α = u),
        q.2 ^ j α * Î (R α) (e.symm (q.1, 0)))
      (p.1, w₀ / X c z₀ ^ k) m := by
    rw [← f]
    exact Ϗ
      (Ϯ I j R u e.symm p.1 (ó A p V) hi') m o
  exact ὐ (I.filter (λ α ↦ α + j α = u)) j T d k
    (λ α hα ↦ t α (Finset.mem_filter.1 hα).1)
    (λ α hα ↦ n α (Finset.mem_filter.1 hα).1) G B X c z₀ w₀ E y i
    e x C m h
lemma Ὂ
    (I : Finset ℕ) (j : ℕ → ℕ) (T : ℕ → Ò)
    (u : ℕ) (x : ∀ α ∈ I, u ≤ α + j α)
    (d k : ℕ) (y : ∀ α ∈ I, (T α).IsHomogeneous (d-k*j α))
    (r : ∀ α ∈ I, k*j α ≤ d)
    (G : Ò) (H : G.IsHomogeneous k)
    (X : Fin 3 → ℂ → ℂ) (c : Fin 3) (z₀ w₀ : ℂ)
    (L : ∀ a, Ĩ ℂ (X a) z₀) (F : X c z₀ ≠ 0)
    (n : ∀ᶠ z in 𝓝 z₀, MvPolynomial.eval (λ a ↦ X a z) G = 0)
    (v : Î (MvPolynomial.pderiv 0 (Í c G))
      (Õ X c z₀) ≠ 0)
    (V : Ï)
    (g : ó (Í c G)
      (Õ X c z₀) V = w₀ / X c z₀ ^ k)
    (b : Finset ℂ) (m : ℕ)
    (o : ∀ᶠ s : ℂ in 𝓝 0, s ∉ b →
      Ý
        (λ a : Fin 2 ↦ if a = 0 then (Õ X c z₀ + s • V).1
          else (Õ X c z₀ + s • V).2)
        m (þ I j (λ α ↦ Í c (T α))
          (Í c G) s)) :
    HAOAL
      (λ q : Ï ↦ ∑ α ∈ I.filter (λ α ↦ α + j α = u),
        q.2 ^ j α * MvPolynomial.eval (λ a ↦ X a q.1) (T α)) (z₀, w₀) m := by
  let p := Õ X c z₀
  let A := Í c G
  let R : ℕ → Ó := λ α ↦ Í c (T α)
  have J : Î A p = 0 :=
    Β G k H X c z₀ F n.self_of_nhds
  have w : Î (ç A) p.swap = 0 := by
    simpa only [ų, Prod.swap_swap] using J
  have h : Î
      (MvPolynomial.pderiv 1 (ç A)) p.swap ≠ 0 := by
    rwa [ϟ]
  have f : ó (ç A) p.swap V.swap =
      w₀ / X c z₀ ^ k := by
    rw [ᾬ]
    exact g
  have i : ∀ᶠ s : ℂ in 𝓝 0, s ∉ b →
      Ý
        (λ a : Fin 2 ↦ if a = 0 then (p.swap + s • V.swap).1 else (p.swap + s • V.swap).2)
        m (þ I j (λ α ↦ ç (R α))
          (ç A) s) := by
    filter_upwards [o] with s B C
    rw [← ὼ]
    exact (ᾮ
      (þ I j R A s) (p + s • V) m).2 (B C)
  obtain ⟨e, E, B, K, t⟩ := ύ
    I j (λ α ↦ ç (R α)) u x
    (ç A) p.swap V.swap w h b m i
  have hi' : Ĩ ℂ e.symm (p.2, 0) := by
    have D : e p.swap = (p.2, (0 : ℂ)) := by
      rw [E]
      change (p.2, Î (ç A) p.swap) = (p.2, 0)
      rw [w]
    rwa [D] at K
  have l : HAOAL
      (λ q : Ï ↦ ∑ α ∈ I.filter (λ α ↦ α + j α = u),
        q.2 ^ j α * Î (ç (R α)) (e.symm (q.1, 0)))
      (p.2, w₀ / X c z₀ ^ k) m := by
    rw [← f]
    exact Ϗ
      (Ϯ I j (λ α ↦ ç (R α)) u e.symm
        p.2 (ó (ç A) p.swap V.swap) hi') m t
  exact Ὅ (I.filter (λ α ↦ α + j α = u)) j T d k
    (λ α hα ↦ y α (Finset.mem_filter.1 hα).1)
    (λ α hα ↦ r α (Finset.mem_filter.1 hα).1) G H X c z₀ w₀ L F n
    e E B m l
lemma Ω
    (G : Ó) (p : Ï) :
    ó G p ≠ 0 ↔
      Î (MvPolynomial.pderiv 0 G) p ≠ 0 ∨
      Î (MvPolynomial.pderiv 1 G) p ≠ 0 := by
  constructor
  · intro h
    by_cases b : Î (MvPolynomial.pderiv 0 G) p ≠ 0
    · exact Or.inl b
    · right
      intro d
      apply h
      apply Ð
      intro z
      simp [ó, not_ne_iff.1 b, d]
  · intro h
    rcases h with b | d
    · intro e
      have c := congrArg (λ L : Ï →L[ℂ] ℂ ↦ L (1, 0)) e
      apply b
      simpa [ó] using c
    · exact (λ G p a ↦ by
      intro h
      have c := congrArg (λ L : Ï →L[ℂ] ℂ ↦ L (0, 1)) h
      apply a
      simpa [ó] using c) G p d
lemma Ὄ
    (I : Finset ℕ) (j : ℕ → ℕ) (T : ℕ → Ò)
    (u : ℕ) (l : ∀ α ∈ I, u ≤ α + j α)
    (d k : ℕ) (n : ∀ α ∈ I, (T α).IsHomogeneous (d-k*j α))
    (h : ∀ α ∈ I, k*j α ≤ d)
    (G : Ò) (r : G.IsHomogeneous k)
    (X : Fin 3 → ℂ → ℂ) (c : Fin 3) (z₀ w₀ : ℂ)
    (p : ∀ a, Ĩ ℂ (X a) z₀) (o : X c z₀ ≠ 0)
    (i : ∀ᶠ z in 𝓝 z₀, MvPolynomial.eval (λ a ↦ X a z) G = 0)
    (g : Î (MvPolynomial.pderiv 0 (Í c G))
      (Õ X c z₀) ≠ 0 ∨
      Î (MvPolynomial.pderiv 1 (Í c G))
      (Õ X c z₀) ≠ 0)
    (V : Ï)
    (e : ó (Í c G)
      (Õ X c z₀) V = w₀ / X c z₀ ^ k)
    (b : Finset ℂ) (m : ℕ)
    (f : ∀ᶠ s : ℂ in 𝓝 0, s ∉ b →
      Ý
        (λ a : Fin 2 ↦ if a = 0 then (Õ X c z₀ + s • V).1
          else (Õ X c z₀ + s • V).2)
        m (þ I j (λ α ↦ Í c (T α))
          (Í c G) s)) :
    HAOAL
      (λ q : Ï ↦ ∑ α ∈ I.filter (λ α ↦ α + j α = u),
        q.2 ^ j α * MvPolynomial.eval (λ a ↦ X a q.1) (T α)) (z₀, w₀) m := by
  rcases g with h0 | h1
  · exact Ὂ I j T u l d k n h
      G r X c z₀ w₀ p o i h0 V e b m f
  · exact 𝒦 I j T u l d k n h
      G r X c z₀ w₀ p o i h1 V e b m f
lemma Ὃ
    (I : Finset ℕ) (j : ℕ → ℕ) (T : ℕ → Ò)
    (u : ℕ) (l : ∀ α ∈ I, u ≤ α + j α)
    (d k : ℕ) (n : ∀ α ∈ I, (T α).IsHomogeneous (d-k*j α))
    (h : ∀ α ∈ I, k*j α ≤ d)
    (G : Ò) (r : G.IsHomogeneous k)
    (X : Fin 3 → ℂ → ℂ) (c : Fin 3) (z₀ w₀ : ℂ)
    (p : ∀ a, Ĩ ℂ (X a) z₀) (o : X c z₀ ≠ 0)
    (i : ∀ᶠ z in 𝓝 z₀, MvPolynomial.eval (λ a ↦ X a z) G = 0)
    (e : ó (Í c G)
      (Õ X c z₀) ≠ 0)
    (V : Ï)
    (f : ó (Í c G)
      (Õ X c z₀) V = w₀ / X c z₀ ^ k)
    (b : Finset ℂ) (m : ℕ)
    (g : ∀ᶠ s : ℂ in 𝓝 0, s ∉ b →
      Ý
        (λ a : Fin 2 ↦ if a = 0 then (Õ X c z₀ + s • V).1
          else (Õ X c z₀ + s • V).2)
        m (þ I j (λ α ↦ Í c (T α))
          (Í c G) s)) :
    HAOAL
      (λ q : Ï ↦ ∑ α ∈ I.filter (λ α ↦ α + j α = u),
        q.2 ^ j α * MvPolynomial.eval (λ a ↦ X a q.1) (T α)) (z₀, w₀) m := Ὄ I j T u l d k n h
    G r X c z₀ w₀ p o i
    ((Ω _ _).1 e)
    V f b m g
lemma 𝒱 {K ι : Type*} [Field K] [ŀ ι]
    (P : ι → ĩ K) (d : ∀ i, (P i).eval 0 ≠ 0) :
    ∃ E : Finset K, 0 ∉ E ∧ ∀ s ∉ E, ∀ i, (P i).eval s ≠ 0 := by
  have b : ∀ i, P i ≠ 0 := by
    intro i c
    exact d i (by simp [c])
  let E := Finset.univ.biUnion (λ i ↦ (P i).roots.toFinset)
  have a : ∀ s, s ∈ E ↔ ∃ i, (P i).eval s = 0 := by aesop
  refine ⟨E, ?_, ?_⟩
  · grind
  · grind
def Ċ {K : Type*} [Field K] {r n : ℕ}
    (P : Fin r → Fin n → Polynomial K) (s : K) (i : Fin r) : Fin n → K :=
  λ c ↦ (P i c).eval s
lemma ᾨ {K : Type*} [Field K] {r n : ℕ}
    (P : Fin r → Fin n → ĩ K)
    (hzero : ∀ i, Ċ P 0 i ≠ 0)
    (hsep : ∀ i j, i ≠ j → ∃ a b,
      Ċ P 0 i a * Ċ P 0 j b -
        Ċ P 0 i b * Ċ P 0 j a ≠ 0) :
    ∃ E : Finset K, 0 ∉ E ∧
      (∀ s ∉ E, ∀ i, Ċ P s i ≠ 0) ∧
      ∀ s ∉ E, ∀ i j, i ≠ j → ∃ a b,
        Ċ P s i a * Ċ P s j b -
          Ċ P s i b * Ċ P s j a ≠ 0 := by
  have hcoord : ∀ i, ∃ c, Ċ P 0 i c ≠ 0 := by
    intro i
    by_contra hn
    apply hzero i
    funext c
    exact Classical.not_not.1 (λ hc ↦ hn ⟨c, hc⟩)
  choose c hc using hcoord
  let Pairs := {z : Fin r × Fin r // z.1 ≠ z.2}
  have hpairs : ∀ z : Pairs, ∃ a b,
      Ċ P 0 z.1.1 a * Ċ P 0 z.1.2 b -
        Ċ P 0 z.1.1 b * Ċ P 0 z.1.2 a ≠ 0 :=
    λ z ↦ hsep z.1.1 z.1.2 z.2
  choose a b hab using hpairs
  let tests : Fin r ⊕ Pairs → ĩ K := Sum.elim
    (λ i ↦ P i (c i))
    (λ z ↦ P z.1.1 (a z) * P z.1.2 (b z) -
      P z.1.1 (b z) * P z.1.2 (a z))
  have htests : ∀ z, (tests z).eval 0 ≠ 0 := by
    intro z
    cases z with
    | inl i => exact hc i
    | inr z => simpa [tests, Ċ] using hab z
  obtain ⟨E, hE0, hE⟩ := 𝒱 tests htests
  refine ⟨E, hE0, ?_, ?_⟩
  · intro s hs i hz
    apply hE s hs (Sum.inl i)
    exact congrFun hz (c i)
  · intro s hs i j hne
    let z : Pairs := ⟨(i, j), hne⟩
    refine ⟨a z, b z, ?_⟩
    simpa [tests, Ċ, z] using hE s hs (Sum.inr z)
lemma ᾧ {K : Type*} [Field K] {r n : ℕ}
    (P : Fin r → Fin n → ĩ K)
    (d : ∀ i, Ċ P 0 i ≠ 0)
    (k : ð
      (λ i ↦ ä K (Ċ P 0 i) (d i))) :
    ∃ E : Finset K, 0 ∉ E ∧
      ∃ c : ∀ s ∉ E, ∀ i, Ċ P s i ≠ 0,
        ∀ s (h : s ∉ E), ð
          (λ i ↦ ä K (Ċ P s i) (c s h i)) := by
  have g : ∀ i j, i ≠ j → ∃ a b,
      Ċ P 0 i a * Ċ P 0 j b -
        Ċ P 0 i b * Ċ P 0 j a ≠ 0 := by
    intro i j f
    exact Ὕ _ _ (d i) (d j)
      (λ p ↦ f (k p))
  obtain ⟨E, m, c, e⟩ :=
    ᾨ P d g
  refine ⟨E, m, c, ?_⟩
  intro s h i j l
  by_contra f
  obtain ⟨a, b, o⟩ := e s h i j f
  exact ἢ (Ċ P s i)
    (Ċ P s j) (c s h i) (c s h j) a b o l
def ϕ {r : ℕ} (c : Fin r → Fin 3)
    (p : Fin r × Fin 2 → Polynomial ℂ) : Fin r → Fin 3 → Polynomial ℂ :=
  λ i ↦ (c i).insertNth 1 (λ j ↦ p (i, j))
lemma Γ {r : ℕ} (c : Fin r → Fin 3)
    (p : Fin r × Fin 2 → ĩ ℂ) (s : ℂ) (i : Fin r) :
    Ċ (ϕ c p) s i =
      Ŵ (c i) (λ j ↦ (p (i, j)).eval s) := by
  funext j
  by_cases a : j = c i
  · subst j
    simp [Ċ, ϕ, Ŵ]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq a
    simp [Ċ, ϕ, Ŵ]
lemma ΐ {r : ℕ} (c : Fin r → Fin 3)
    (p : Fin r × Fin 2 → ĩ ℂ)
    (d : ð
      (ń c (λ ij ↦ (p ij).eval 0))) :
    ∃ E : Finset ℂ, 0 ∉ E ∧ ∀ s ∉ E, ð
      (ń c (λ ij ↦ (p ij).eval s)) := by
  let P := ϕ c p
  have b : ∀ i, Ċ P 0 i ≠ 0 := by
    intro i
    rw [Γ]
    exact ŗ _ _
  have e : ð
      (λ i ↦ ä ℂ (Ċ P 0 i) (b i)) := by
    unfold ń ő at d
    simpa only [P, Γ] using d
  obtain ⟨E, g, f, a⟩ := ᾧ P b e
  refine ⟨E, g, ?_⟩
  intro s h
  unfold ń ő
  simpa only [P, Γ] using a s h
lemma Ἢ {F : Ò}
    (c : Fin 3) (z : Fin 2 → ℂ) (m : ℕ)
    (h : ġ F (ő c z) m) :
    Ý z m (Í c F) := by
  have a := h c (ά c z)
  have b := (Ἤ c (ő c z) F m).2 a
  rw [Ῑ, ή] at b
  aesop
def Ě (r d : ℕ) (m : Fin r → ℕ) : Prop :=
  ∀ p : 𝓀 r,
    ∃ F : MvPolynomial (Fin 3) ℂ,
      F ≠ 0 ∧ F.IsHomogeneous d ∧
      ∀ i, ġ F (p.1 i) (m i)
lemma ᾆ {r d : ℕ} {m : Fin r → ℕ}
    (h : Ě r d m) (N : ℕ) :
    Ě r (d * N) (λ i ↦ m i * N) := by
  intro p
  obtain ⟨F, b, a, c⟩ := h p
  exact ⟨F ^ N, Ğ N b, a.pow N,
    λ i ↦ Ά (c i) N⟩
def ϱ {K σ ρ κ : Type*} [CommRing K]
    (A : Matrix ρ κ (MvPolynomial σ K)) (p : σ → Polynomial K) :
    Matrix ρ κ (Polynomial K) :=
  λ a b ↦ MvPolynomial.eval₂ Polynomial.C p (A a b)
lemma ῶ {K σ ρ κ : Type*} [ķ K]
    (A : Matrix ρ κ (ē σ K)) (p : σ → ĩ K) (s : K) :
    (ϱ A p).map (Ö s) =
      A.map (MvPolynomial.eval (λ j ↦ (p j).eval s)) := by
  have a : (Ö s).comp (Polynomial.C : K →+* ĩ K) =
      RingHom.id K := by
    ext x
    simp
  funext row col
  change (Ö s)
      (MvPolynomial.eval₂Hom Polynomial.C p (A row col)) = _
  rw [MvPolynomial.map_eval₂Hom, a]
  rfl
lemma Ϡ {K σ ρ κ : Type*} [ķ K] [ŀ κ]
    (A : Matrix ρ κ (ē σ K)) (p : σ → ĩ K)
    (s : K) (v : κ → K) :
    ((ϱ A p).map (Ö s)).mulVec v =
      Ż A (λ j ↦ (p j).eval s) v := by
  rw [ῶ]
  rfl
lemma Ἥ
    {K σ ρ κ : Type*} [Field K] [Infinite K]
    [ŀ κ] [ŀ ρ] [ĝ κ] [ĝ ρ]
    (A : Matrix ρ κ (ē σ K)) (p : σ → ĩ K) (E : Finset K)
    (a : ∀ s ∉ E, ∃ v : κ → K, v ≠ 0 ∧
      Ż A (λ j ↦ (p j).eval s) v = 0) :
    ∃ q : κ → ĩ K, (∃ i, (q i).coeff 0 ≠ 0) ∧
      (ϱ A p).mulVec q = 0 := by
  apply Ἦ (ϱ A p) E
  intro s d
  obtain ⟨v, c, b⟩ := a s d
  exact ⟨v, c, by rw [Ϡ]; exact b⟩
lemma ἇ {r d : ℕ} {m : Fin r → ℕ}
    (k : Ě r d m)
    (c : Fin r → Fin 3) (p : Fin r × Fin 2 → ĩ ℂ)
    (e : ð
      (ń c (λ a ↦ (p a).eval 0))) :
    ∃ E : Finset ℂ, 0 ∉ E ∧ ∀ s ∉ E,
      ∃ v : ņ d → ℂ, v ≠ 0 ∧
        Ż (Ĕ c d m)
          (λ a ↦ (p a).eval s) v = 0 := by
  obtain ⟨E, g, n⟩ := ΐ c p e
  refine ⟨E, g, ?_⟩
  intro s h
  obtain ⟨F, l, f, b⟩ := k
    ⟨ń c (λ a ↦ (p a).eval s), n s h⟩
  apply (Ὓ c d m
    (λ a ↦ (p a).eval s)).1
  refine ⟨⟨F, f⟩, l, ?_⟩
  intro i
  exact Ἢ (c i) (λ j ↦ (p (i, j)).eval s) (m i) (b i)
lemma ἅ {r d : ℕ} {m : Fin r → ℕ}
    (b : Ě r d m)
    (c : Fin r → Fin 3) (p : Fin r × Fin 2 → ĩ ℂ)
    (a : ð
      (ń c (λ ij ↦ (p ij).eval 0))) :
    ∃ q : ņ d → ĩ ℂ,
      (∃ i, (q i).coeff 0 ≠ 0) ∧
      (ϱ (Ĕ c d m) p).mulVec q = 0 := by
  obtain ⟨E, _, e⟩ := ἇ b c p a
  exact Ἥ
    (Ĕ c d m) p E e
lemma ὅ {r d : ℕ} (m : Fin r → ℕ)
    (c : Fin r → Fin 3) (p : Fin r × Fin 2 → ĩ ℂ)
    (q : ņ d → ĩ ℂ)
    (g : (ϱ (Ĕ c d m) p).mulVec q = 0)
    (s : ℂ) :
    ∀ i, Ý (λ j ↦ (p (i,j)).eval s) (m i)
      (Í (c i) ((Ľ d q).eval (ċ s))) := by
  have a := ῴ
    (ϱ (Ĕ c d m) p) q g s
  rw [Ϡ] at a
  let F := (ĉ (R := ℂ) d).symm (λ ν ↦ (q ν).eval s)
  have e : ĉ d F = λ ν ↦ (q ν).eval s :=
    (ĉ d).apply_symm_apply _
  have b := (Ζ c d m (λ f ↦ (p f).eval s) F).2
    (by rw [e]; exact a)
  simpa only [Ὗ, F] using b
lemma ᾙ {r d : ℕ} {m : Fin r → ℕ}
    (f : Ě r d m)
    (c : Fin r → Fin 3) (p : Fin r × Fin 2 → ĩ ℂ)
    (b : ð
      (ń c (λ ij ↦ (p ij).eval 0))) :
    ∃ S : À,
      S.coeff 0 ≠ 0 ∧ (∀ α, (S.coeff α).IsHomogeneous d) ∧
      ∀ s i, Ý (λ j ↦ (p (i,j)).eval s) (m i)
        (Í (c i) (S.eval (ċ s))) := by
  obtain ⟨q, a, e⟩ := ἅ f c p b
  exact ⟨Ľ d q, Ὀ d q a,
    ι d q, ὅ m c p q e⟩
lemma Ἀ {r d : ℕ} {m : Fin r → ℕ}
    (x : Ě r d m)
    (c : Fin r → Fin 3) (p : Fin r × Fin 2 → ĩ ℂ)
    (l : ð
      (ń c (λ ij ↦ (p ij).eval 0)))
    (G : Ò) (k : ℕ)
    (y : G.IsHomogeneous k) (g : ¬IsUnit G) (w : 0 < k) :
    ∃ (I : Finset ℕ) (j : ℕ → ℕ) (T : ℕ → Ò) (u : ℕ),
      (∀ α ∈ I, ¬G ∣ T α) ∧
      (∀ α ∈ I, j α ≤ d / k ∧ (T α).IsHomogeneous (d - k * j α)) ∧
      (∀ α ∈ I, u ≤ α + j α) ∧ u ≤ d / k ∧
      (I.filter (λ α ↦ α + j α = u)).Nonempty ∧
      ((ļ (I.filter (λ α ↦ α + j α = u)) j T).map
        (ú (Ī ({G} : Set (Ò))))) ≠ 0 ∧
      ∀ s i, Ý (λ z ↦ (p (i,z)).eval s) (m i)
        (þ I j
          (λ α ↦ Í (c i) (T α))
          (Í (c i) G) s) := by
  obtain ⟨S, f, e, a⟩ := ᾙ x c p l
  obtain ⟨j, T, u, b, o, t, q, v, n, h⟩ :=
    ὣ S G d k e y g w f
  refine ⟨S.support, j, T, u, o, t, q, v, n, ?_, ?_⟩
  · simpa only [Ᾱ] using h
  · intro s i
    rw [← ῑ S G j T b (c i) s]
    exact a s i
def ū (p : Ï) (a : Fin 2) : ℂ := if a = 0 then p.1 else p.2
def ů (p V : Ï) (a : Fin 2) : Polynomial ℂ :=
  Polynomial.C (ū p a) + Polynomial.X * Polynomial.C (ū V a)
@[simp] lemma ῢ (p V : Ï) (a : Fin 2) (s : ℂ) :
    (ů p V a).eval s = ū (p+s • V) a := by
  simp only [ů, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_X]
  dsimp only [ū]
  split_ifs <;> simp
lemma Ῐ {r : ℕ}
    (c : Fin r → Fin 3) (p V : Fin r → Ï)
    (a : ð (λ b ↦ ő (c b) (ū (p b)))) :
    ð (ń c
      (λ ba ↦ (ů (p ba.1) (V ba.1) ba.2).eval 0)) := by aesop
lemma ἃ {r d : ℕ} {m : Fin r → ℕ}
    (U : Ě r d m)
    (G : Ò) (k : ℕ)
    (K : G.IsHomogeneous k) (D : 0 < k)
    (X : Fin 3 → ℂ → ℂ) (c : Fin r → Fin 3) (z w : Fin r → ℂ)
    (N : ∀ b, z b ≠ 0) (R : ∀ b, X (c b) (z b) ≠ 0)
    (S : ∀ b a, Ĩ ℂ (X a) (z b))
    (y : ∀ t : ℂ, t ≠ 0 → MvPolynomial.eval (λ a ↦ X a t) G = 0)
    (A : ð (λ b ↦ ő (c b)
      (ū (Õ X (c b) (z b)))))
    (f : ∀ b, ó (Í (c b) G)
      (Õ X (c b) (z b)) ≠ 0) :
    ∃ F : À,
      (∀ n, (F.coeff n).IsHomogeneous (d-k*n)) ∧
      (∀ n, F.coeff n ≠ 0 → k*n ≤ d) ∧
      F.map (ú (Ī ({G} : Set (Ò)))) ≠ 0 ∧
      ∀ b, HAOAL
        (Ĳ X F)
        (z b,w b) (m b) := by
  let g : Fin r → Ï := λ b ↦ Õ X (c b) (z b)
  have i : ∀ b, ∃ V : Ï,
      ó (Í (c b) G) (g b) V =
        w b / X (c b) (z b) ^ k := by
    intro b
    exact ῡ _ _
      ((Ω _ _).1 (f b)) _
  choose V hV using i
  let l : Fin r × Fin 2 → ĩ ℂ := λ ba =>
    ů (g ba.1) (V ba.1) ba.2
  have J := Ῐ c g V A
  obtain ⟨I,j,T,u,M,o,B,W,L,E,p⟩ :=
    Ἀ U c l J G k K
      (ἤ K D) D
  let e := I.filter (λ α ↦ α+j α=u)
  let F := ļ e j T
  have C : ∀ α ∈ e, (T α).IsHomogeneous (d-k*j α) :=
    λ α hα ↦ (o α (Finset.mem_filter.1 hα).1).2
  have x : ∀ α ∈ e, j α ≤ d/k :=
    λ α hα ↦ (o α (Finset.mem_filter.1 hα).1).1
  refine ⟨F, ὒ e j T d k C, ?_, E, ?_⟩
  · intro n Q
    have J := ἰ e j T (d/k) n x Q
    have H := (Nat.le_div_iff_mul_le D).1 J
    simpa only [Nat.mul_comm] using H
  · intro b
    have v : ∀ᶠ t in 𝓝 (z b), MvPolynomial.eval (λ a ↦ X a t) G = 0 :=
      (eventually_ne_nhds (N b)).mono λ t O ↦ y t O
    have P : ∀ᶠ s : ℂ in 𝓝 0, s ∉ (∅ : Finset ℂ) →
        Ý (ū (g b+s • V b)) (m b)
          (þ I j (λ α ↦ Í (c b) (T α))
            (Í (c b) G) s) := Ç λ s _ ↦ by
        simpa only [l, ῢ] using p s b
    have h := Ὃ I j T u B d k
      (λ α hα ↦ (o α hα).2)
      (λ α hα ↦ by
        have H := (Nat.le_div_iff_mul_le D).1 (o α hα).1
        simpa only [Nat.mul_comm] using H)
      G K X (c b) (z b) (w b) (S b) (R b) v (f b) (V b) (hV b)
      ∅ (m b) P
    apply h.congr
    exact Ç λ q ↦ by
      simp [Ĳ, F, ļ, e,
        Polynomial.map_sum, É, mul_comm]
def Ħ {τ : ℂ} (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0)
    (a : Fin 9 → ℂ) (b : ∀ i, a i ≠ 0) :
    Į τ 9 (∏ i, -a i) := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    Ÿ hτ hτ0 a b
lemma ἲ {τ : ℝ} (a : 0 < τ) (b : τ < 1)
    (hτ : ‖(τ : ℂ)‖ < 1) (hτ0 : (τ : ℂ) ≠ 0) (ξ : Fin 9 → ℝ)
    (c : ∀ i, ((τ ^ ξ i : ℝ) : ℂ) ≠ 0) :
    (Ħ hτ hτ0 (λ i ↦ ((τ ^ ξ i : ℝ) : ℂ)) c).1 =
      (ű a b ξ).1 := rfl
lemma Ą {f : ℂ → ℂ} {z : ℂ} (a : f z = 0) (w : ℂ) : f w = (w - z) * dslope f z w := by
  have := sub_smul_dslope f z w; rw [a, sub_zero, smul_eq_mul] at this; exact this.symm
lemma ϛ {f : ℂ → ℂ} {m : ℕ} (hf : HAOAL f 0 m) {k : ℕ} (hk : k < m) :
    Tendsto (λ t : ℂ ↦ f t / t ^ k) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨p, ⟨r, hr⟩, hp0⟩ := hf
  obtain ⟨ρ, hρ0, hρr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ENNReal.ofReal ρ < r := by
    rcases eq_or_ne r ⊤ with rfl | hne
    · exact ⟨1, zero_lt_one, by simp⟩
    · refine ⟨r.toReal / 2, half_pos (ENNReal.toReal_pos hr.r_pos.ne' hne), ?_⟩
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hne]
      exact ENNReal.half_lt_self hr.r_pos.ne' hne
  let ρn : NNReal := ⟨ρ, hρ0.le⟩
  have hsum : Summable (λ n ↦ ‖p n‖ * ρ ^ n) :=
    p.summable_norm_mul_pow (r := ρn) (by
      have heq : (ρn : ENNReal) = ENNReal.ofReal ρ := (ENNReal.ofReal_eq_coe_nnreal hρ0.le).symm
      rw [heq]; exact lt_of_lt_of_le hρr hr.r_le)
  let C : ℝ := (∑' n, ‖p n‖ * ρ ^ n) / ρ ^ m
  have hbd : ∀ᶠ t : ℂ in 𝓝[≠] 0, ‖f t / t ^ k‖ ≤ C * ‖t‖ ^ (m - k) := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hρ0), æ] with t ht ht0
    have htn : ‖t‖ < ρ := by simpa [Metric.mem_ball] using ht
    have htr : t ∈ Metric.eball (0 : ℂ) r := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hρ0).2 htn) hρr.le
    have hhs : HasSum (λ n ↦ p n (λ _ ↦ t)) (f t) := by
      have := hr.hasSum htr; rwa [zero_add] at this
    have hle_n : ∀ n : ℕ, ‖p n (λ _ ↦ t)‖ ≤ (‖t‖ ^ m / ρ ^ m) * (‖p n‖ * ρ ^ n) := λ n ↦ by
      by_cases hnm : n < m
      · rw [hp0 n hnm]; simp
      · have hmle : m ≤ n := Nat.le_of_not_lt hnm
        calc ‖p n (λ _ ↦ t)‖ ≤ ‖p n‖ * ∏ _i : Fin n, ‖t‖ := (p n).le_opNorm _
          _ = ‖p n‖ * (‖t‖ ^ m * ‖t‖ ^ (n - m)) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Ń, ù hmle]
          _ ≤ ‖p n‖ * (‖t‖ ^ m * ρ ^ (n - m)) := by gcongr
          _ = (‖t‖ ^ m / ρ ^ m) * (‖p n‖ * ρ ^ n) := by
            have hρn : ρ ^ m * ρ ^ (n - m) = ρ ^ n := by rw [← Ń, ù hmle]
            field_simp [hρ0.ne']; rw [← hρn]; ring
    have hnorm : ‖f t‖ ≤ (‖t‖ ^ m / ρ ^ m) * ∑' n, ‖p n‖ * ρ ^ n := by
      rw [← hhs.tsum_eq]
      have hs := Summable.of_nonneg_of_le (λ _ ↦ Ģ _) hle_n (hsum.mul_left _)
      exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hle_n (hsum.mul_left _)).trans_eq tsum_mul_left)
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 ht0) k)]
    calc ‖f t‖ ≤ C * ‖t‖ ^ m := by dsimp [C]; linarith [show (‖t‖ ^ m / ρ ^ m) * ∑' n, ‖p n‖ * ρ ^ n = ((∑' n, ‖p n‖ * ρ ^ n) / ρ ^ m) * ‖t‖ ^ m by ring]
      _ = C * ‖t‖ ^ (m - k) * ‖t‖ ^ k := by rw [ı, ← Ń, Nat.sub_add_cancel hk.le]
  have hz : Tendsto (λ t : ℂ ↦ C * ‖t‖ ^ (m - k)) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : Tendsto (λ t : ℂ ↦ C * ‖t‖ ^ (m - k)) (𝓝 0) (𝓝 (C * ‖(0 : ℂ)‖ ^ (m - k))) :=
      (continuous_const.mul (continuous_norm.pow (m - k))).continuousAt
    rw [norm_zero, zero_pow (by omega), mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  exact squeeze_zero_norm' hbd hz

lemma ᾗ (R : ï) {z₀ : ℂ} {m : ℕ}
    (hA : ∀ j, Ĩ ℂ (R.coeff j) z₀) (hH : HAOAL (λ y : ō ↦ Ő R y.1 y.2) (z₀, 0) m) :
    ∀ k ≤ m, ∀ j < k, ∃ g : ℂ → ℂ, Ă ℂ g z₀ ∧ ∀ᶠ z in 𝓝 z₀, R.coeff j z = (z - z₀) ^ (k - j) * g z := by
  intro k hk; induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    have hp := ih (Nat.le_of_succ_le hk)
    let g0 : ∀ j < k, ℂ → ℂ := λ j hj ↦ Classical.choose (hp j hj)
    have hg0d : ∀ j (hj : j < k), Ă ℂ (g0 j hj) z₀ := λ j hj ↦ (Ú (hp j hj)).1
    have hg0e : ∀ j (hj : j < k), ∀ᶠ z in 𝓝 z₀, R.coeff j z = (z - z₀) ^ (k - j) * g0 j hj z := λ j hj ↦ (Ú (hp j hj)).2
    have hval0 : ∀ j ≤ k, (if hj : j < k then g0 j hj z₀ else R.coeff k z₀) = 0 := by
      let P : ĩ ℂ := ∑ j ∈ ė (k + 1), Polynomial.C (if hj : j < k then g0 j hj z₀ else R.coeff k z₀) * ĕ ^ j
      have hP0 : ∀ c : ℂ, P.eval c = 0 := λ c ↦ by
        have hcomp : HAOAL (λ t : ℂ ↦ Ő R (z₀ + t) (c * t)) 0 m :=
          HAOAL.comp (g := λ y : ō ↦ Ő R y.1 y.2) (f := λ t : ℂ ↦ (z₀ + t, c * t))
            (by simpa using hH) ((analyticAt_const.add analyticAt_id).prod (analyticAt_const.mul analyticAt_id))
        let val : ℕ → ℂ := λ j ↦ if hj : j < k then g0 j hj z₀ * c ^ j else if j = k then R.coeff k z₀ * c ^ k else 0
        have hPev : P.eval c = ∑ j ∈ R.support, val j := by
          simp only [P, É, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          have h1 : ∑ j ∈ ė (k + 1), (if hj : j < k then g0 j hj z₀ else R.coeff k z₀) * c ^ j =
              ∑ j ∈ ė (k + 1) ∪ R.support, val j := by
            rw [← Finset.sum_subset Finset.subset_union_left]
            · refine ă rfl λ j hj ↦ ?_
              have hj' : j < k + 1 := Finset.mem_range.1 hj
              dsimp only [val]; by_cases hjk : j < k
              · simp [hjk]
              · have hje : j = k := by omega
                subst hje; simp
            · intro j _ hjn; dsimp only [val]; have : ¬(j < k + 1) := by simpa [Finset.mem_range] using hjn
              simp [show ¬(j < k) by omega, show j ≠ k by omega]
          rw [h1]; symm; refine Finset.sum_subset Finset.subset_union_right λ j _ hjn ↦ ?_
          dsimp only [val]; by_cases hjk : j < k
          · rw [dif_pos hjk]
            have hR0 : R.coeff j = 0 := Polynomial.notMem_support_iff.1 hjn
            have he0 : ∀ᶠ z in 𝓝[≠] z₀, g0 j hjk z = 0 := by
              filter_upwards [nhdsWithin_le_nhds (hg0e j hjk), æ] with z hz hz0
              rw [hR0] at hz; exact (mul_eq_zero.1 hz.symm).resolve_left (Ğ _ (sub_ne_zero.2 hz0))
            have hlim := tendsto_nhds_unique ((hg0d j hjk).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
              (tendsto_const_nhds.congr' (he0.mono λ _ h ↦ h.symm))
            rw [hlim, zero_mul]
          · rw [dif_neg hjk]; by_cases hje : j = k
            · subst hje; simp [Polynomial.notMem_support_iff.1 hjn]
            · simp [hje]
        have hadd : ě (λ t : ℂ ↦ z₀ + t) 0 := (continuous_const.add continuous_id).continuousAt
        have hterm : ∀ j ∈ R.support, Tendsto (λ t : ℂ ↦ R.coeff j (z₀ + t) * (c * t) ^ j / t ^ k) (𝓝[≠] 0) (𝓝 (val j)) := λ j _ ↦ by
          dsimp only [val]; by_cases hjk : j < k
          · rw [dif_pos hjk]
            have hc : ě (λ t : ℂ ↦ g0 j hjk (z₀ + t) * c ^ j) 0 :=
              ((hg0d j hjk).continuousAt.comp_of_eq hadd (ĺ z₀)).mul continuousAt_const
            have hev : ∀ᶠ t : ℂ in 𝓝[≠] 0, R.coeff j (z₀ + t) * (c * t) ^ j / t ^ k = g0 j hjk (z₀ + t) * c ^ j := by
              have hpre : ∀ᶠ t : ℂ in 𝓝 0, R.coeff j (z₀ + t) = (z₀ + t - z₀) ^ (k - j) * g0 j hjk (z₀ + t) :=
                hadd.tendsto.eventually (by rw [ĺ]; exact hg0e j hjk)
              filter_upwards [nhdsWithin_le_nhds hpre, æ] with t ht ht0
              rw [ht, add_sub_cancel_left, ł]
              have hp : t ^ (k - j) * t ^ j = t ^ k := by rw [← Ń, Nat.sub_add_cancel hjk.le]
              field_simp [Ğ k ht0]; rw [← hp]; ring
            have hct : Tendsto (λ t : ℂ ↦ g0 j hjk (z₀ + t) * c ^ j) (𝓝[≠] 0) (𝓝 (g0 j hjk z₀ * c ^ j)) := by
              simpa [ĺ] using hc.tendsto.mono_left nhdsWithin_le_nhds
            exact hct.congr' (hev.mono λ _ h ↦ h.symm)
          · rw [dif_neg hjk]; by_cases hje : j = k
            · subst hje; rw [if_pos rfl]
              have hc : ě (λ t : ℂ ↦ R.coeff j (z₀ + t) * c ^ j) 0 :=
                ((hA j).continuousAt.comp_of_eq hadd (ĺ z₀)).mul continuousAt_const
              have hev : ∀ᶠ t : ℂ in 𝓝[≠] 0, R.coeff j (z₀ + t) * (c * t) ^ j / t ^ j = R.coeff j (z₀ + t) * c ^ j := by
                filter_upwards [æ] with t ht0; rw [ł]; field_simp [Ğ j ht0]
              have hct : Tendsto (λ t : ℂ ↦ R.coeff j (z₀ + t) * c ^ j) (𝓝[≠] 0) (𝓝 (R.coeff j z₀ * c ^ j)) := by
                simpa [ĺ] using hc.tendsto.mono_left nhdsWithin_le_nhds
              exact hct.congr' (hev.mono λ _ h ↦ h.symm)
            · rw [if_neg hje]; have hgt : k < j := by omega
              have hc : ě (λ t : ℂ ↦ R.coeff j (z₀ + t) * c ^ j * t ^ (j - k)) 0 :=
                (((hA j).continuousAt.comp_of_eq hadd (ĺ z₀)).mul continuousAt_const).mul (continuous_pow (j - k)).continuousAt
              have hev : ∀ᶠ t : ℂ in 𝓝[≠] 0, R.coeff j (z₀ + t) * (c * t) ^ j / t ^ k = R.coeff j (z₀ + t) * c ^ j * t ^ (j - k) := by
                filter_upwards [æ] with t ht0
                rw [ł, show t ^ j = t ^ k * t ^ (j - k) by rw [← Ń, ù hgt.le]]
                field_simp [Ğ k ht0]
              simpa [zero_pow (by omega : j - k ≠ 0)] using (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono λ _ h ↦ h.symm)
        have hsum : Tendsto (λ t : ℂ ↦ Ő R (z₀ + t) (c * t) / t ^ k) (𝓝[≠] 0) (𝓝 (P.eval c)) := by
          rw [hPev]; exact (tendsto_finsetSum R.support hterm).congr' (Eventually.of_forall λ t ↦ by simp [Ő, Polynomial.sum, Finset.sum_div])
        exact tendsto_nhds_unique hsum (ϛ hcomp hk)
      have hPeq0 : P = 0 := Polynomial.funext λ c ↦ by simpa using hP0 c
      intro j hj
      have hc := congrArg (λ q : ĩ ℂ ↦ q.coeff j) hPeq0
      simp only [P, Û, È, Polynomial.coeff_C_mul_X_pow] at hc
      rw [Þ j (λ i _ hij ↦ by simp [hij.symm]) (λ hn ↦ (hn (Finset.mem_range.2 (by omega))).elim)] at hc; simpa using hc
    intro j hj; by_cases hjk : j < k
    · have h0 : g0 j hjk z₀ = 0 := by simpa [hjk] using hval0 j hjk.le
      obtain ⟨U1, hU1, hR1⟩ := (hA j).eventually_analyticAt.exists_mem
      obtain ⟨U2, hU2, hEq⟩ := (hg0e j hjk).exists_mem
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU1 hU2)
      have hUd : DifferentiableOn ℂ (g0 j hjk) (Metric.ball z₀ r) := λ z hz ↦ by
        by_cases hzz : z = z₀
        · subst hzz; exact (hg0d j hjk).differentiableWithinAt
        · refine (((hR1 z (hball hz).1).differentiableAt.div ((differentiableAt_fun_id.sub_const z₀).pow _)
            (Ğ _ (sub_ne_zero.2 hzz))).congr_of_eventuallyEq (by
              filter_upwards [Metric.isOpen_ball.mem_nhds hz, isOpen_ne.mem_nhds hzz] with w hw hw0
              change g0 j hjk w = R.coeff j w / (w - z₀) ^ (k - j)
              rw [hEq w (hball hw).2, mul_div_cancel_left₀ _ (Ğ _ (sub_ne_zero.2 hw0))])).differentiableWithinAt
      have hU := Metric.ball_mem_nhds z₀ hr
      refine ⟨dslope (g0 j hjk) z₀, ((Â hU).2 hUd).differentiableAt hU, ?_⟩
      filter_upwards [hg0e j hjk] with z hz
      rw [hz, Ą h0 z, show k + 1 - j = (k - j) + 1 by omega, Ļ]; ring
    · have hje : j = k := by omega
      subst hje
      have h0 : R.coeff j z₀ = 0 := by simpa using hval0 j le_rfl
      obtain ⟨U, hU, hUd⟩ := (hA j).eventually_analyticAt.exists_mem
      refine ⟨dslope (R.coeff j) z₀, ((Â hU).2 (λ z hz ↦ (hUd z hz).differentiableAt.differentiableWithinAt)).differentiableAt hU,
        Eventually.of_forall λ z ↦ by rw [show j + 1 - j = 1 by omega, pow_one]; exact Ą h0 z⟩

lemma ώ {τ γ : ℂ} {n : ℤ} (hτ0 : τ ≠ 0) {f : ℂ → ℂ} (hf : f ∈ Į τ n γ)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0) {e : ℕ}
    (h0 : ∃ g : ℂ → ℂ, Ă ℂ g z₀ ∧ ∀ᶠ z in 𝓝 z₀, f z = (z - z₀) ^ e * g z) (k : ℤ) :
    ∃ g : ℂ → ℂ, Ă ℂ g (z₀ * τ ^ k) ∧ ∀ᶠ z in 𝓝 (z₀ * τ ^ k), f z = (z - z₀ * τ ^ k) ^ e * g z := by
  have sp : ∀ {w}, w ≠ 0 → (∃ g, Ă ℂ g w ∧ ∀ᶠ z in 𝓝 w, f z = (z - w) ^ e * g z) →
      ∃ g, Ă ℂ g (w * τ) ∧ ∀ᶠ z in 𝓝 (w * τ), f z = (z - w * τ) ^ e * g z := λ {w} hw ⟨g, hg, hge⟩ ↦ by
    refine ⟨λ z ↦ γ * (z / τ) ^ (-n) * τ ^ (-(e : ℤ)) * g (z / τ),
      (((Ø γ).mul ((differentiableAt_fun_id.div_const τ).zpow (Or.inl (by simp [hw, hτ0])))).mul
        (Ø _)).mul (DifferentiableAt.fun_comp' (g := g) (f := λ z ↦ z / τ) (w * τ)
          (by simpa [mul_div_cancel_right₀ w hτ0] using hg) (differentiableAt_fun_id.div_const τ)), ?_⟩
    have hpre : ∀ᶠ z in 𝓝 (w * τ), f (z / τ) = (z / τ - w) ^ e * g (z / τ) :=
      ((continuous_id.div_const τ).continuousAt (x := w * τ)).tendsto.eventually (by simpa [mul_div_cancel_right₀ w hτ0] using hge)
    filter_upwards [hpre, isOpen_ne.mem_nhds (ğ hw hτ0)] with z hz hz0
    have hf1 := hf.2.2 (z / τ) (Ġ hz0 hτ0); rw [mul_div_cancel₀ z hτ0] at hf1
    rw [hf1, hz, show z / τ - w = (z - w * τ) / τ by field_simp [hτ0], div_pow, zpow_neg τ, Ė τ]; field_simp [hτ0]
  have sn : ∀ {w}, w ≠ 0 → (∃ g, Ă ℂ g w ∧ ∀ᶠ z in 𝓝 w, f z = (z - w) ^ e * g z) →
      ∃ g, Ă ℂ g (w * τ⁻¹) ∧ ∀ᶠ z in 𝓝 (w * τ⁻¹), f z = (z - w * τ⁻¹) ^ e * g z := λ {w} hw ⟨g, hg, hge⟩ ↦ by
    by_cases hγ0 : γ = 0
    · refine ⟨0, Ø 0, Eventually.of_forall λ z ↦ ?_⟩
      by_cases hz : z = 0
      · simp [hz, hf.1]
      · have := hf.2.2 (z / τ) (Ġ hz hτ0); rw [mul_div_cancel₀ z hτ0, hγ0] at this; simp [this]
    · have hm : τ * (w * τ⁻¹) = w := by field_simp [hτ0]
      have hgd : Ă ℂ (λ z ↦ g (τ * z)) (w * τ⁻¹) :=
        DifferentiableAt.fun_comp' (g := g) (f := λ z ↦ τ * z) (w * τ⁻¹) (by rw [hm]; exact hg) ((Ø τ).mul differentiableAt_fun_id)
      have hzd : Ă ℂ (λ z : ℂ ↦ z ^ n) (w * τ⁻¹) :=
        differentiableAt_fun_id.zpow (Or.inl (ğ hw (inv_ne_zero hτ0)))
      refine ⟨λ z ↦ γ⁻¹ * z ^ n * τ ^ e * g (τ * z),
        (((Ø γ⁻¹).mul hzd).mul (Ø (τ ^ e))).mul hgd, ?_⟩
      have hpre : ∀ᶠ z in 𝓝 (w * τ⁻¹), f (τ * z) = (τ * z - w) ^ e * g (τ * z) :=
        (((continuous_const (y := τ)).mul continuous_id).continuousAt (x := w * τ⁻¹)).tendsto.eventually (by simpa [hm] using hge)
      filter_upwards [hpre, isOpen_ne.mem_nhds (ğ hw (inv_ne_zero hτ0))] with z hz hz0
      have hf1 := hf.2.2 z hz0
      have hfeq : f z = γ⁻¹ * z ^ n * f (τ * z) := by
        rw [hf1, zpow_neg]; field_simp [hγ0, Ę _ hz0]
      rw [hfeq, hz, show τ * z - w = τ * (z - w * τ⁻¹) by field_simp [hτ0], ł]; ring
  induction k using Int.induction_on with
  | zero => simpa using h0
  | succ k ih => simpa [zpow_add₀ hτ0, ı] using sp (ğ hz₀ (Ę _ hτ0)) ih
  | pred k ih => simpa [sub_eq_add_neg, zpow_add₀ hτ0, zpow_neg, zpow_one, ı] using sn (ğ hz₀ (Ę _ hτ0)) ih

lemma ἱ {ι σ : Type*} {τ L : ℂ}
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (hL : L ≠ 0)
    (a : Fin 9 → ℂ) (ha : ∀ i, a i ≠ 0)
    (hdisjoint : Pairwise (λ i j ↦ ∀ k : ℤ, a i ≠ a j * τ ^ k))
    (d m : ℕ) (X : σ → Į τ 3 L)
    (F : Polynomial (MvPolynomial σ ℂ))
    (hhom : ∀ j, (F.coeff j).IsHomogeneous (d - 3 * j))
    (hbound : ∀ j, d / 3 < j → F.coeff j = 0)
    (hneF : İ (λ i ↦ (X i).1) F ≠ 0)
    (hfixed : ∀ i : Fin 9, HAOAL (Ĳ (λ i ↦ (X i).1) F) (a i, 0) m)
    (p : ι → ℂ × ℂ) (hp0 : ∀ i, (p i).1 ≠ 0)
    (hpP : ∀ i, (Ħ hτ hτ0 a ha).1 (p i).1 ≠ 0)
    (hmoving : ∀ i, HAOAL (Ĳ (λ i ↦ (X i).1) F) ((p i).1, (Ħ hτ hτ0 a ha).1 (p i).1 * (p i).2) m) :
    ∃ G : ᾁ τ L (∏ i, -a i) (d : ℤ) (m : ℤ) (Ħ hτ hτ0 a ha).1,
      G ≠ 0 ∧ ∀ i, HAOAL (λ y : ℂ × ℂ ↦ Ő G.1 y.1 y.2) (p i) m := by
  let R := İ (λ i ↦ (X i).1) F; let P := (Ħ hτ hτ0 a ha).1
  have hPm : P ∈ Į τ 9 (∏ i, -a i) := (Ħ hτ hτ0 a ha).2
  have hPe : ∀ z ≠ 0, P z = ý τ a z := λ z hz ↦ by change ą (ý τ a) z = _; simp [ą, hz]
  have hPiso : ∀ z ≠ 0, ∀ᶠ w in 𝓝[≠] z, P w ≠ 0 := λ z hz ↦ by
    by_cases hPz : P z = 0
    · have hm0 : ý τ a z = 0 := by rwa [← hPe z hz]
      have hdOn : DifferentiableOn ℂ (ý τ a) {w : ℂ | w ≠ 0} := λ w hw ↦ (ŧ hτ ha hw).differentiableWithinAt
      have hc := (((Complex.differentiableOn_dslope (isOpen_ne.mem_nhds hz)).2 hdOn).differentiableAt (isOpen_ne.mem_nhds hz)).continuousAt
      filter_upwards [nhdsWithin_le_nhds (hc.eventually_ne (by rw [dslope_same]; exact χ hτ hτ0 ha hdisjoint hz hm0)),
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz), self_mem_nhdsWithin] with w hdw hw0 hwz
      rw [hPe w hw0, Ą hm0 w]; exact mul_ne_zero (sub_ne_zero.2 hwz) hdw
    · exact nhdsWithin_le_nhds ((hPm.2.1 z hz).continuousAt.eventually_ne hPz)
  have hRss := Ἔ hτ0 X F d hhom hbound
  have hRb : ∀ j, d / 3 < j → R.coeff j = 0 := λ j hj ↦ by change ϰ _ (F.coeff j) = 0; rw [hbound j hj]; funext z; simp [ϰ, ą]
  have hRv : ∀ (i : Fin 9) (j : ℕ), j < m → ∃ g, DifferentiableAt ℂ g (a i) ∧ ∀ᶠ z in 𝓝 (a i), R.coeff j z = (z - a i) ^ (m - j) * g z :=
    λ i j hj ↦ ᾗ R (λ k ↦ Θ ⟨R.coeff k, hRss k⟩ (ha i)) ((Ρ _ F (a i, 0) (ha i) m).2 (hfixed i)) m le_rfl j hj
  have hquot : ∀ j ≤ m, ∃ q : ℂ → ℂ,
      q ∈ Į τ (3 * ((d : ℤ) - 3 * (m : ℤ))) (L ^ ((d : ℤ) - 3 * (m : ℤ)) * ŭ L (∏ i, -a i) ^ ((m : ℤ) - (j : ℤ))) ∧
      ∀ z ≠ 0, P z ≠ 0 → q z = R.coeff j z / P z ^ (m - j) := λ j hj ↦ by
    let e := m - j
    have hloc : ∀ z ≠ 0, ∃ c, DifferentiableAt ℂ (Function.update (λ w ↦ R.coeff j w / P w ^ e) z c) z := λ z hz ↦ by
      by_cases hPz : P z ≠ 0
      · exact ⟨R.coeff j z / P z ^ e, by rw [Function.update_eq_self]; exact ((hRss j).2.1 z hz).div ((hPm.2.1 z hz).pow e) (pow_ne_zero e hPz)⟩
      · push Not at hPz; have hm0 : ý τ a z = 0 := by rwa [← hPe z hz]
        obtain ⟨i, k, hzk⟩ := (Ŧ hτ hτ0 ha hz).1 hm0
        have hvan : ∃ g, DifferentiableAt ℂ g z ∧ ∀ᶠ w in 𝓝 z, R.coeff j w = (w - z) ^ e * g w := by
          by_cases hjm : j < m
          · rw [hzk]; exact ώ hτ0 (hRss j) (ha i) (hRv i j hjm) k
          · exact ⟨R.coeff j, (hRss j).2.1 z hz, Eventually.of_forall λ w ↦ by simp [show e = 0 by omega]⟩
        obtain ⟨g, hgd, hge⟩ := hvan
        have hdOn : DifferentiableOn ℂ (ý τ a) {w : ℂ | w ≠ 0} := λ w hw ↦ (ŧ hτ ha hw).differentiableWithinAt
        have hhd := ((Complex.differentiableOn_dslope (isOpen_ne.mem_nhds hz)).2 hdOn).differentiableAt (isOpen_ne.mem_nhds hz)
        refine ⟨g z / dslope (ý τ a) z z ^ e, (hgd.div (hhd.pow e) (pow_ne_zero e (by rw [dslope_same]; exact χ hτ hτ0 ha hdisjoint hz hm0))).congr_of_eventuallyEq (by
          filter_upwards [hge, isOpen_ne.mem_nhds hz] with w hgw hw0
          by_cases hwz : w = z
          · subst hwz; simp
          · rw [Function.update_of_ne hwz]; change R.coeff j w / P w ^ e = g w / dslope (ý τ a) z w ^ e
            rw [hgw, hPe w hw0, Ą hm0 w, mul_pow, mul_div_mul_left _ _ (pow_ne_zero e (sub_ne_zero.2 hwz))])⟩
    let q0 : ℂ → ℂ := λ z ↦ if hz : z = 0 then 0 else if P z = 0 then Classical.choose (hloc z hz) else R.coeff j z / P z ^ e
    have hqD : ∀ z ≠ 0, DifferentiableAt ℂ q0 z := λ z hz ↦ by
      by_cases hPz : P z = 0
      · refine (Classical.choose_spec (hloc z hz)).congr_of_eventuallyEq (by
          filter_upwards [eventually_nhdsWithin_iff.1 (hPiso z hz), isOpen_ne.mem_nhds hz] with w hw hw0
          by_cases hwz : w = z
          · subst hwz; simp [q0, hz, hPz]
          · simp [q0, hw0, hw hwz, hwz])
      · refine (((hRss j).2.1 z hz).div ((hPm.2.1 z hz).pow e) (pow_ne_zero e hPz)).congr_of_eventuallyEq (by
          filter_upwards [isOpen_ne.mem_nhds hz, (hPm.2.1 z hz).continuousAt.eventually_ne hPz] with w hw0 hwP; simp [q0, hw0, hwP]; rfl)
    have hqE : ∀ z ≠ 0, P z ≠ 0 → q0 z = R.coeff j z / P z ^ e := λ z hz hPz ↦ by simp [q0, hz, hPz]
    let γq := L ^ ((d : ℤ) - 3 * (m : ℤ)) * ŭ L (∏ i, -a i) ^ ((m : ℤ) - (j : ℤ))
    let nq : ℤ := 3 * ((d : ℤ) - 3 * (m : ℤ))
    have hqP : ∀ z ≠ 0, q0 (τ * z) = γq * z ^ (-nq) * q0 z := λ z hz ↦ by
      have hPne : (∏ i : Fin 9, -a i) ≠ 0 := Finset.prod_ne_zero_iff.2 λ i _ ↦ neg_ne_zero.2 (ha i)
      have hne : ∀ᶠ w in 𝓝[≠] z, q0 (τ * w) = γq * w ^ (-nq) * q0 w := by
        filter_upwards [hPiso z hz, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz)] with w hPw hw0
        have hPτw : P (τ * w) ≠ 0 := by rw [hPm.2.2 w hw0]; exact mul_ne_zero (mul_ne_zero hPne (zpow_ne_zero _ hw0)) hPw
        rw [hqE _ (mul_ne_zero hτ0 hw0) hPτw, hqE w hw0 hPw, (hRss j).2.2 w hw0, hPm.2.2 w hw0, mul_pow, mul_pow]
        have h1 : L ^ ((d : ℤ) - 3 * (j : ℤ)) / (∏ i : Fin 9, -a i) ^ e = γq := by
          dsimp only [γq, ŭ, e]
          rw [show ((m : ℤ) - (j : ℤ)) = ((m - j : ℕ) : ℤ) by omega, zpow_natCast, div_pow, ← pow_mul, ← zpow_natCast L, ← mul_div_assoc, ← zpow_add₀ hL]
          rw [show ((d : ℤ) - 3 * (m : ℤ) + ((3 * (m - j) : ℕ) : ℤ)) = (d : ℤ) - 3 * (j : ℤ) by rw [Nat.cast_mul, Nat.cast_sub hj]; push_cast; ring]
        have h2 : w ^ (-(3 * ((d : ℤ) - 3 * (j : ℤ)))) / (w ^ (-(9 : ℤ))) ^ e = w ^ (-nq) := by
          dsimp only [nq, e]; rw [← zpow_natCast (w ^ (-9 : ℤ)), ← zpow_mul, ← zpow_sub₀ hw0]; congr 1; rw [Nat.cast_sub hj]; ring
        rw [← h1, ← h2]; field_simp [pow_ne_zero e hPne, zpow_ne_zero _ hw0, pow_ne_zero e hPw]; ring
      have hc1 : ContinuousAt (λ w ↦ q0 (τ * w)) z :=
        (hqD (τ * z) (mul_ne_zero hτ0 hz)).continuousAt.comp_of_eq (continuous_const.mul continuous_id).continuousAt rfl
      have hc2 : ContinuousAt (λ w ↦ γq * w ^ (-nq) * q0 w) z :=
        (continuousAt_const.mul (continuousAt_id.zpow₀ (-nq) (Or.inl hz))).mul (hqD z hz).continuousAt
      exact tendsto_nhds_unique (hc1.tendsto.mono_left nhdsWithin_le_nhds) ((hc2.tendsto.mono_left nhdsWithin_le_nhds).congr' (hne.mono λ _ h ↦ h.symm))
    exact ⟨q0, ⟨by simp [q0], hqD, hqP⟩, hqE⟩
  let Gf : ℕ → ℂ → ℂ := λ j ↦ if hj : j ≤ d / 3 then if hjm : j ≤ m then Classical.choose (hquot j hjm) else ᾌ P (j - m) (R.coeff j) else 0
  let Gp : Polynomial (ℂ → ℂ) := ∑ j ∈ Finset.range (d / 3 + 1), Polynomial.monomial j (Gf j)
  have hGc : ∀ j, Gp.coeff j = Gf j := λ j ↦ by
    simp only [Gp, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j ≤ d / 3
    · rw [Finset.sum_eq_single j (λ k _ hkj ↦ by simp [hkj]) (λ hn ↦ (hn (Finset.mem_range.2 (by omega))).elim)]; simp
    · rw [Finset.sum_eq_zero (λ k hk ↦ by simp [show k ≠ j by simp [Finset.mem_range] at hk; omega])]; simp [Gf, hj]
  have hGm : Gp ∈ ᾁ τ L (∏ i, -a i) (d : ℤ) (m : ℤ) P := ⟨λ j hj ↦ by rw [hGc]; simp [Gf, show ¬(j ≤ d / 3) by omega], λ j ↦ by
    rw [hGc]; dsimp only [Gf, ᾄ]; by_cases hj : j ≤ d / 3
    · rw [dif_pos hj]; by_cases hjm : j ≤ m
      · rw [dif_pos hjm, if_pos (by exact_mod_cast hjm)]; exact (Classical.choose_spec (hquot j hjm)).1
      · rw [dif_neg hjm, if_neg (by omega), show ((j : ℤ) - (m : ℤ)).toNat = j - m by omega]; exact ⟨R.coeff j, hRss j, rfl⟩
    · rw [dif_neg hj]; exact Submodule.zero_mem _⟩
  refine ⟨⟨Gp, hGm⟩, λ hG0 ↦ hneF (Polynomial.ext λ j ↦ ?_), λ i ↦ ?_⟩
  · have hGj : Gp.coeff j = 0 := by simpa using congrArg (λ x : ᾁ τ L (∏ i, -a i) (d : ℤ) (m : ℤ) P ↦ x.1.coeff j) hG0
    by_cases hj : j ≤ d / 3
    · funext z; by_cases hz : z = 0
      · rw [hz, (hRss j).1]; rfl
      · have hne : ∀ᶠ w in 𝓝[≠] z, R.coeff j w = 0 := by
          filter_upwards [hPiso z hz, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz)] with w hPw hw0
          have hGjw : Gf j w = 0 := by rw [← hGc j, hGj]; rfl
          dsimp only [Gf] at hGjw; rw [dif_pos hj] at hGjw; by_cases hjm : j ≤ m
          · rw [dif_pos hjm, (Classical.choose_spec (hquot j hjm)).2 w hw0 hPw] at hGjw; exact (div_eq_zero_iff.1 hGjw).resolve_right (pow_ne_zero _ hPw)
          · rw [dif_neg hjm] at hGjw; exact (mul_eq_zero.1 hGjw).resolve_left (pow_ne_zero _ hPw)
        exact tendsto_nhds_unique (((hRss j).2.1 z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (tendsto_const_nhds.congr' (hne.mono λ _ h ↦ h.symm))
    · exact hRb j (by omega)
  · have hPa : AnalyticAt ℂ P (p i).1 := Θ ⟨P, hPm⟩ (hp0 i)
    have hmap : AnalyticAt ℂ (λ y : ℂ × ℂ ↦ (y.1, P y.1 * y.2)) (p i) :=
      (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (p i) |>.prod
        ((hPa.comp ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (p i))).mul ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (p i)))
    have hcomp : HAOAL (λ y : ℂ × ℂ ↦ Ő R y.1 (P y.1 * y.2)) (p i) m :=
      HAOAL.comp (g := λ y : ℂ × ℂ ↦ Ő R y.1 y.2) (f := λ y : ℂ × ℂ ↦ (y.1, P y.1 * y.2))
        ((Ρ _ F ((p i).1, P (p i).1 * (p i).2) (hp0 i) m).2 (hmoving i)) hmap
    have hinv : AnalyticAt ℂ (λ y : ℂ × ℂ ↦ (P y.1 ^ m)⁻¹) (p i) :=
      ((hPa.comp ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (p i))).pow m).inv (pow_ne_zero m (hpP i))
    refine (ϯ hinv hcomp).congr (by
      filter_upwards [continuousAt_fst.eventually_ne (hp0 i), (hPa.continuousAt.comp continuousAt_fst).eventually_ne (hpP i)] with y hy0 hyP
      have hsr : R.support ⊆ Finset.range (d / 3 + 1) := λ j hj ↦
        Finset.mem_range.2 (by by_contra h; exact (Polynomial.mem_support_iff.1 hj) (hRb j (by omega)))
      have hsg : Gp.support ⊆ Finset.range (d / 3 + 1) := λ j hj ↦
        Finset.mem_range.2 (by by_contra h; exact (Polynomial.mem_support_iff.1 hj) (by rw [hGc]; simp [Gf, show ¬(j ≤ d / 3) by omega]))
      rw [Ő, Ő, Polynomial.sum_def, Polynomial.sum_def,
        Finset.sum_subset hsr (λ j _ hj ↦ by simp [Polynomial.notMem_support_iff.1 hj]),
        Finset.sum_subset hsg (λ j _ hj ↦ by simp [Polynomial.notMem_support_iff.1 hj]), Finset.mul_sum]
      refine Finset.sum_congr rfl λ j hj ↦ ?_
      have hjle : j ≤ d / 3 := by simp [Finset.mem_range] at hj; omega
      rw [hGc]; dsimp only [Gf]; rw [dif_pos hjle]; by_cases hjm : j ≤ m
      · rw [dif_pos hjm, (Classical.choose_spec (hquot j hjm)).2 y.1 hy0 hyP, mul_pow,
          show P y.1 ^ m = P y.1 ^ (m - j) * P y.1 ^ j by rw [← pow_add, Nat.sub_add_cancel hjm]]
        have h1 : P y.1 ^ (m - j) ≠ 0 := pow_ne_zero _ hyP
        have h2 : P y.1 ^ j ≠ 0 := pow_ne_zero _ hyP
        field_simp [h1, h2]
      · rw [dif_neg hjm, mul_pow]
        change (P y.1 ^ m)⁻¹ * (R.coeff j y.1 * (P y.1 ^ j * y.2 ^ j)) = P y.1 ^ (j - m) * R.coeff j y.1 * y.2 ^ j
        rw [show P y.1 ^ j = P y.1 ^ m * P y.1 ^ (j - m) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
        have h1 : P y.1 ^ m ≠ 0 := pow_ne_zero _ hyP
        field_simp [h1])

def õ {q : ℕ} (a : Fin 9 → ℂ) (p : Fin q → ℂ × ℂ) : Fin (9 + q) → ℂ :=
  Fin.addCases a (λ i ↦ (p i).1)
def ϸ {q : ℕ} (P : ℂ → ℂ) (p : Fin q → ℂ × ℂ) : Fin (9 + q) → ℂ :=
  Fin.addCases (λ _ ↦ 0) (λ i ↦ P (p i).1 * (p i).2)
lemma ἄ
    {r d : ℕ} {m : Fin r → ℕ} {τ L : ℂ}
    (u : Ě r d m)
    (G : Ò) (v : G.IsHomogeneous 3)
    (X : Fin 3 → Į τ 3 L)
    (c : Œ (λ a ↦ (X a).1) =
      Ī ({G} : Set _))
    (e : Fin r → Fin 3) (z w : Fin r → ℂ)
    (o : ∀ b, z b ≠ 0) (t : ∀ b, (X (e b)).1 (z b) ≠ 0)
    (h : ð (λ b ↦ ő (e b)
      (ū (Õ (λ a ↦ (X a).1) (e b) (z b)))))
    (f : ∀ b, ó (Í (e b) G)
      (Õ (λ a ↦ (X a).1) (e b) (z b)) ≠ 0) :
    ∃ F : À,
      (∀ n, (F.coeff n).IsHomogeneous (d-3*n)) ∧
      (∀ n, d/3 < n → F.coeff n = 0) ∧
      İ (λ a ↦ (X a).1) F ≠ 0 ∧
      ∀ b, HAOAL
        (Ĳ (λ a ↦ (X a).1) F)
        (z b,w b) (m b) := by
  have k : G ∈ Œ (λ a ↦ (X a).1) := by aesop
  have s := (Ů _ G).1 k
  obtain ⟨F,l,i,q,g⟩ :=
    ἃ u G 3 v (by decide)
      (λ a ↦ (X a).1) e z w o t
      (λ b a ↦ Θ (X a) (o b)) s h f
  refine ⟨F,l,?_,(λ X G c F x ↦ by
      intro o
      apply x
      ext j
      rw [Polynomial.coeff_map, Û]
      apply Ideal.Quotient.eq_zero_iff_mem.2
      rw [← c, Ů]
      intro z p
      have t := congrArg (λ P : ï ↦ P.coeff j z) o
      simpa only [Ϟ, ϰ,
        ť _ p, Û, Pi.zero_apply] using t)
    (λ a ↦ (X a).1) G c F q,g⟩
  grind
lemma ἆ {q d m : ℕ} {τ L : ℂ}
    (x : Ě (9 + q) d (λ _ ↦ m))
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (z : L ≠ 0)
    (a : Fin 9 → ℂ) (s : ∀ i, a i ≠ 0)
    (h : Pairwise (λ i j ↦ ∀ k : ℤ, a i ≠ a j * τ ^ k))
    (p : Fin q → ō) (o : ∀ i, (p i).1 ≠ 0)
    (t : ∀ i, (Ħ hτ hτ0 a s).1 (p i).1 ≠ 0)
    (C : Ò) (A : C.IsHomogeneous 3)
    (X : Fin 3 → Į τ 3 L)
    (f : Œ (λ i ↦ (X i).1) =
      Ī ({C} : Set _))
    (c : Fin (9 + q) → Fin 3)
    (w : ∀ b, (X (c b)).1 (õ a p b) ≠ 0)
    (n : ð (λ b ↦ ő (c b)
      (ū (Õ (λ i ↦ (X i).1) (c b)
        (õ a p b)))))
    (e : ∀ b, ó (Í (c b) C)
      (Õ (λ i ↦ (X i).1) (c b) (õ a p b)) ≠ 0) :
    ∃ G : ᾁ τ L (∏ i, -a i) (d : ℤ) (m : ℤ)
        (Ħ hτ hτ0 a s).1,
      G ≠ 0 ∧ ∀ i, HAOAL
        (λ y : ō ↦ Ő G.1 y.1 y.2) (p i) m := by
  have v : ∀ b, õ a p b ≠ 0 := by
    intro b
    refine Fin.addCases ?_ ?_ b
    · intro i
      simpa only [õ, Fin.addCases_left] using s i
    · intro i
      simpa only [õ, Fin.addCases_right] using o i
  obtain ⟨F,r,l,u,g⟩ := ἄ
    x C A X f c (õ a p)
    (ϸ (Ħ hτ hτ0 a s).1 p) v w n e
  refine ἱ hτ hτ0 z a s h d m X F
    r l u ?_ p o t ?_
  · intro i
    simpa only [õ, ϸ, Fin.addCases_left] using
      g (Fin.castAdd q i)
  · intro i
    simpa only [õ, ϸ, Fin.addCases_right] using
      g (Fin.natAdd 9 i)
lemma Ϙ {q d m : ℕ} {τ L : ℂ}
    (r : Ě (9 + q) d (λ _ ↦ m))
    (hτ : ‖τ‖ < 1) (hτ0 : τ ≠ 0) (s : L ≠ 0)
    (a : Fin 9 → ℂ) (o : ∀ i, a i ≠ 0)
    (g : Pairwise (λ i j ↦ ∀ k : ℤ, a i ≠ a j * τ ^ k))
    (z₀ : ℂ) (hz₀ : z₀ ≠ 0) (ξ : Fin q → ℂ)
    (n : ∀ i, (Ħ hτ hτ0 a o).1 ((Ś z₀ ξ) i).1 ≠ 0)
    (C : Ò) (u : C.IsHomogeneous 3)
    (X : Fin 3 → Į τ 3 L)
    (f : Œ (λ i ↦ (X i).1) =
      Ī ({C} : Set _))
    (c : Fin (9 + q) → Fin 3)
    (p : ∀ b, (X (c b)).1 (õ a (Ś z₀ ξ) b) ≠ 0)
    (l : ð (λ b ↦ ő (c b)
      (ū (Õ (λ i ↦ (X i).1) (c b)
        (õ a (Ś z₀ ξ) b)))))
    (e : ∀ b, ó (Í (c b) C)
      (Õ (λ i ↦ (X i).1) (c b) (õ a (Ś z₀ ξ) b)) ≠ 0) :
    ∃ G : ᾁ τ L (∏ i, -a i) (d : ℤ) (m : ℤ)
        (Ħ hτ hτ0 a o).1,
      G ≠ 0 ∧ ∀ i, HAOAL
        (λ y : ō ↦ Ų G z₀ y.1 y.2) (ξ i, 0) m := by
  obtain ⟨G,t,h⟩ := ἆ r hτ hτ0 s a o g
    (Ś z₀ ξ) (λ i ↦ ğ hz₀ (ã (ξ i)))
    n C u X f c p l e
  refine ⟨G,t,λ i ↦ ?_⟩
  exact Ἷ G z₀ (ξ i) (h i)
lemma ἕ {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (a : Fin 9 → ℝ) (b : ℝ) (x : ℂ) :
    (ű hτ hτone a).1
      (è τ b * Complex.exp x) =
    Ź τ a
      (ģ τ b x : ℂ) := by
  have c := ğ (Ž hτ b) (ã x)
  unfold ű
  rw [Ϣ _ _ _ _ c]
  unfold Ź
  simp [ώ hτ,
    Ō hτ, è]
lemma ᾡ {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (a : Fin 9 → ℝ) (b : ð a)
    (c : ∀ i, 0 < a i ∧ a i < 1 / 2) :
    Pairwise (λ i j ↦ ∀ k : ℤ,
      ((τ ^ a i : ℝ) : ℂ) ≠ ((τ ^ a j : ℝ) : ℂ) * (τ : ℂ) ^ k) := by
  intro i j d k h
  apply d
  apply b
  have e : Ď (Ĥ τ hτ)
      (Ĵ τ (a j)) =
      Ď (Ĥ τ hτ)
        (Ĵ τ (a i)) := by
    apply Quotient.sound
    apply (ĳ _ _ _).2
    refine ⟨k, ?_⟩
    simpa only [Ō hτ,
      Ĥ, đ, mul_comm] using h
  have f : a j ∈ Set.Ioo (0 : ℝ) 1 := ⟨(c j).1, by linarith [(c j).2]⟩
  have g : a i ∈ Set.Ioo (0 : ℝ) 1 := ⟨(c i).1, by linarith [(c i).2]⟩
  exact (Ο
    hτ hτone f g e).symm
section
open MvPolynomial
lemma Ũ {τ : ℝ} (hτ : 0 < τ)
    (marks : Fin 9 → ℝ) (x0 : ℝ) {q : ℕ} (ξ : Fin q → ℂ) (b : Fin (9 + q)) :
    õ (λ i ↦ ((τ ^ marks i : ℝ) : ℂ))
      (Ś (è τ x0) ξ) b = (ϲ τ x0 marks ξ b : ℂ) := by
  refine Fin.addCases ?_ ?_ b
  · intro i
    have he := ᾕ τ x0 marks ξ i
    rw [finSumFinEquiv_apply_left] at he
    rw [he]
    simp [õ, Fin.addCases_left, Ō hτ]
  · intro j
    have he := ᾔ τ x0 marks ξ j
    rw [finSumFinEquiv_apply_right] at he
    rw [he]
    simp [õ, Fin.addCases_right, Ś,
      ώ hτ, è]


lemma ď {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) : Differentiable ℂ (dslope f a) := by
  rw [← differentiableOn_univ, Â univ_mem, differentiableOn_univ]; exact hf

def Ô {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) : PeriodPair where
  ω₁ := (2 * Real.pi : ℂ) * Complex.I
  ω₂ := (Real.log τ : ℂ)
  indep := by
    rw [LinearIndependent.pair_iff]; intro a b h
    have hi := congrArg Complex.im h; have hr := congrArg Complex.re h
    simp [Complex.real_smul] at hi hr
    exact ⟨hi, hr.resolve_right (by rintro (rfl | rfl | rfl) <;> linarith)⟩

lemma Ϧ {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (u : ℂ) :
    (∃ k : ℤ, Complex.exp u = (τ : ℂ) ^ k) ↔ u ∈ (Ô hτ hτ1).lattice := by
  have hl : Complex.exp (Ĺ τ : ℂ) = (τ : ℂ) := by rw [← Complex.ofReal_exp, Real.exp_log hτ]
  rw [PeriodPair.mem_lattice]; constructor
  · rintro ⟨k, hk⟩
    have h1 : Complex.exp u = Complex.exp ((k : ℂ) * (Ĺ τ : ℂ)) := by rw [Complex.exp_int_mul, hl, hk]
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    exact ⟨m, k, by simp only [Ô]; linear_combination -hm⟩
  · rintro ⟨m, k, rfl⟩
    exact ⟨k, by simp [Ô, Ĉ, Complex.exp_int_mul, hl, Complex.exp_two_pi_mul_I]⟩

lemma Α (f : ℂ → ℂ) (p : ℂ) (hp : ∀ x, f (x + p) = f x) (n : ℤ) (x : ℂ) : f (x + n * p) = f x := by
  have hb : ∀ y, f (y - p) = f y := λ y ↦ by have := hp (y - p); rwa [sub_add_cancel] at this |> Eq.symm
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih => rw [show x + (((k : ℤ) + 1 : ℤ) : ℂ) * p = (x + ((k : ℤ) : ℂ) * p) + p by push_cast; ring, hp, ih]
  | pred k ih => rw [show x + ((-(k : ℤ) - 1 : ℤ) : ℂ) * p = (x + ((-(k : ℤ) : ℤ) : ℂ) * p) - p by push_cast; ring, hb, ih]

lemma 𝒵 (L : PeriodPair) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (h1 : ∀ z, f (z + L.ω₁) = f z) (h2 : ∀ z, f (z + L.ω₂) = f z) (z : ℂ) : f z = f 0 :=
  hf.apply_eq_apply_of_bounded (IsZLattice.isCompact_range_of_periodic L.lattice f hf.continuous λ x w hw ↦ by
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hw
    rw [show x + (m * L.ω₁ + n * L.ω₂) = (x + m * L.ω₁) + n * L.ω₂ by ring, Α f L.ω₂ h2, Α f L.ω₁ h1]).isBounded z 0

def Ŗ (f : ℂ → ℂ) (w : ℂ) : ℂ := f (Complex.log w)

lemma Ŏ {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (f : ℂ → ℂ)
    (hp : ∀ u, f (u + (Ô hτ hτ1).ω₁) = f u) (u : ℂ) : Ŗ f (Complex.exp u) = f u := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (Complex.exp_log (ã u))
  change f (Complex.log (Complex.exp u)) = f u; rw [hm]
  simpa [Ô, ı] using Α f (Ô hτ hτ1).ω₁ hp m u

lemma Ὠ {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (f : ℂ → ℂ)
    (hp : ∀ u, f (u + (Ô hτ hτ1).ω₁) = f u) (hf : Differentiable ℂ f) {w : ℂ} (hw : w ≠ 0) :
    Ă ℂ (Ŗ f) w := by
  have h1 : w / w ∈ Complex.slitPlane := by rw [div_self hw]; exact Or.inl zero_lt_one
  have hg : Ă ℂ (λ z ↦ f (Complex.log w + Complex.log (z / w))) w :=
    (hf _).comp w ((Ø _).add
      (DifferentiableAt.fun_comp' (g := Complex.log) (f := λ z ↦ z / w) w
        (Complex.differentiableAt_log h1) (differentiableAt_fun_id.div_const w)))
  refine hg.congr_of_eventuallyEq (by
    filter_upwards [isOpen_ne.mem_nhds hw] with z hz
    have he : Complex.exp (Complex.log w + Complex.log (z / w)) = z := by
      rw [Ĉ, Complex.exp_log hw, Complex.exp_log (Ġ hz hw), mul_div_cancel₀ _ hw]
    conv_lhs => rw [← he]; exact Ŏ hτ hτ1 f hp _)

def ß (τ : ℝ) (u : ℂ) : ℂ := Ā (τ : ℂ) (Complex.exp u)

lemma ś {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) : Differentiable ℂ (ß τ) := λ u ↦
  (Ň (by simpa [é hτ.le] using hτ1) (ã u)).comp u Complex.differentiableAt_exp

lemma Ĭ {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (u : ℂ) : ß τ u = 0 ↔ u ∈ (Ô hτ hτ1).lattice := by
  rw [ß, ŋ (by simpa [é hτ.le] using hτ1) (by exact_mod_cast hτ.ne') (ã u), Ϧ]

lemma ŝ {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (u : ℂ) : ß τ (u + (Ô hτ hτ1).ω₁) = ß τ u := by
  simp [ß, Ô, Ĉ, Complex.exp_two_pi_mul_I]

lemma Ŝ {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (u : ℂ) : ß τ (u + (Ô hτ hτ1).ω₂) = -Complex.exp (-u) * ß τ u := by
  have hl : Complex.exp (Ĺ τ : ℂ) = (τ : ℂ) := by rw [← Complex.ofReal_exp, Real.exp_log hτ]
  simp only [ß, Ô, Ĉ, hl, mul_comm _ (τ : ℂ)]
  rw [ϵ (by simpa [é hτ.le] using hτ1) (by exact_mod_cast hτ.ne') (ã u), Complex.exp_neg]

lemma ϔ {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) {u : ℂ} (hu : u ∈ (Ô hτ hτ1).lattice) : deriv (ß τ) u ≠ 0 := by
  have hn : ‖(τ : ℂ)‖ < 1 := by simpa [é hτ.le] using hτ1
  have hd : ĭ (ß τ) (deriv (Ā (τ : ℂ)) (Complex.exp u) * Complex.exp u) u :=
    (Ň hn (ã u)).hasDerivAt.comp u (Complex.hasDerivAt_exp u)
  rw [hd.deriv]
  exact ğ (Ι hn (by exact_mod_cast hτ.ne') (ã u) ((Ĭ hτ hτ1 u).2 hu)) (ã u)

lemma Ϫ {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (u : ℂ) : deriv (ß τ) (u + (Ô hτ hτ1).ω₁) = deriv (ß τ) u := by
  have hd : ĭ (λ z ↦ ß τ (z + (Ô hτ hτ1).ω₁)) (deriv (ß τ) (u + (Ô hτ hτ1).ω₁) * 1) u :=
    ((ś hτ hτ1 _).hasDerivAt).comp u ((hasDerivAt_id' u).add_const _)
  rw [show (λ z ↦ ß τ (z + (Ô hτ hτ1).ω₁)) = ß τ from funext (ŝ hτ hτ1), mul_one] at hd; exact hd.deriv.symm

lemma ϩ {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) {u : ℂ} (hu : u ∈ (Ô hτ hτ1).lattice) :
    deriv (ß τ) (u + (Ô hτ hτ1).ω₂) = -Complex.exp (-u) * deriv (ß τ) u := by
  have hdL : ĭ (λ z ↦ ß τ (z + (Ô hτ hτ1).ω₂)) (deriv (ß τ) (u + (Ô hτ hτ1).ω₂) * 1) u :=
    ((ś hτ hτ1 _).hasDerivAt).comp u ((hasDerivAt_id' u).add_const _)
  have hneg : ĭ (λ z ↦ -Complex.exp (-z)) (Complex.exp (-u)) u := by
    simpa using ((Complex.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).fun_neg
  rw [show (λ z ↦ ß τ (z + (Ô hτ hτ1).ω₂)) = λ z ↦ -Complex.exp (-z) * ß τ z from funext (Ŝ hτ hτ1), mul_one] at hdL
  have he := hdL.unique (hneg.mul (ś hτ hτ1 u).hasDerivAt)
  rwa [(Ĭ hτ hτ1 u).2 hu, mul_zero, zero_add] at he

def Ņ {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) : Fin 3 → ℂ → ℂ :=
  ![λ u ↦ ß τ u ^ 3, λ u ↦ ß τ u ^ 3 * (Ô hτ hτ1).weierstrassP u,
    λ u ↦ if u ∈ (Ô hτ hτ1).lattice then -2 * deriv (ß τ) u ^ 3 else ß τ u ^ 3 * (Ô hτ hτ1).derivWeierstrassP u]

lemma 𝒿 {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (i : Fin 3) : Differentiable ℂ (Ņ hτ hτ1 i) := by
  let L := Ô hτ hτ1
  fin_cases i
  · exact (ś hτ hτ1).pow 3
  · intro u
    by_cases hu : u ∈ L.lattice
    · lift u to L.lattice using hu
      have hh := ď (ś hτ hτ1) u.1
      have hpE := (L.differentiableOn_weierstrassPExcept u.1).differentiableAt (L.compl_lattice_sdiff_singleton_mem_nhds u.1)
      have hg : DifferentiableAt ℂ (λ z ↦ (z - u.1) * dslope (ß τ) u.1 z ^ 3 +
          (z - u.1) ^ 3 * dslope (ß τ) u.1 z ^ 3 * (L.weierstrassPExcept u.1 z - 1 / u.1 ^ 2)) u.1 := by fun_prop
      refine hg.congr_of_eventuallyEq (by
        filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds u.1] with z _
        by_cases hzu : z = u.1
        · subst hzu; simp [Ņ, (Ĭ hτ hτ1 u.1).2 u.2]
        · change ß τ z ^ 3 * L.weierstrassP z = _
          rw [← L.weierstrassPExcept_add u z, Ą ((Ĭ hτ hτ1 u.1).2 u.2) z]
          field_simp [sub_ne_zero.2 hzu]; ring)
    · exact ((ś hτ hτ1 u).pow 3).mul (L.differentiableOn_weierstrassP.differentiableAt (L.isClosed_lattice.isOpen_compl.mem_nhds hu))
  · intro u
    by_cases hu : u ∈ L.lattice
    · lift u to L.lattice using hu
      have hh := ď (ś hτ hτ1) u.1
      have hpE := (L.differentiableOn_derivWeierstrassPExcept u.1).differentiableAt (L.compl_lattice_sdiff_singleton_mem_nhds u.1)
      have hg : DifferentiableAt ℂ (λ z ↦ (z - u.1) ^ 3 * dslope (ß τ) u.1 z ^ 3 * L.derivWeierstrassPExcept u.1 z -
          2 * dslope (ß τ) u.1 z ^ 3) u.1 := by fun_prop
      refine hg.congr_of_eventuallyEq (by
        filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds u.1] with z hz
        by_cases hzu : z = u.1
        · subst hzu; change (if u.1 ∈ L.lattice then _ else _) = _; rw [if_pos u.2]; simp [dslope_same]
        · have hzL : z ∉ L.lattice := λ hm ↦ hz ⟨hm, hzu⟩
          change (if z ∈ L.lattice then _ else ß τ z ^ 3 * L.derivWeierstrassP z) = _
          rw [if_neg hzL, ← L.derivWeierstrassPExcept_sub u z, Ą ((Ĭ hτ hτ1 u.1).2 u.2) z]
          field_simp [sub_ne_zero.2 hzu])
    · have hloc : DifferentiableAt ℂ (λ z ↦ ß τ z ^ 3 * L.derivWeierstrassP z) u :=
        ((ś hτ hτ1 u).pow 3).mul (L.differentiableOn_derivWeierstrassP.differentiableAt (L.isClosed_lattice.isOpen_compl.mem_nhds hu))
      refine hloc.congr_of_eventuallyEq (by
        filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hu] with z hz
        have hz' : z ∉ L.lattice := hz; change (if z ∈ L.lattice then _ else _) = _; rw [if_neg hz'])

lemma ż {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (i : Fin 3) (u : ℂ) :
    Ņ hτ hτ1 i (u + (Ô hτ hτ1).ω₁) = Ņ hτ hτ1 i u ∧
    Ņ hτ hτ1 i (u + (Ô hτ hτ1).ω₂) = -Complex.exp (-3 * u) * Ņ hτ hτ1 i u := by
  let L := Ô hτ hτ1
  have he3 : (-Complex.exp (-u)) ^ 3 = -Complex.exp (-3 * u) := by
    calc (-Complex.exp (-u)) ^ 3 = -(Complex.exp (-u) * Complex.exp (-u) * Complex.exp (-u)) := by ring
      _ = -Complex.exp (-u + -u + -u) := by rw [← Ĉ, ← Ĉ]
      _ = -Complex.exp (-3 * u) := by congr 2; ring
  have hi1 : u + L.ω₁ ∈ L.lattice ↔ u ∈ L.lattice := ⟨λ h ↦ by simpa using sub_mem h L.ω₁_mem_lattice, λ h ↦ add_mem h L.ω₁_mem_lattice⟩
  have hi2 : u + L.ω₂ ∈ L.lattice ↔ u ∈ L.lattice := ⟨λ h ↦ by simpa using sub_mem h L.ω₂_mem_lattice, λ h ↦ add_mem h L.ω₂_mem_lattice⟩
  fin_cases i
  · exact ⟨by change ß τ (u + L.ω₁) ^ 3 = ß τ u ^ 3; rw [ŝ hτ hτ1],
      by change ß τ (u + L.ω₂) ^ 3 = -Complex.exp (-3 * u) * ß τ u ^ 3; rw [Ŝ hτ hτ1, ł, he3]⟩
  · exact ⟨by change ß τ (u + L.ω₁) ^ 3 * L.weierstrassP (u + L.ω₁) = ß τ u ^ 3 * L.weierstrassP u; rw [ŝ hτ hτ1, L.weierstrassP_add_coe u ⟨L.ω₁, L.ω₁_mem_lattice⟩],
      by change ß τ (u + L.ω₂) ^ 3 * L.weierstrassP (u + L.ω₂) = -Complex.exp (-3 * u) * (ß τ u ^ 3 * L.weierstrassP u); rw [Ŝ hτ hτ1, ł, he3, L.weierstrassP_add_coe u ⟨L.ω₂, L.ω₂_mem_lattice⟩]; ring⟩
  · constructor
    · change (if u + L.ω₁ ∈ L.lattice then _ else _) = if u ∈ L.lattice then _ else _
      by_cases hu : u ∈ L.lattice
      · rw [if_pos (hi1.2 hu), if_pos hu, Ϫ hτ hτ1]
      · rw [if_neg (hi1.not.2 hu), if_neg hu, ŝ hτ hτ1, L.derivWeierstrassP_add_coe u ⟨L.ω₁, L.ω₁_mem_lattice⟩]
    · change (if u + L.ω₂ ∈ L.lattice then _ else _) = -Complex.exp (-3 * u) * if u ∈ L.lattice then _ else _
      by_cases hu : u ∈ L.lattice
      · rw [if_pos (hi2.2 hu), if_pos hu, ϩ hτ hτ1 hu, ł, he3]; ring
      · rw [if_neg (hi2.not.2 hu), if_neg hu, Ŝ hτ hτ1, ł, he3, L.derivWeierstrassP_add_coe u ⟨L.ω₂, L.ω₂_mem_lattice⟩]; ring

lemma Ŕ {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) {u₀ u : ℂ}
    (hu₀ : u₀ ∉ (Ô hτ hτ1).lattice) (hu : u ∉ (Ô hτ hτ1).lattice) :
    (Ô hτ hτ1).weierstrassP u = (Ô hτ hτ1).weierstrassP u₀ ↔
      u - u₀ ∈ (Ô hτ hτ1).lattice ∨ u + u₀ ∈ (Ô hτ hτ1).lattice := by
  let L := Ô hτ hτ1
  constructor
  · intro heq
    let Φ : ℂ → ℂ := λ z ↦ if z ∈ L.lattice then deriv (ß τ) z ^ 2 else ß τ z ^ 2 * (L.weierstrassP z - L.weierstrassP u₀)
    let f1 : ℂ → ℂ := λ w ↦ ß τ (w - u₀)
    let f2 : ℂ → ℂ := λ w ↦ ß τ (w + u₀)
    let Ψ : ℂ → ℂ := λ z ↦ f1 z * f2 z
    have hf1 : Differentiable ℂ f1 := (ś hτ hτ1).comp (differentiable_id.sub_const u₀)
    have hf2 : Differentiable ℂ f2 := (ś hτ hτ1).comp (differentiable_id.add_const u₀)
    have hΨD : Differentiable ℂ Ψ := hf1.mul hf2
    have hΦD : Differentiable ℂ Φ := λ z ↦ by
      by_cases hz : z ∈ L.lattice
      · lift z to L.lattice using hz
        have hh := ď (ś hτ hτ1) z.1
        have hpE := (L.differentiableOn_weierstrassPExcept z.1).differentiableAt (L.compl_lattice_sdiff_singleton_mem_nhds z.1)
        have hg : DifferentiableAt ℂ (λ w ↦ dslope (ß τ) z.1 w ^ 2 +
            (w - z.1) ^ 2 * dslope (ß τ) z.1 w ^ 2 * (L.weierstrassPExcept z.1 w - 1 / z.1 ^ 2 - L.weierstrassP u₀)) z.1 := by fun_prop
        refine hg.congr_of_eventuallyEq (by
          filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds z.1] with w hw
          by_cases hwz : w = z.1
          · subst hwz; simp [Φ, z.2, dslope_same]
          · have hwL : w ∉ L.lattice := λ hm ↦ hw ⟨hm, hwz⟩
            simp only [Φ, hwL, ↓reduceIte]
            rw [← L.weierstrassPExcept_add z w, Ą ((Ĭ hτ hτ1 z.1).2 z.2) w]
            field_simp [sub_ne_zero.2 hwz]; ring)
      · have hloc : DifferentiableAt ℂ (λ w ↦ ß τ w ^ 2 * (L.weierstrassP w - L.weierstrassP u₀)) z :=
          ((ś hτ hτ1 z).pow 2).mul ((L.differentiableOn_weierstrassP.differentiableAt
            (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).sub (differentiableAt_const _))
        refine hloc.congr_of_eventuallyEq (by
          filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
          have hw' : w ∉ L.lattice := hw; simp only [Φ, hw', ↓reduceIte])
    have hΨZ : ∀ z, Ψ z = 0 ↔ z - u₀ ∈ L.lattice ∨ z + u₀ ∈ L.lattice := λ z ↦ by
      simp only [Ψ, f1, f2, mul_eq_zero, Ĭ hτ hτ1, L]
    have hΨN : ∀ z, ∀ᶠ w in 𝓝 z, w ≠ z → Ψ w ≠ 0 := λ z ↦ by
      filter_upwards [(continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
          (L.compl_lattice_sdiff_singleton_mem_nhds (z - u₀)),
        (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
          (L.compl_lattice_sdiff_singleton_mem_nhds (z + u₀))] with w hA hB hwz
      rw [Ne, hΨZ]; rintro (h1 | h1)
      · exact hA ⟨h1, λ h ↦ hwz (sub_left_inj.1 h)⟩
      · exact hB ⟨h1, λ h ↦ hwz (add_right_cancel h)⟩
    have hQe : ∀ z, ∃ c, DifferentiableAt ℂ (Function.update (λ w ↦ Φ w / Ψ w) z c) z := λ z ↦ by
      by_cases hΨz : Ψ z ≠ 0
      · exact ⟨Φ z / Ψ z, by rw [Function.update_eq_self]; exact (hΦD z).div (hΨD z) hΨz⟩
      · push Not at hΨz
        have hzL : z ∉ L.lattice := by
          rcases (hΨZ z).1 hΨz with h1 | h1
          · exact λ hz ↦ hu₀ (by simpa using sub_mem hz h1)
          · exact λ hz ↦ hu₀ (by simpa using sub_mem h1 hz)
        have hΦz : Φ z = 0 := by
          simp only [Φ, hzL, ↓reduceIte, mul_eq_zero]; right
          rcases (hΨZ z).1 hΨz with h1 | h1
          · rw [show z = u₀ + (z - u₀) by ring, L.weierstrassP_add_coe u₀ ⟨z - u₀, h1⟩, sub_self]
          · rw [show z = -u₀ + (z + u₀) by ring, L.weierstrassP_add_coe (-u₀) ⟨z + u₀, h1⟩, L.weierstrassP_neg, sub_self]
        have hd1 : z - u₀ ∈ L.lattice → deriv f1 z ≠ 0 := λ hx ↦ by
          have hd : HasDerivAt f1 (deriv (ß τ) (z - u₀) * 1) z := ((ś hτ hτ1 _).hasDerivAt).comp z ((hasDerivAt_id' z).sub_const u₀)
          rw [mul_one] at hd; rw [hd.deriv]; exact ϔ hτ hτ1 hx
        have hd2 : z + u₀ ∈ L.lattice → deriv f2 z ≠ 0 := λ hx ↦ by
          have hd : HasDerivAt f2 (deriv (ß τ) (z + u₀) * 1) z := ((ś hτ hτ1 _).hasDerivAt).comp z ((hasDerivAt_id' z).add_const u₀)
          rw [mul_one] at hd; rw [hd.deriv]; exact ϔ hτ hτ1 hx
        by_cases hb : z - u₀ ∈ L.lattice ∧ z + u₀ ∈ L.lattice
        · have h2z : 2 * z ∈ L.lattice := by convert add_mem hb.1 hb.2 using 1; ring
          have hP'z : L.derivWeierstrassP z = 0 := by
            have h1 : L.derivWeierstrassP z = L.derivWeierstrassP (-z + 2 * z) := by ring_nf
            rw [L.derivWeierstrassP_add_coe (-z) ⟨2 * z, h2z⟩, L.derivWeierstrassP_neg] at h1; linear_combination h1 / 2
          have hdΦ : deriv Φ z = 0 := by
            have heq' : Φ =ᶠ[𝓝 z] λ w ↦ ß τ w ^ 2 * (L.weierstrassP w - L.weierstrassP u₀) := by
              filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hzL] with w hw; have hw' : w ∉ L.lattice := hw; simp [Φ, hw']
            rw [heq'.deriv_eq]
            have hdp : deriv L.weierstrassP z = L.derivWeierstrassP z := by
              have h1 := L.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept (L.ω₁ / 2)
              rw [L.weierstrassPExcept_of_notMem _ L.ω₁_div_two_notMem_lattice,
                L.derivWeierstrassPExcept_of_notMem _ L.ω₁_div_two_notMem_lattice] at h1
              exact h1 (λ h ↦ hzL h.1)
            have hPda : HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
              rw [← hdp]; exact (L.differentiableOn_weierstrassP.differentiableAt (L.isClosed_lattice.isOpen_compl.mem_nhds hzL)).hasDerivAt
            rw [(((ś hτ hτ1 z).hasDerivAt.fun_pow 2).fun_mul (hPda.sub_const _)).deriv, hP'z]
            have hPz : L.weierstrassP z = L.weierstrassP u₀ := by
              rw [show z = u₀ + (z - u₀) by ring, L.weierstrassP_add_coe u₀ ⟨z - u₀, hb.1⟩]
            simp only [hPz, sub_self, mul_zero, add_zero]
          refine ⟨dslope (dslope Φ z) z z / (dslope f1 z z * dslope f2 z z), ?_⟩
          refine ((ď (ď hΦD z) z z).div ((ď hf1 z z).mul (ď hf2 z z))
            (by change dslope f1 z z * dslope f2 z z ≠ 0; simp only [dslope_same]; exact mul_ne_zero (hd1 hb.1) (hd2 hb.2))).congr_of_eventuallyEq (by
            filter_upwards [hΨN z] with w _
            by_cases hwz : w = z
            · subst hwz; simp
            · rw [Function.update_of_ne hwz]; change Φ w / Ψ w = dslope (dslope Φ z) z w / (dslope f1 z w * dslope f2 z w)
              rw [Ą hΦz w, Ą (f := dslope Φ z) (by rwa [dslope_same]) w]
              have hΨw : Ψ w = (w - z) ^ 2 * (dslope f1 z w * dslope f2 z w) := by
                change f1 w * f2 w = _; rw [Ą (show f1 z = 0 from (Ĭ hτ hτ1 _).2 hb.1) w, Ą (show f2 z = 0 from (Ĭ hτ hτ1 _).2 hb.2) w]; ring
              rw [hΨw, ← mul_assoc, ← sq, mul_div_mul_left _ _ (pow_ne_zero 2 (sub_ne_zero.2 hwz))])
        · have hdΨ : deriv Ψ z ≠ 0 := by
            change deriv (λ w ↦ f1 w * f2 w) z ≠ 0; rw [((hf1 z).hasDerivAt.fun_mul (hf2 z).hasDerivAt).deriv]
            rcases (hΨZ z).1 hΨz with h1 | h2
            · rw [show f1 z = 0 from (Ĭ hτ hτ1 _).2 h1, zero_mul, add_zero]
              exact mul_ne_zero (hd1 h1) (mt (Ĭ hτ hτ1 _).1 (λ h2 ↦ hb ⟨h1, h2⟩))
            · rw [show f2 z = 0 from (Ĭ hτ hτ1 _).2 h2, mul_zero, zero_add]
              exact mul_ne_zero (mt (Ĭ hτ hτ1 _).1 (λ h1 ↦ hb ⟨h1, h2⟩)) (hd2 h2)
          refine ⟨dslope Φ z z / dslope Ψ z z, ?_⟩
          refine ((ď hΦD z z).div (ď hΨD z z) (by rwa [dslope_same])).congr_of_eventuallyEq (by
            filter_upwards [hΨN z] with w _
            by_cases hwz : w = z
            · subst hwz; simp
            · rw [Function.update_of_ne hwz]; change Φ w / Ψ w = dslope Φ z w / dslope Ψ z w; rw [Ą hΦz w, Ą hΨz w, mul_div_mul_left _ _ (sub_ne_zero.2 hwz)])
    let Q : ℂ → ℂ := λ z ↦ if Ψ z = 0 then Classical.choose (hQe z) else Φ z / Ψ z
    have hQD : Differentiable ℂ Q := λ z ↦ by
      by_cases hΨz : Ψ z = 0
      · refine (Classical.choose_spec (hQe z)).congr_of_eventuallyEq (by
          filter_upwards [hΨN z] with w hw
          by_cases hwz : w = z
          · subst hwz; simp [Q, hΨz]
          · simp [Q, hw hwz, hwz])
      · refine ((hΦD z).div (hΨD z) hΨz).congr_of_eventuallyEq (by
          filter_upwards [(hΨD.continuous.isOpen_preimage _ isOpen_ne).mem_nhds hΨz] with w hw
          have hw' : Ψ w ≠ 0 := hw; simp [Q, hw'])
    have hQp : ∀ p : ℂ, (∀ w, Ψ w ≠ 0 → Q (w + p) = Q w) → ∀ z, Q (z + p) = Q z := λ p hp z ↦
      by
      have hne : ∀ᶠ w in 𝓝[≠] z, Q (w + p) = Q w := by
        filter_upwards [nhdsWithin_le_nhds (hΨN z), self_mem_nhdsWithin] with w hw hwz; exact hp w (hw hwz)
      exact tendsto_nhds_unique ((hQD.continuous.comp (continuous_id.add continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        ((hQD.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hne.mono λ _ h ↦ h.symm))
    have hQ1 : ∀ z, Q (z + L.ω₁) = Q z := hQp L.ω₁ λ w hw ↦ by
      have h1 : Ψ (w + L.ω₁) = Ψ w := by
        dsimp only [Ψ, f1, f2]; rw [show w + L.ω₁ - u₀ = (w - u₀) + (Ô hτ hτ1).ω₁ by ring,
          show w + L.ω₁ + u₀ = (w + u₀) + (Ô hτ hτ1).ω₁ by ring, ŝ hτ hτ1, ŝ hτ hτ1]
      have hΦ1 : Φ (w + L.ω₁) = Φ w := by
        have hi : w + L.ω₁ ∈ L.lattice ↔ w ∈ L.lattice := ⟨λ h ↦ by simpa using sub_mem h L.ω₁_mem_lattice, λ h ↦ add_mem h L.ω₁_mem_lattice⟩
        dsimp only [Φ]; by_cases h : w ∈ L.lattice
        · rw [if_pos (hi.2 h), if_pos h, Ϫ hτ hτ1]
        · rw [if_neg (hi.not.2 h), if_neg h, ŝ hτ hτ1, L.weierstrassP_add_coe w ⟨L.ω₁, L.ω₁_mem_lattice⟩]
      dsimp only [Q]; rw [if_neg (by rwa [h1]), if_neg hw, hΦ1, h1]
    have hQ2 : ∀ z, Q (z + L.ω₂) = Q z := hQp L.ω₂ λ w hw ↦ by
      have h2 : Ψ (w + L.ω₂) = Complex.exp (-2 * w) * Ψ w := by
        dsimp only [Ψ, f1, f2]; rw [show w + L.ω₂ - u₀ = (w - u₀) + (Ô hτ hτ1).ω₂ by ring,
          show w + L.ω₂ + u₀ = (w + u₀) + (Ô hτ hτ1).ω₂ by ring, Ŝ hτ hτ1, Ŝ hτ hτ1]
        have : (-Complex.exp (-(w - u₀))) * (-Complex.exp (-(w + u₀))) = Complex.exp (-2 * w) := by
          rw [neg_mul_neg, ← Complex.exp_add]; congr 1; ring
        linear_combination (ß τ (w - u₀) * ß τ (w + u₀)) * this
      have hΦ2 : Φ (w + L.ω₂) = Complex.exp (-2 * w) * Φ w := by
        have hi : w + L.ω₂ ∈ L.lattice ↔ w ∈ L.lattice := ⟨λ h ↦ by simpa using sub_mem h L.ω₂_mem_lattice, λ h ↦ add_mem h L.ω₂_mem_lattice⟩
        have he2 : (-Complex.exp (-w)) ^ 2 = Complex.exp (-2 * w) := by rw [neg_sq, sq, ← Complex.exp_add]; congr 1; ring
        dsimp only [Φ]; by_cases h : w ∈ L.lattice
        · rw [if_pos (hi.2 h), if_pos h, ϩ hτ hτ1 h, mul_pow, he2]
        · rw [if_neg (hi.not.2 h), if_neg h, Ŝ hτ hτ1, mul_pow, he2, L.weierstrassP_add_coe w ⟨L.ω₂, L.ω₂_mem_lattice⟩]; ring
      dsimp only [Q]; rw [if_neg (by rw [h2]; exact mul_ne_zero (Complex.exp_ne_zero _) hw), if_neg hw, hΦ2, h2,
        mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
    have hΨ0 : Ψ 0 ≠ 0 := by
      rw [Ne, hΨZ]; rintro (h | h)
      · exact hu₀ (by simpa using neg_mem h)
      · exact hu₀ (by simpa using h)
    have hQ0 : Q 0 ≠ 0 := by
      simp only [Q, hΨ0, ↓reduceIte, Φ, zero_mem, ↓reduceIte]
      exact div_ne_zero (pow_ne_zero 2 (ϔ hτ hτ1 (zero_mem _))) hΨ0
    by_contra hnot
    have hΨu : Ψ u ≠ 0 := by rwa [Ne, hΨZ]
    have hQu : Q u = 0 := by dsimp only [Q, Φ]; rw [if_neg hΨu, if_neg hu, heq, sub_self, mul_zero, zero_div]
    exact hQ0 ((𝒵 L Q hQD hQ1 hQ2 u).symm.trans hQu)
  · rintro (h | h)
    · rw [show u = u₀ + (u - u₀) by ring, L.weierstrassP_add_coe u₀ ⟨u - u₀, h⟩]
    · rw [show u = -u₀ + (u + u₀) by ring, L.weierstrassP_add_coe (-u₀) ⟨u + u₀, h⟩, L.weierstrassP_neg]

lemma Ř {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) :
    let L := Ô hτ hτ1
    let e1 := L.weierstrassP (L.ω₁ / 2)
    let e2 := L.weierstrassP (L.ω₂ / 2)
    let e3 := L.weierstrassP ((L.ω₁ + L.ω₂) / 2)
    e1 ≠ e2 ∧ e1 ≠ e3 ∧ e2 ≠ e3 ∧
    (∀ x, 4 * x ^ 3 - L.g₂ * x - L.g₃ = 4 * (x - e1) * (x - e2) * (x - e3)) ∧
    (∀ x, 12 * x ^ 2 - L.g₂ = 4 * ((x - e2) * (x - e3) + (x - e1) * (x - e3) + (x - e1) * (x - e2))) := by
  let L := Ô hτ hτ1
  let h1 := L.ω₁ / 2; let h2 := L.ω₂ / 2; let h3 := (L.ω₁ + L.ω₂) / 2
  have hrat : ∀ (α β : ℚ), (α.den ≠ 1 ∨ β.den ≠ 1) → (α : ℂ) * L.ω₁ + (β : ℂ) * L.ω₂ ∉ L.lattice :=
    λ α β hn hm ↦ by have h := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := α) (β := β)).1 hm; rcases hn with h1 | h2; exact h1 h.1; exact h2 h.2
  have hh1 : h1 ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have hh2 : h2 ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have hh3 : h3 ∉ L.lattice := by convert hrat (1 / 2) (1 / 2) (Or.inl (by norm_num)) using 1; simp [h3]; ring_nf
  have hrt : ∀ w, w ∉ L.lattice → 2 * w ∈ L.lattice → 4 * L.weierstrassP w ^ 3 - L.g₂ * L.weierstrassP w - L.g₃ = 0 :=
    λ w hwn h2w ↦ by
      have h : L.derivWeierstrassP w = L.derivWeierstrassP (-w + 2 * w) := by ring_nf
      rw [L.derivWeierstrassP_add_coe (-w) ⟨2 * w, h2w⟩, L.derivWeierstrassP_neg] at h
      have h0 : L.derivWeierstrassP w = 0 := by linear_combination h / 2
      rw [← L.derivWeierstrassP_sq w hwn, h0]; ring
  let e1 := L.weierstrassP h1; let e2 := L.weierstrassP h2; let e3 := L.weierstrassP h3
  have he1 : 4 * e1 ^ 3 - L.g₂ * e1 - L.g₃ = 0 := hrt h1 hh1 (by convert L.ω₁_mem_lattice using 1; simp [h1]; ring)
  have he2 : 4 * e2 ^ 3 - L.g₂ * e2 - L.g₃ = 0 := hrt h2 hh2 (by convert L.ω₂_mem_lattice using 1; simp [h2]; ring)
  have he3 : 4 * e3 ^ 3 - L.g₂ * e3 - L.g₃ = 0 := hrt h3 hh3 (by convert add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice using 1; simp [h3]; ring)
  have h12 : e1 ≠ e2 := λ h ↦ by
    rcases (Ŕ hτ hτ1 hh2 hh1).1 h with hm | hm
    · exact hrat (1 / 2) (-1 / 2) (Or.inl (by norm_num)) (by convert hm using 1; simp [h1, h2]; ring)
    · exact hrat (1 / 2) (1 / 2) (Or.inl (by norm_num)) (by convert hm using 1; simp [h1, h2]; ring)
  have h13 : e1 ≠ e3 := λ h ↦ by
    rcases (Ŕ hτ hτ1 hh3 hh1).1 h with hm | hm
    · exact hrat 0 (-1 / 2) (Or.inr (by norm_num)) (by convert hm using 1; simp [h1, h3]; ring)
    · exact hrat 1 (1 / 2) (Or.inr (by norm_num)) (by convert hm using 1; simp [h1, h3]; ring)
  have h23 : e2 ≠ e3 := λ h ↦ by
    rcases (Ŕ hτ hτ1 hh3 hh2).1 h with hm | hm
    · exact hrat (-1 / 2) 0 (Or.inl (by norm_num)) (by convert hm using 1; simp [h2, h3]; ring)
    · exact hrat (1 / 2) 1 (Or.inl (by norm_num)) (by convert hm using 1; simp [h2, h3]; ring)
  have hd12 : 4 * (e1 ^ 2 + e1 * e2 + e2 ^ 2) - L.g₂ = 0 :=
    (mul_eq_zero.1 (show (e1 - e2) * (4 * (e1 ^ 2 + e1 * e2 + e2 ^ 2) - L.g₂) = 0 by linear_combination he1 - he2)).resolve_left (sub_ne_zero.2 h12)
  have hd13 : 4 * (e1 ^ 2 + e1 * e3 + e3 ^ 2) - L.g₂ = 0 :=
    (mul_eq_zero.1 (show (e1 - e3) * (4 * (e1 ^ 2 + e1 * e3 + e3 ^ 2) - L.g₂) = 0 by linear_combination he1 - he3)).resolve_left (sub_ne_zero.2 h13)
  have hs0 : e1 + e2 + e3 = 0 :=
    (mul_eq_zero.1 (show 4 * (e2 - e3) * (e1 + e2 + e3) = 0 by linear_combination hd12 - hd13)).resolve_left (ğ (by norm_num) (sub_ne_zero.2 h23))
  have hg2 : L.g₂ = -4 * (e1 * e2 + e1 * e3 + e2 * e3) := by linear_combination -hd12 + 4 * (e1 + e2) * hs0
  have hg3 : L.g₃ = 4 * e1 * e2 * e3 := by linear_combination -he1 - e1 * hg2 + 4 * e1 ^ 2 * hs0
  exact ⟨h12, h13, h23, λ x ↦ by linear_combination -x * hg2 - hg3 + 4 * x ^ 2 * hs0, λ x ↦ by linear_combination -hg2 + 8 * x * hs0⟩

lemma ἂ {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) {u v : ℂ}
    (hu : u ∉ (Ô hτ hτ1).lattice) (hv : v ∉ (Ô hτ hτ1).lattice)
    (hp : (Ô hτ hτ1).weierstrassP u = (Ô hτ hτ1).weierstrassP v)
    (hp' : (Ô hτ hτ1).derivWeierstrassP u = (Ô hτ hτ1).derivWeierstrassP v) :
    u - v ∈ (Ô hτ hτ1).lattice := by
  let L := Ô hτ hτ1
  rcases (Ŕ hτ hτ1 hv hu).1 hp with h1 | h2
  · exact h1
  · have hP'v : L.derivWeierstrassP v = 0 := by
      rw [show u = -v + (u + v) by ring, L.derivWeierstrassP_add_coe (-v) ⟨u + v, h2⟩, L.derivWeierstrassP_neg] at hp'
      linear_combination -hp' / 2
    obtain ⟨_, _, _, hf, _⟩ := Ř hτ hτ1
    have h0 : 4 * (L.weierstrassP v - L.weierstrassP (L.ω₁ / 2)) * (L.weierstrassP v - L.weierstrassP (L.ω₂ / 2)) *
        (L.weierstrassP v - L.weierstrassP ((L.ω₁ + L.ω₂) / 2)) = 0 := by
      rw [← hf, ← L.derivWeierstrassP_sq v hv, hP'v]; ring
    have hh3 : (L.ω₁ + L.ω₂) / 2 ∉ L.lattice := by
      have h := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).not.2 (by norm_num)
      rwa [show (L.ω₁ + L.ω₂) / 2 = ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂ by push_cast; ring]
    have hstep : ∀ w, w ∉ L.lattice → 2 * w ∈ L.lattice → L.weierstrassP v = L.weierstrassP w → 2 * v ∈ L.lattice :=
      λ w hwn h2w he ↦ by
        rcases (Ŕ hτ hτ1 hwn hv).1 he with hm | hm
        · convert add_mem (add_mem hm hm) h2w using 1; ring
        · convert sub_mem (add_mem hm hm) h2w using 1; ring
    have h2v : 2 * v ∈ L.lattice := by
      simp only [mul_eq_zero, sub_eq_zero, show (4 : ℂ) ≠ 0 by norm_num, false_or] at h0
      rcases h0 with (h | h) | h
      · exact hstep _ L.ω₁_div_two_notMem_lattice (by convert L.ω₁_mem_lattice using 1; ring) h
      · exact hstep _ L.ω₂_div_two_notMem_lattice (by convert L.ω₂_mem_lattice using 1; ring) h
      · exact hstep _ hh3 (by convert add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice using 1; ring) h
    convert sub_mem h2 h2v using 1; ring

lemma ũ (s : Fin 3 →₀ ℕ) (c : ℂ) :
    Í 0 (monomial s c) = monomial (Finsupp.equivFunOnFinite.symm (λ i : Fin 2 ↦ s i.succ)) c := by
  rw [Í, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  change C c * (1 ^ s 0 * X 0 ^ s 1 * X 1 ^ s 2) = _
  rw [one_pow, one_mul, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [Finsupp.equivFunOnFinite]

lemma Ὢ {d : ℕ} {G H : Ò}
    (hG : G.IsHomogeneous d) (hH : H.IsHomogeneous d) (he : Í 0 G = Í 0 H) : G = H := by
  suffices ∀ P : Ò, P.IsHomogeneous d → Í 0 P = 0 → P = 0 from
    sub_eq_zero.1 (this (G - H) (hG.sub hH) (by rw [map_sub, he, sub_self]))
  intro P hP h0; ext s; rw [coeff_zero]
  by_cases hs : s.degree = d
  · let t : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (λ i ↦ s i.succ)
    have hct : (Í 0 P).coeff t = P.coeff s := by
      conv_lhs => rw [P.as_sum, map_sum, coeff_sum]
      rw [Þ s]
      · rw [ũ, coeff_monomial, if_pos rfl]
      · intro r hr hrs; rw [ũ, coeff_monomial, if_neg]; intro hte; apply hrs
        have h1 : r 1 = s 1 := by simpa [t, Finsupp.equivFunOnFinite] using congrArg (λ f : Fin 2 →₀ ℕ ↦ f 0) hte
        have h2 : r 2 = s 2 := by simpa [t, Finsupp.equivFunOnFinite] using congrArg (λ f : Fin 2 →₀ ℕ ↦ f 1) hte
        have hrs' : r.degree = d := by rw [Æ]; exact hP (mem_support_iff.1 hr)
        have hsum3 : ∀ u : Fin 3 →₀ ℕ, u.degree = u 0 + u 1 + u 2 := λ u ↦ by
          change u.sum (λ _ e ↦ e) = _; rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
        have h0' : r 0 = s 0 := by rw [hsum3] at hrs' hs; omega
        ext i; fin_cases i <;> assumption
      · intro hn; rw [notMem_support_iff.1 hn, map_zero, map_zero, coeff_zero]
    rw [← hct, h0, coeff_zero]
  · by_contra hne; exact hs (by rw [Æ]; exact hP hne)

lemma ϋ {k : ℕ} (q : MvPolynomial (Fin 2) ℂ) (hq : q.totalDegree ≤ k) :
    ∃ Q : MvPolynomial (Fin 3) ℂ, Q.IsHomogeneous k ∧ Í 0 Q = q := by
  let emb (t : Fin 2 →₀ ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.cons (k - (t 0 + t 1)) (λ i ↦ t i))
  refine ⟨∑ t ∈ q.support, monomial (emb t) (q.coeff t), ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ λ t ht s hs ↦ ?_
    rw [coeff_monomial] at hs; split_ifs at hs with h
    · subst h
      have h1 : t.sum (λ _ e ↦ e) ≤ q.totalDegree := Finset.le_sup (f := λ s : Fin 2 →₀ ℕ ↦ s.sum λ _ e ↦ e) ht
      rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h1
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
      change (k - (t 0 + t 1)) * 1 + t 0 * 1 + t 1 * 1 = k; omega
    · exact (hs rfl).elim
  · rw [map_sum]; conv_rhs => rw [q.as_sum]
    refine Finset.sum_congr rfl λ t _ ↦ by
      rw [ũ]; rw [show Finsupp.equivFunOnFinite.symm (λ i : Fin 2 ↦ (emb t) i.succ) = t by ext i; simp [emb, Finsupp.equivFunOnFinite]]

lemma ϊ {σ : Type*} [ŀ σ] {d : ℕ} {P : ē σ ℂ} (hP : P.IsHomogeneous d) (c : ℂ) (v : σ → ℂ) :
    eval (λ i ↦ c * v i) P = c ^ d * eval v P := by
  rw [P.as_sum, map_sum, map_sum, č]
  refine ă rfl λ s hs ↦ ?_
  have hd : s.sum (λ _ e ↦ e) = d := by change s.degree = d; rw [Æ]; exact hP (mem_support_iff.1 hs)
  rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
  simp only [ł, Ñ, Finset.prod_pow_eq_pow_sum]
  rw [Finsupp.sum_fintype _ _ (by simp)] at hd; rw [hd]; ring

lemma ὥ {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1) (w : Fin 9 → ℝ) (a : ℝ) :
    ∃ C : MvPolynomial (Fin 3) ℂ, C.IsHomogeneous 3 ∧
      ∃ X : Fin 3 → Į (τ : ℂ) 3 (è τ (((∑ i, w i) + a) / 3)),
        Œ (λ i ↦ (X i).1) = Ideal.span ({C} : Set _) ∧
        ∀ (q : ℕ) (ξ : Fin q → ℂ),
          Function.Injective (Ŷ τ hτ (1 / 2) w ξ) →
          ∃ chart : Fin (9 + q) → Fin 3,
            (∀ b, (X (chart b)).1 (õ (λ i ↦ ((τ ^ w i : ℝ) : ℂ)) (Ś (è τ (1 / 2)) ξ) b) ≠ 0) ∧
            Function.Injective (λ b ↦ ő (chart b) (ū (Õ (λ i ↦ (X i).1) (chart b)
              (õ (λ i ↦ ((τ ^ w i : ℝ) : ℂ)) (Ś (è τ (1 / 2)) ξ) b)))) ∧
            (∀ b, ó (Í (chart b) C) (Õ (λ i ↦ (X i).1) (chart b)
              (õ (λ i ↦ ((τ ^ w i : ℝ) : ℂ)) (Ś (è τ (1 / 2)) ξ) b)) ≠ 0) := by
  let L := Ô hτ hτone
  let O : ℂ := (τ : ℂ)
  have hq0 : O ≠ 0 := Complex.ofReal_ne_zero.2 hτ.ne'
  let η : ℝ := ((∑ i, w i) + a) / 3
  let γ : ℂ := è τ η
  let α : ℂ := -è τ (η / 3)
  have hα : α ≠ 0 := neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hτ _).ne')
  have hα3 : (-α) ^ 3 = γ := by
    simp only [α, neg_neg, è, γ]; rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; congr 2; push_cast; ring
  let l : MvPolynomial (Fin 3) ℂ := X 2 ^ 2 * X 0 - 4 * X 1 ^ 3 + C L.g₂ * X 1 * X 0 ^ 2 + C L.g₃ * X 0 ^ 3
  have hC : l.IsHomogeneous 3 := by
    have hX := λ i : Fin 3 ↦ isHomogeneous_X ℂ i
    exact (((((hX 2).pow 2).mul (hX 0)).sub (by simpa [map_ofNat] using (isHomogeneous_C (Fin 3) (4 : ℂ)).mul ((hX 1).pow 3))).add
      (by simpa [mul_assoc] using (isHomogeneous_C (Fin 3) L.g₂).mul ((hX 1).mul ((hX 0).pow 2)))).add
      (by simpa using (isHomogeneous_C (Fin 3) L.g₃).mul ((hX 0).pow 3))
  have hlog : Complex.exp L.ω₂ = O := by simp [L, Ô, O, ← Complex.ofReal_exp, Real.exp_log hτ]
  let g : Fin 3 → Į O 3 γ := λ i ↦ ᾉ hq0 (λ z ↦ Ŗ (Ņ hτ hτone i) (z / α))
    (λ z W ↦ (Ὠ hτ hτone _ (λ u ↦ (ż hτ hτone i u).1) (𝒿 hτ hτone i) (div_ne_zero W hα)).fun_comp' z
      (differentiableAt_fun_id.div_const α))
    (λ z W ↦ by
      let u := Complex.log (z / α)
      have he : Complex.exp u = z / α := Complex.exp_log (div_ne_zero W hα)
      rw [show O * z / α = Complex.exp (u + L.ω₂) by rw [Complex.exp_add, he, hlog]; ring,
        Ŏ hτ hτone _ (λ v ↦ (ż hτ hτone i v).1), (ż hτ hτone i u).2,
        show Ņ hτ hτone i u = Ŗ (Ņ hτ hτone i) (z / α) by rw [← he, Ŏ hτ hτone _ (λ v ↦ (ż hτ hτone i v).1)]]
      rw [show -Complex.exp (-3 * u) = γ * z ^ (-(3 : ℤ)) by
        rw [show (-3 : ℂ) * u = ((-3 : ℤ) : ℂ) * u by push_cast; ring, Complex.exp_int_mul, he, div_zpow, zpow_neg, zpow_neg,
          show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast, ← hα3]; field_simp [W, hα]])
  have D : ∀ i u, (g i).1 (α * Complex.exp u) = Ņ hτ hτone i u := λ i u ↦ by
    change ą (λ z ↦ Ŗ (Ņ hτ hτone i) (z / α)) (α * Complex.exp u) = _
    rw [ą, if_neg (mul_ne_zero hα (Complex.exp_ne_zero u)), mul_div_cancel_left₀ _ hα,
      Ŏ hτ hτone _ (λ v ↦ (ż hτ hτone i v).1)]
  have hC0 : Í 0 l = X 1 ^ 2 - 4 * X 0 ^ 3 + C L.g₂ * X 0 + C L.g₃ := by
    have ι : Fin.insertNth (α := λ _ : Fin 3 ↦ MvPolynomial (Fin 2) ℂ) 0 1 X 0 = 1 := rfl
    have θ : Fin.insertNth (α := λ _ : Fin 3 ↦ MvPolynomial (Fin 2) ℂ) 0 1 X 1 = X 0 := rfl
    have ε : Fin.insertNth (α := λ _ : Fin 3 ↦ MvPolynomial (Fin 2) ℂ) 0 1 X 2 = X 1 := rfl
    simp only [l, Í, map_add, map_sub, map_mul, map_pow, map_ofNat, eval₂Hom_X', eval₂Hom_C, ι, θ, ε]; ring
  refine ⟨l, hC, g, le_antisymm ?_ ?_, ?_⟩
  · intro P hP; rw [Ů] at hP; rw [← sum_homogeneousComponent P]
    refine Ideal.sum_mem _ λ d _ ↦ ?_
    set G := P.homogeneousComponent d
    have hG : G.IsHomogeneous d := homogeneousComponent_isHomogeneous d P
    -- Recursive scaling sequence o k with (g i) (O^k * z) = o k * (g i) z
    have hG0 : ∀ z ≠ 0, eval (λ i ↦ (g i).1 z) G = 0 := λ z W ↦ by
      let o : ℕ → ℂ := Nat.rec 1 (λ k s ↦ γ * (O ^ k * z) ^ (-(3 : ℤ)) * s)
      have β : ∀ k i, (g i).1 (O ^ k * z) = o k * (g i).1 z := λ k ↦ by
        induction k with
        | zero => intro i; simp [o]
        | succ k ih => intro i; rw [pow_succ', mul_assoc, (g i).2.2.2 _ (mul_ne_zero (pow_ne_zero k hq0) W), ih i]; dsimp [o]; ring
      have Z : ∀ k, o k ≠ 0 := λ k ↦ by
        induction k with
        | zero => exact one_ne_zero
        | succ k ih =>
          exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hτ _).ne')
            (zpow_ne_zero _ (mul_ne_zero (pow_ne_zero k hq0) W))) ih
      have I : 0 < ‖γ‖ * ‖z‖ ^ (-(3 : ℤ)) :=
        mul_pos (norm_pos_iff.2 (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hτ _).ne')) (zpow_pos (norm_pos_iff.2 W) _)
      obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hτ.le 3)
        (pow_lt_one₀ hτ.le hτone (by norm_num))).eventually (gt_mem_nhds I)).exists
      have hst : StrictMono (λ n ↦ ‖o (K + n)‖) := strictMono_nat_of_lt_succ λ n ↦ by
        have hn : ‖o (K + n + 1)‖ = (‖γ‖ * ‖z‖ ^ (-(3 : ℤ)) / (τ ^ 3) ^ (K + n)) * ‖o (K + n)‖ := by
          change ‖γ * (O ^ (K + n) * z) ^ (-(3 : ℤ)) * o (K + n)‖ = _
          simp only [norm_mul, norm_zpow, norm_pow, show ‖O‖ = τ by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]]
          rw [mul_zpow, zpow_neg, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_mul, mul_comm (K + n) 3, pow_mul]
          ring
        rw [show K + (n + 1) = K + n + 1 by omega, hn]
        have hlt : (τ ^ 3) ^ (K + n) < ‖γ‖ * ‖z‖ ^ (-(3 : ℤ)) :=
          lt_of_le_of_lt (pow_le_pow_of_le_one (pow_nonneg hτ.le 3) (pow_le_one₀ hτ.le hτone.le) (Nat.le_add_right K n)) hK
        have hgt : 1 < ‖γ‖ * ‖z‖ ^ (-(3 : ℤ)) / (τ ^ 3) ^ (K + n) := (one_lt_div (pow_pos (pow_pos hτ 3) _)).2 hlt
        nlinarith [norm_pos_iff.2 (Z (K + n))]
      let R : Polynomial ℂ := ∑ j ∈ Finset.range (P.totalDegree + 1),
        Polynomial.C (eval (λ i ↦ (g i).1 z) (P.homogeneousComponent j)) * Polynomial.X ^ j
      have hRz : ∀ n, R.eval (o (K + n)) = 0 := λ n ↦ by
        have H := hP (O ^ (K + n) * z) (mul_ne_zero (pow_ne_zero (K + n) hq0) W)
        rw [← sum_homogeneousComponent P, map_sum] at H; rw [← H]
        simp only [R, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        refine Finset.sum_congr rfl λ j _ ↦ by
          rw [show (λ i ↦ (g i).1 (O ^ (K + n) * z)) = λ i ↦ o (K + n) * (g i).1 z from funext (β _),
            ϊ (homogeneousComponent_isHomogeneous j P), mul_comm]
      have hR0 : R = 0 := by
        by_contra hne
        let S := (Finset.range (R.natDegree + 1)).image (λ n ↦ o (K + n))
        have hsub : S.val ⊆ R.roots := λ x hx ↦ by
          have hx' : x ∈ S := hx; obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 hx'; exact (Polynomial.mem_roots hne).2 (hRz n)
        have hle := Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).2 hsub)
        rw [Finset.card_val, Finset.card_image_of_injective _ (λ a b h ↦ hst.injective (congrArg norm h)), Finset.card_range] at hle
        have := Polynomial.card_roots' R; omega
      by_cases μ : d ∈ Finset.range (P.totalDegree + 1)
      · have hc := congrArg (λ p : Polynomial ℂ ↦ p.coeff d) hR0
        simp only [R, Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hc
        rw [Finset.sum_eq_single d (λ j _ hjd ↦ by simp [hjd.symm]) (λ hn ↦ (hn μ).elim)] at hc; simpa [G] using hc
      · simp [G, homogeneousComponent_eq_zero d P (by simp [Finset.mem_range] at μ; omega)]
    -- Divide φ (Í 0 G) by monic M = X² - C fP
    let φ : MvPolynomial (Fin 2) ℂ →+* Polynomial (Polynomial ℂ) :=
      eval₂Hom (Polynomial.C.comp Polynomial.C) (λ i ↦ if i = 0 then Polynomial.C Polynomial.X else Polynomial.X)
    let ψ : Polynomial (Polynomial ℂ) →+* MvPolynomial (Fin 2) ℂ :=
      Polynomial.eval₂RingHom (Polynomial.eval₂RingHom C (X 0)) (X 1)
    have hψφ : ∀ p, ψ (φ p) = p := λ p ↦ by
      induction p using MvPolynomial.induction_on with
      | C a => simp [φ, ψ]
      | add a b ha I => simp [ha, I]
      | mul_X a i ha => rw [map_mul, map_mul, ha]; fin_cases i <;> simp [φ, ψ]
    let fP : Polynomial ℂ := 4 * Polynomial.X ^ 3 - Polynomial.C L.g₂ * Polynomial.X - Polynomial.C L.g₃
    let M : Polynomial (Polynomial ℂ) := Polynomial.X ^ 2 - Polynomial.C fP
    have hMd : (Polynomial.C fP).degree < (Polynomial.X ^ 2 : Polynomial (Polynomial ℂ)).degree := by
      rw [Polynomial.degree_X_pow]; exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)
    have hφC : φ (Í 0 l) = M := by
      rw [hC0]; simp only [φ, M, fP, map_add, map_sub, map_mul, map_pow, map_ofNat, eval₂Hom_X', eval₂Hom_C, RingHom.comp_apply, ite_true, show ¬((1 : Fin 2) = 0) by decide, ite_false]; ring
    have hdiv := Polynomial.modByMonic_add_div (φ (Í 0 G)) M
    let ω := φ (Í 0 G) %ₘ M; let Qp := φ (Í 0 G) /ₘ M
    have hRf : ω = Polynomial.C (ω.coeff 0) + Polynomial.C (ω.coeff 1) * Polynomial.X := by
      have hlt : ω.degree < 2 := by
        have := Polynomial.degree_modByMonic_lt (φ (Í 0 G)) ((Polynomial.monic_X_pow 2).sub_of_left hMd)
        rwa [Polynomial.degree_sub_eq_left_of_degree_lt hMd, Polynomial.degree_X_pow] at this
      apply Polynomial.ext; intro k; match k with
      | 0 => simp
      | 1 => simp
      | k + 2 =>
        rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X, if_neg (by omega), if_neg (by omega),
          zero_add, Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hlt (WithBot.coe_le_coe.2 (by omega : 2 ≤ k + 2)))]
    have hEv : ∀ u ∉ L.lattice, (ω.coeff 0).eval (L.weierstrassP u) + (ω.coeff 1).eval (L.weierstrassP u) * L.derivWeierstrassP u = 0 := by
      intro u T
      have hφe : ∀ p x y, ((φ p).map (Polynomial.evalRingHom x)).eval y = eval (λ i : Fin 2 ↦ if i = 0 then x else y) p := λ p x y ↦ by
        induction p using MvPolynomial.induction_on with
        | C a => simp [φ]
        | add a b ha I => simp [ha, I]
        | mul_X a i ha => rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, map_mul, ha]; fin_cases i <;> simp [φ]
      let v0 : Fin 3 → ℂ := Fin.insertNth 0 1 (λ j : Fin 2 ↦ if j = 0 then L.weierstrassP u else L.derivWeierstrassP u)
      have hGe : eval (λ i : Fin 2 ↦ if i = 0 then L.weierstrassP u else L.derivWeierstrassP u) (Í 0 G) = 0 := by
        have N := hG0 (α * Complex.exp u) (mul_ne_zero hα (Complex.exp_ne_zero u))
        have hU : (λ i ↦ (g i).1 (α * Complex.exp u)) = λ i ↦ ß τ u ^ 3 * v0 i := by
          funext i; rw [D i u]; fin_cases i
          · change ß τ u ^ 3 = ß τ u ^ 3 * 1; simp
          · rfl
          · change (if u ∈ L.lattice then _ else ß τ u ^ 3 * L.derivWeierstrassP u) = ß τ u ^ 3 * L.derivWeierstrassP u; rw [if_neg T]
        rw [hU, ϊ hG] at N
        have H : eval v0 G = 0 := (mul_eq_zero.1 N).resolve_left (pow_ne_zero d (pow_ne_zero 3 (mt (Ĭ hτ hτone u).1 T)))
        have μ : ∀ Q : MvPolynomial (Fin 3) ℂ, eval (λ i : Fin 2 ↦ if i = 0 then L.weierstrassP u else L.derivWeierstrassP u) (Í 0 Q) = eval v0 Q := λ Q ↦ by
          induction Q using MvPolynomial.induction_on with
          | C c => simp [Í]
          | add p q hp hq => simp [hp, hq]
          | mul_X p i hp =>
            rw [map_mul, map_mul, map_mul, hp]; congr 1; rw [Í, eval₂Hom_X', eval_X]
            fin_cases i
            · change eval _ (1 : MvPolynomial (Fin 2) ℂ) = 1; simp
            · change eval _ (X (0 : Fin 2)) = L.weierstrassP u; simp
            · change eval _ (X (1 : Fin 2)) = L.derivWeierstrassP u; simp
        rw [μ, H]
      have hMe : (M.map (Polynomial.evalRingHom (L.weierstrassP u))).eval (L.derivWeierstrassP u) = 0 := by
        simp [M, fP, L.derivWeierstrassP_sq u T]
      have μ := congrArg (λ p ↦ (p.map (Polynomial.evalRingHom (L.weierstrassP u))).eval (L.derivWeierstrassP u)) hdiv
      have hr := congrArg (λ p ↦ (p.map (Polynomial.evalRingHom (L.weierstrassP u))).eval (L.derivWeierstrassP u)) hRf
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.coe_evalRingHom] at μ hr
      change _ + _ = _ at μ; rw [hMe, zero_mul, add_zero, hφe, hGe] at μ; rw [← hr]; exact μ
    have hp0 : ∀ p : Polynomial ℂ, (∀ u ∉ L.lattice, p.eval (L.weierstrassP u) = 0) → p = 0 := λ p hp ↦ by
      by_contra hne
      let B : ℝ := (∑ r ∈ p.roots.toFinset, ‖r‖) + 1
      have hlat := L.compl_lattice_sdiff_singleton_mem_nhds 0
      obtain ⟨δ1, hδ1, hb1⟩ := Metric.mem_nhds_iff.1 hlat
      obtain ⟨δ2, hδ2, hb2⟩ := Metric.continuousAt_iff.1 (((L.differentiableOn_weierstrassPExcept 0).differentiableAt hlat).continuousAt) 1 zero_lt_one
      let M1 := ‖L.weierstrassPExcept 0 0‖ + 1
      have hBp : 0 < B := by linarith [Finset.sum_nonneg (s := p.roots.toFinset) (λ r _ ↦ norm_nonneg r)]
      let δ := min (min δ1 δ2) (1 / (B + M1 + 1)) / 2
      have hδp : 0 < δ := by positivity
      have hδ1' : δ < δ1 := by have : δ ≤ δ1 / 2 := div_le_div_of_nonneg_right (le_trans (min_le_left _ _) (min_le_left _ _)) (by norm_num); linarith
      have hδ2' : δ < δ2 := by have : δ ≤ δ2 / 2 := div_le_div_of_nonneg_right (le_trans (min_le_left _ _) (min_le_right _ _)) (by norm_num); linarith
      have hδ3' : δ < 1 / (B + M1 + 1) := by have : δ ≤ (1 / (B + M1 + 1)) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num); linarith [show 0 < 1 / (B + M1 + 1) by positivity]
      have hδl1 : δ < 1 := lt_of_lt_of_le hδ3' (div_le_one (by positivity) |>.2 (by linarith [norm_nonneg (L.weierstrassPExcept 0 0)]))
      let u : ℂ := (δ : ℂ)
      have hun : ‖u‖ = δ := by rw [Complex.norm_real, Real.norm_of_nonneg hδp.le]
      have huL : u ∉ L.lattice := λ hm ↦ hb1 (by rw [Metric.mem_ball, dist_zero_right, hun]; exact hδ1') ⟨hm, Complex.ofReal_ne_zero.2 hδp.ne'⟩
      have hE : ‖L.weierstrassPExcept 0 u‖ ≤ M1 := by
        have μ := hb2 (by rw [dist_zero_right, hun]; exact hδ2')
        rw [dist_eq_norm] at μ; linarith [norm_sub_norm_le (L.weierstrassPExcept 0 u) (L.weierstrassPExcept 0 0)]
      have hinv : B + M1 < ‖(1 : ℂ) / u ^ 2‖ := by
        rw [norm_div, norm_one, norm_pow, hun, one_div, lt_inv_comm₀ (by positivity) (pow_pos hδp 2)]
        have : δ ^ 2 < δ := by nlinarith
        have : (B + M1 + 1)⁻¹ < (B + M1)⁻¹ := inv_strictAnti₀ (by positivity) (by linarith)
        linarith [show 1 / (B + M1 + 1) = (B + M1 + 1)⁻¹ from one_div _]
      have hPn : B < ‖L.weierstrassP u‖ := by
        rw [show L.weierstrassP u = L.weierstrassPExcept 0 u + 1 / u ^ 2 by simpa using (L.weierstrassPExcept_add 0 u).symm]
        have := norm_sub_norm_le (1 / u ^ 2) (-L.weierstrassPExcept 0 u)
        rw [sub_neg_eq_add, add_comm, norm_neg] at this; linarith
      have hle := Finset.single_le_sum (f := λ r : ℂ ↦ ‖r‖) (λ r _ ↦ norm_nonneg r)
        (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hne).2 (hp u huL)))
      linarith
    have hR0 : ω.coeff 0 = 0 := hp0 _ λ u T ↦ by
      have H := hEv u T; have h2 := hEv (-u) (λ h ↦ T (by simpa using neg_mem h))
      rw [L.weierstrassP_neg, L.derivWeierstrassP_neg] at h2; linear_combination (H + h2) / 2
    have hR1 : ω.coeff 1 = 0 := (mul_eq_zero.1 (hp0 (ω.coeff 1 * fP) λ u T ↦ by
      have H := hEv u T; rw [hR0, Polynomial.eval_zero, zero_add] at H
      rw [Polynomial.eval_mul, show fP.eval (L.weierstrassP u) = L.derivWeierstrassP u ^ 2 by simp [fP, L.derivWeierstrassP_sq u T],
        sq, ← mul_assoc, H, zero_mul])).resolve_right (λ N ↦ by have := congrArg (λ p : Polynomial ℂ ↦ p.coeff 3) N; simp [fP, Polynomial.coeff_X_pow] at this)
    have κ : Í 0 G = Í 0 l * ψ Qp := by
      have := congrArg ψ hdiv; change ψ (ω + M * Qp) = ψ (φ (Í 0 G)) at this
      rw [show ω = 0 by rw [hRf, hR0, hR1]; simp, zero_add, map_mul, hψφ, ← hφC, hψφ] at this; exact this.symm
    -- Lift Í 0 G = Í 0 l * ψ Qp to l ∣ G via X 0 cancellation (zero totalDegree_mul_eq!)
    let k := max d ((ψ Qp).totalDegree + 3)
    obtain ⟨Q, hQhom, hQd⟩ := ϋ (ψ Qp) (by omega : (ψ Qp).totalDegree ≤ k - 3)
    have hX0G : X (0 : Fin 3) ^ (k - d) * G = l * Q := Ὢ (d := k)
      (by have := ((isHomogeneous_X ℂ (0 : Fin 3)).pow (k - d)).mul hG; rwa [one_mul, Nat.sub_add_cancel (le_max_left d _)] at this)
      (by have := hC.mul hQhom; rwa [Nat.add_sub_of_le (show 3 ≤ k by omega)] at this)
      (by rw [map_mul, map_pow, show Í 0 (X 0) = 1 by simp [Í], one_pow, one_mul, map_mul, hQd, κ])
    have ν : ∀ n : ℕ, ∀ Q : MvPolynomial (Fin 3) ℂ, X (0 : Fin 3) ^ n * G = l * Q → l ∣ G := by
      intro n; induction n with
      | zero => intro Q h; rw [pow_zero, one_mul] at h; exact ⟨Q, h⟩
      | succ n ih =>
        intro Q h
        let π : MvPolynomial (Fin 3) ℂ →+* MvPolynomial (Fin 2) ℂ :=
          eval₂Hom C (Fin.insertNth (α := λ _ : Fin 3 ↦ MvPolynomial (Fin 2) ℂ) 0 0 X)
        have hπ0 : π (X 0) = 0 := by simp [π]
        have hπC : π l = -4 * X 0 ^ 3 := by
          have ι : Fin.insertNth (α := λ _ : Fin 3 ↦ MvPolynomial (Fin 2) ℂ) 0 0 X 0 = 0 := rfl
          have θ : Fin.insertNth (α := λ _ : Fin 3 ↦ MvPolynomial (Fin 2) ℂ) 0 0 X 1 = X 0 := rfl
          have ε : Fin.insertNth (α := λ _ : Fin 3 ↦ MvPolynomial (Fin 2) ℂ) 0 0 X 2 = X 1 := rfl
          simp only [l, π, map_add, map_sub, map_mul, map_pow, map_ofNat, eval₂Hom_X', eval₂Hom_C, ι, θ, ε]; ring
        have hπQ : π Q = 0 := by
          have H := congrArg π h
          rw [map_mul, map_pow, hπ0, zero_pow (Nat.succ_ne_zero n), zero_mul, map_mul, hπC] at H
          exact (mul_eq_zero.1 H.symm).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 (X_ne_zero 0)))
        have hQdiv : X (0 : Fin 3) ∣ Q := by
          have hs0 : ∀ s ∈ Q.support, 0 < s 0 := λ s hs ↦ by
            by_contra N; have hs0' : s 0 = 0 := by omega
            let t : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (λ i ↦ s i.succ)
            have hc : (π Q).coeff t = Q.coeff s := by
              conv_lhs => rw [Q.as_sum, map_sum, coeff_sum]
              rw [Finset.sum_eq_single s]
              · rw [show π (monomial s (Q.coeff s)) = monomial t (Q.coeff s) by
                  rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
                  change C (Q.coeff s) * (0 ^ s 0 * X 0 ^ s 1 * X 1 ^ s 2) = _
                  rw [hs0', pow_zero, one_mul, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
                  simp [t, Finsupp.equivFunOnFinite], coeff_monomial, if_pos rfl]
              · intro r _ hrs
                by_cases hr0 : r 0 = 0
                · rw [show π (monomial r (Q.coeff r)) = monomial (Finsupp.equivFunOnFinite.symm (λ i : Fin 2 ↦ r i.succ)) (Q.coeff r) by
                    rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
                    change C (Q.coeff r) * (0 ^ r 0 * X 0 ^ r 1 * X 1 ^ r 2) = _
                    rw [hr0, pow_zero, one_mul, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
                    simp [Finsupp.equivFunOnFinite], coeff_monomial, if_neg]
                  intro he; apply hrs; ext i; fin_cases i
                  · change r 0 = s 0; omega
                  · simpa [t, Finsupp.equivFunOnFinite] using congrArg (λ f : Fin 2 →₀ ℕ ↦ f 0) he
                  · simpa [t, Finsupp.equivFunOnFinite] using congrArg (λ f : Fin 2 →₀ ℕ ↦ f 1) he
                · rw [show π (monomial r (Q.coeff r)) = 0 by
                    rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
                    change C (Q.coeff r) * (0 ^ r 0 * X 0 ^ r 1 * X 1 ^ r 2) = 0
                    rw [zero_pow hr0]; ring, coeff_zero]
              · intro hn; exact (hn hs).elim
            rw [hπQ, coeff_zero] at hc; exact (mem_support_iff.1 hs) hc.symm
          refine ⟨∑ s ∈ Q.support, monomial (s - Finsupp.single 0 1) (Q.coeff s), ?_⟩
          rw [Finset.mul_sum]; conv_lhs => rw [Q.as_sum]
          refine Finset.sum_congr rfl λ s hs ↦ ?_
          rw [X, monomial_mul, one_mul, add_comm, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (hs0 s hs))]
        obtain ⟨Q', rfl⟩ := hQdiv
        apply ih Q'
        exact mul_left_cancel₀ (X_ne_zero (0 : Fin 3)) (by rw [← mul_assoc, ← pow_succ', h]; ring)
    exact Ideal.mem_span_singleton.2 (ν (k - d) Q hX0G)
  · rw [Ideal.span_singleton_le_iff_mem, Ů]; intro z W
    let u := Complex.log (z / α)
    rw [show z = α * Complex.exp u by rw [Complex.exp_log (div_ne_zero W hα), mul_div_cancel₀ _ hα],
      show (λ i ↦ (g i).1 (α * Complex.exp u)) = λ i ↦ Ņ hτ hτone i u from funext (λ i ↦ D i u)]
    simp only [l, map_add, map_sub, map_mul, map_pow, map_ofNat, eval_X, eval_C]
    by_cases T : u ∈ L.lattice
    · simp [Ņ, (Ĭ hτ hτone u).2 T]
    · have N : Ņ hτ hτone 0 u = ß τ u ^ 3 := rfl
      have H : Ņ hτ hτone 1 u = ß τ u ^ 3 * L.weierstrassP u := rfl
      have h2 : Ņ hτ hτone 2 u = ß τ u ^ 3 * L.derivWeierstrassP u := by change (if u ∈ L.lattice then _ else _) = _; rw [if_neg T]
      rw [N, H, h2]; linear_combination ß τ u ^ 9 * L.derivWeierstrassP_sq u T
  · intro q ξ hinj
    set m : Fin (9 + q) → ℂ := λ b ↦ õ (λ i ↦ ((τ ^ w i : ℝ) : ℂ)) (Ś (è τ (1 / 2)) ξ) b
    have hzn : ∀ b, m b ≠ 0 := λ b ↦ by dsimp only [m]; rw [Ũ hτ w (1 / 2) ξ b]; exact Units.ne_zero _
    let e : Fin (9 + q) → ℂ := λ b ↦ Complex.log (m b / α)
    have A : ∀ b, m b = α * Complex.exp (e b) := λ b ↦ by rw [Complex.exp_log (div_ne_zero (hzn b) hα), mul_div_cancel₀ _ hα]
    have hcnz : ∀ b, (g (if e b ∈ L.lattice then 2 else 0)).1 (m b) ≠ 0 := λ b ↦ by
      rw [A b, D]; by_cases I : e b ∈ L.lattice
      · rw [if_pos I]; change (if e b ∈ L.lattice then -2 * deriv (ß τ) (e b) ^ 3 else _) ≠ 0; rw [if_pos I]
        exact mul_ne_zero (by norm_num) (pow_ne_zero 3 (ϔ hτ hτone I))
      · rw [if_neg I]; exact pow_ne_zero 3 (mt (Ĭ hτ hτone _).1 I)
    refine ⟨λ b ↦ if e b ∈ L.lattice then 2 else 0, hcnz, ?_, ?_⟩
    · intro E J heq
      have hmk : ∀ b, ∃ hv : (λ i ↦ (g i).1 (m b)) ≠ 0,
          ő (if e b ∈ L.lattice then 2 else 0) (ū (Õ (λ i ↦ (g i).1) (if e b ∈ L.lattice then 2 else 0) (m b))) =
          Projectivization.mk ℂ (λ i ↦ (g i).1 (m b)) hv := λ b ↦ by
        set c : Fin 3 := if e b ∈ L.lattice then 2 else 0
        have hc := hcnz b
        refine ⟨λ h ↦ hc (congrFun h c), ?_⟩
        rw [ő, Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 ((g c).1 (m b))⁻¹ (inv_ne_zero hc), funext λ i ↦ ?_⟩
        simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Units.val_mk0, Ŵ]
        by_cases hic : i = c
        · subst hic; rw [Fin.insertNth_apply_same, inv_mul_cancel₀ hc]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hic
          simp only [Fin.insertNth_apply_succAbove, ū, Õ]; fin_cases j <;> simp [div_eq_inv_mul]
      obtain ⟨_, H⟩ := hmk E; obtain ⟨_, h2⟩ := hmk J
      dsimp only at heq; rw [H, h2, Projectivization.mk_eq_mk_iff] at heq
      obtain ⟨o, hlam⟩ := heq
      have hU : ∀ i, Ņ hτ hτone i (e E) = (o : ℂ) * Ņ hτ hτone i (e J) := λ i ↦ by
        rw [← D i (e E), ← A E, ← D i (e J), ← A J]; exact (congrFun hlam i).symm
      have hdiff : e E - e J ∈ L.lattice := by
        by_cases ρ : e E ∈ L.lattice
        · have V : ß τ (e E) ^ 3 = 0 := by simp [(Ĭ hτ hτone _).2 ρ]
          have σ : ß τ (e J) ^ 3 = 0 := (mul_eq_zero.1 ((V.symm.trans (hU 0)).symm)).resolve_left o.ne_zero
          exact sub_mem ρ ((Ĭ hτ hτone _).1 (pow_eq_zero_iff (by norm_num : 3 ≠ 0) |>.1 σ))
        · have V : ß τ (e E) ^ 3 ≠ 0 := pow_ne_zero 3 (mt (Ĭ hτ hτone _).1 ρ)
          have σ : ß τ (e J) ^ 3 ≠ 0 := λ N ↦ V (by have := hU 0; change ß τ (e E) ^ 3 = (o : ℂ) * ß τ (e J) ^ 3 at this; rw [N, mul_zero] at this; exact this)
          have h2L : e J ∉ L.lattice := λ h ↦ σ (by simp [(Ĭ hτ hτone _).2 h])
          have e0 : ß τ (e E) ^ 3 = (o : ℂ) * ß τ (e J) ^ 3 := hU 0
          have e1 : ß τ (e E) ^ 3 * L.weierstrassP (e E) = (o : ℂ) * (ß τ (e J) ^ 3 * L.weierstrassP (e J)) := hU 1
          have e2 : ß τ (e E) ^ 3 * L.derivWeierstrassP (e E) = (o : ℂ) * (ß τ (e J) ^ 3 * L.derivWeierstrassP (e J)) := by
            have := hU 2; change (if e E ∈ L.lattice then _ else _) = (o : ℂ) * (if e J ∈ L.lattice then _ else _) at this
            rwa [if_neg ρ, if_neg h2L] at this
          exact ἂ hτ hτone ρ h2L
            (mul_left_cancel₀ (mul_ne_zero o.ne_zero σ) (by linear_combination e1 - L.weierstrassP (e E) * e0))
            (mul_left_cancel₀ (mul_ne_zero o.ne_zero σ) (by linear_combination e2 - L.derivWeierstrassP (e E) * e0))
      obtain ⟨k, hk⟩ := (Ϧ hτ hτone (e E - e J)).2 hdiff
      rw [Complex.exp_sub, div_eq_iff (Complex.exp_ne_zero _)] at hk
      exact (hinj (Quotient.sound ⟨k, by
        ext; simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Ĥ, Units.val_mk0]
        rw [← Ũ hτ w (1 / 2) ξ J, ← Ũ hτ w (1 / 2) ξ E]
        change O ^ k * m J = m E; rw [A E, A J, hk]; ring⟩)).symm
    · intro b; by_cases I : e b ∈ L.lattice
      · simp only [I, ↓reduceIte]
        have Y : Õ (λ i ↦ (g i).1) 2 (m b) = (0, 0) := by
          change ((g 0).1 (m b) / (g 2).1 (m b), (g 1).1 (m b) / (g 2).1 (m b)) = (0, 0)
          have N : (g 0).1 (m b) = 0 := by rw [A b, D]; simp [Ņ, (Ĭ hτ hτone _).2 I]
          have H : (g 1).1 (m b) = 0 := by rw [A b, D]; simp [Ņ, (Ĭ hτ hτone _).2 I]
          rw [N, H]; simp
        rw [Y]; intro N
        have U : Î (pderiv 0 (Í 2 l)) (0, 0) = 0 := by simpa [ó] using congrArg (λ f : Ï →L[ℂ] ℂ ↦ f (1, 0)) N
        have hC2 : Í 2 l = X 0 - 4 * X 1 ^ 3 + C L.g₂ * X 1 * X 0 ^ 2 + C L.g₃ * X 0 ^ 3 := by
          have ι : Fin.insertNth (α := λ _ : Fin 3 ↦ MvPolynomial (Fin 2) ℂ) 2 1 X 0 = X 0 := rfl
          have θ : Fin.insertNth (α := λ _ : Fin 3 ↦ MvPolynomial (Fin 2) ℂ) 2 1 X 1 = X 1 := rfl
          have ε : Fin.insertNth (α := λ _ : Fin 3 ↦ MvPolynomial (Fin 2) ℂ) 2 1 X 2 = 1 := rfl
          simp only [l, Í, map_add, map_sub, map_mul, map_pow, map_ofNat, eval₂Hom_X', eval₂Hom_C, ι, θ, ε]; ring
        have hpd : pderiv 0 (Í 2 l) = 1 + 2 * C L.g₂ * X 1 * X 0 + 3 * C L.g₃ * X 0 ^ 2 := by
          rw [hC2]; simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self,
            pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), pderiv_C, show (4 : MvPolynomial (Fin 2) ℂ) = C 4 from rfl]; ring
        rw [hpd] at U; simp [Î] at U
      · simp only [I, ↓reduceIte]
        have hθ : ß τ (e b) ^ 3 ≠ 0 := pow_ne_zero 3 (mt (Ĭ hτ hτone _).1 I)
        have Y : Õ (λ i ↦ (g i).1) 0 (m b) = (L.weierstrassP (e b), L.derivWeierstrassP (e b)) := by
          change ((g 1).1 (m b) / (g 0).1 (m b), (g 2).1 (m b) / (g 0).1 (m b)) = _
          have h2 : (g 2).1 (m b) = ß τ (e b) ^ 3 * L.derivWeierstrassP (e b) := by
            rw [A b, D]; change (if e b ∈ L.lattice then _ else _) = _; rw [if_neg I]
          have N : (g 0).1 (m b) = ß τ (e b) ^ 3 := by rw [A b, D]; rfl
          have H : (g 1).1 (m b) = ß τ (e b) ^ 3 * L.weierstrassP (e b) := by rw [A b, D]; rfl
          rw [N, H, h2, mul_div_cancel_left₀ _ hθ, mul_div_cancel_left₀ _ hθ]
        rw [Y]; intro N
        have U : Î (pderiv 0 (Í 0 l)) (L.weierstrassP (e b), L.derivWeierstrassP (e b)) = 0 := by
          simpa [ó] using congrArg (λ f : Ï →L[ℂ] ℂ ↦ f (1, 0)) N
        have V : Î (pderiv 1 (Í 0 l)) (L.weierstrassP (e b), L.derivWeierstrassP (e b)) = 0 := by
          simpa [ó] using congrArg (λ f : Ï →L[ℂ] ℂ ↦ f (0, 1)) N
        have hp0 : pderiv 0 (Í 0 l) = -(12 * X 0 ^ 2 - C L.g₂) := by
          rw [hC0]; simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self,
            pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), pderiv_C, show (4 : MvPolynomial (Fin 2) ℂ) = C 4 from rfl]
          rw [show (C (4 : ℂ) : MvPolynomial (Fin 2) ℂ) = 4 from rfl]; ring
        have hp1 : pderiv 1 (Í 0 l) = 2 * X 1 := by
          rw [hC0]; simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X_self,
            pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), pderiv_C, show (4 : MvPolynomial (Fin 2) ℂ) = C 4 from rfl]; ring
        rw [hp0] at U; rw [hp1] at V
        have hP' : L.derivWeierstrassP (e b) = 0 := by simpa [Î] using V
        obtain ⟨h12, h13, h23, hf, hdf⟩ := Ř hτ hτone
        have hrt : 4 * (L.weierstrassP (e b) - L.weierstrassP (L.ω₁ / 2)) *
            (L.weierstrassP (e b) - L.weierstrassP (L.ω₂ / 2)) *
            (L.weierstrassP (e b) - L.weierstrassP ((L.ω₁ + L.ω₂) / 2)) = 0 := by
          rw [← hf (L.weierstrassP (e b)), ← L.derivWeierstrassP_sq (e b) I, hP']; ring
        have F : 12 * L.weierstrassP (e b) ^ 2 - L.g₂ = 0 := by simp [Î] at U; linear_combination -U
        rw [hdf] at F
        simp only [mul_eq_zero, sub_eq_zero, show (4 : ℂ) ≠ 0 by norm_num, false_or] at hrt
        rcases hrt with (he | he) | he <;> (rw [he] at F; dsimp only [L] at F)
        · exact mul_ne_zero (show (4 : ℂ) ≠ 0 by norm_num) (mul_ne_zero (sub_ne_zero.2 h12) (sub_ne_zero.2 h13)) (by linear_combination F)
        · exact mul_ne_zero (show (4 : ℂ) ≠ 0 by norm_num) (mul_ne_zero (sub_ne_zero.2 h12.symm) (sub_ne_zero.2 h23)) (by linear_combination F)
        · exact mul_ne_zero (show (4 : ℂ) ≠ 0 by norm_num) (mul_ne_zero (sub_ne_zero.2 h13.symm) (sub_ne_zero.2 h23.symm)) (by linear_combination F)
end

lemma ἔ {q d m : ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hτone : τ < 1)
    (h : Ě (9 + q) d (λ _ ↦ m))
    (c : Fin 9 → ℝ) (a n : ℝ)
    (l : Pairwise (λ i j ↦ ∀ k : ℤ,
      ((τ ^ c i : ℝ) : ℂ) ≠ ((τ ^ c j : ℝ) : ℂ) * (τ : ℂ) ^ k))
    (ξ : Fin q → ℂ)
    (s : ∀ i, (ű hτ hτone c).val
      (è τ n * Complex.exp (ξ i)) ≠ 0)
    (C : Ò) (z : C.IsHomogeneous 3)
    (X : Fin 3 → Į (τ : ℂ) 3
      (è τ (((∑ i, c i) + a) / 3)))
    (g : Œ (λ i ↦ (X i).val) =
      Ī ({C} : Set _))
    (e : Fin (9 + q) → Fin 3)
    (w : ∀ b, (X (e b)).val
      (õ (λ i ↦ ((τ ^ c i : ℝ) : ℂ))
        (Ś (è τ n) ξ) b) ≠ 0)
    (p : ð (λ b ↦ ő (e b)
      (ū (Õ (λ i ↦ (X i).val) (e b)
        (õ (λ i ↦ ((τ ^ c i : ℝ) : ℂ))
          (Ś (è τ n) ξ) b)))))
    (f : ∀ b, ó (Í (e b) C)
      (Õ (λ i ↦ (X i).val) (e b)
        (õ (λ i ↦ ((τ ^ c i : ℝ) : ℂ))
          (Ś (è τ n) ξ) b)) ≠ 0) :
    ∃ F : Ϻ hτ hτone c a (d : ℤ) m, F ≠ 0 ∧
      ∀ i, HAOAL
        (λ x : ō ↦ Ų F (è τ n) x.1 x.2) (ξ i, 0) m := by
  have r : ‖(τ : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ] using hτone
  have o := Complex.ofReal_ne_zero.mpr hτ.ne'
  have t : ∀ i, ((τ ^ c i : ℝ) : ℂ) ≠ 0 :=
    λ i ↦ Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hτ (c i)).ne'
  have u := ἲ hτ hτone r o c t
  have v : ∀ i, (Ħ r o (λ i ↦ ((τ ^ c i : ℝ) : ℂ)) t).val
      ((Ś (è τ n) ξ) i).1 ≠ 0 := by
    simpa only [u, Ś] using s
  have y := Ϙ h r o
    (Ž hτ (((∑ i, c i) + a) / 3))
    (λ i ↦ ((τ ^ c i : ℝ) : ℂ)) t l
    (è τ n) (Ž hτ n) ξ v C z X g e w p f
  exact Eq.mp (congrArg (λ γ : ℂ =>
    ∃ F : ῦ (τ : ℂ) (è τ (((∑ i, c i) + a) / 3)) γ
      (d : ℤ) m (ű hτ hτone c).val, F ≠ 0 ∧
      ∀ i, HAOAL
        (λ x : ō ↦ Ų F (è τ n) x.1 x.2) (ξ i, 0) m)
    ((λ hτ ξ ↦ by
      rw [Finset.prod_neg]
      norm_num
      rw [è, Real.rpow_sum_of_pos hτ, Complex.ofReal_prod]) hτ c)) y
lemma ᾣ {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (b : Fin 9 → ℝ) (h : ð b)
    (e : ∀ i, 0 < b i ∧ b i < 1 / 2)
    (a : ℝ) (d m q : ℕ)
    (g : Ě (9 + q) d (λ _ ↦ m)) :
    ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧
      ∀ ξ : Fin q → ℂ, ð ξ → (∀ i, ξ i ∈ U) →
        ∃ F : Ϻ hτ hτone b a (d : ℤ) m, F ≠ 0 ∧
          ∀ i, HAOAL
            (λ x : ō ↦ Ų F (è τ (1 / 2)) x.1 x.2) (ξ i, 0) m := by
  obtain ⟨C, u, X, f, j⟩ :=
    ὥ hτ hτone b a
  obtain ⟨R, s, p⟩ := ὡ
    hτ hτone b h e
  refine ⟨Metric.ball 0 R, Metric.isOpen_ball, Metric.mem_ball_self s, ?_⟩
  intro ξ hξ hξU
  have k : ∀ i, ‖ξ i‖ < R := by aesop
  obtain ⟨o,t⟩ := p q ξ hξ k
  obtain ⟨n,r,l,c⟩ := j q ξ o
  apply ἔ hτ hτone g b a (1 / 2)
    (ᾡ hτ hτone b h e) ξ ?_
    C u X f n r l c
  intro i
  rw [ἕ]
  grind
lemma ᾢ {r d m : ℕ} (q : 9 ≤ r)
    (c : Ě r d (λ _ ↦ m))
    (n : ℕ) (b : Fin 9 → ℝ) (g : ð b)
    (e : ∀ i, 0 < b i ∧ b i < 1 / 2) (a : ℝ) :
    ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ),
      ∃ (hτ : 0 < τ) (hτone : τ < 1) (U : Set ℂ),
        IsOpen U ∧ (0 : ℂ) ∈ U ∧
        ∀ ξ : Fin (r - 9) → ℂ, ð ξ → (∀ i, ξ i ∈ U) →
          ∃ F : Ϻ hτ hτone b a ((n * d : ℕ) : ℤ) (n * m),
            F ≠ 0 ∧ ∀ i, HAOAL
              (λ x : ō ↦ Ų F (è τ (1 / 2)) x.1 x.2)
              (ξ i, 0) (n * m) := by
  have j : r = 9 + (r - 9) := by omega
  have f : Ě (9 + (r - 9)) (n * d) (λ _ ↦ n * m) := by
    have l : Ě r (n * d) (λ _ ↦ n * m) := by
      simpa only [Nat.mul_comm] using ᾆ c n
    exact Eq.mp (congrArg (λ R : ℕ =>
      Ě R (n * d) (λ _ ↦ n * m)) j) l
  have k : ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ), τ < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [æ, k] with τ hτ hτone
  obtain ⟨U,o,p,h⟩ := ᾣ hτ hτone b g e
    a (n * d) (n * m) (r - 9) f
  exact ⟨hτ,hτone,U,o,p,h⟩
lemma ᾱ {σ K : Type*} [ķ K] {p : σ → K} {m n : ℕ} {f g : ē σ K}
    (b : Ý p m f) (a : Ý p n g) :
    Ý p (m + n) (f * g) := by
  change f * g ∈ Ê p ^ (m + n)
  rw [Ń]
  exact Ideal.mul_mem_mul b a
lemma 𝓏 (c : Fin 3) (F G : Ò) :
    ľ c (F * G) = ľ c F * ľ c G := MvPolynomial.eval₂_mul _ _
lemma Ϥ (F : Ò)
    (p : ŵ) : ġ F p 0 := by
  intro c a
  aesop
lemma ϥ {F G : Ò}
    {p : ŵ} {m n : ℕ} (d : ġ F p m)
    (b : ġ G p n) : ġ (F * G) p (m + n) := by
  intro c a
  rw [𝓏]
  exact ᾱ (d c a) (b c a)
lemma 𝒬 {ι : Type*} (s : Finset ι)
    (F : ι → ϗ) (d : ι → ℕ)
    (a : ∀ i ∈ s, (F i).IsHomogeneous (d i))
    (b : ∀ i ∈ s, F i ≠ 0) :
    (∏ i ∈ s, F i) ≠ 0 ∧
      (∏ i ∈ s, F i).IsHomogeneous (∑ i ∈ s, d i) ∧
      (∏ i ∈ s, F i).totalDegree = ∑ i ∈ s, d i := by
  have c := Finset.prod_ne_zero_iff.2 b
  have e := MvPolynomial.IsHomogeneous.prod s F d a
  exact ⟨c, e, e.totalDegree c⟩
lemma 𝒟 {r d s : ℕ} (a : 0 < r) (b : 0 < d)
    (h : (d : ℝ) * į r ≤ s) : 0 < s := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast a
  have hd' : (0 : ℝ) < d := by exact_mod_cast b
  have hs' : (0 : ℝ) < s :=
    lt_of_lt_of_le (mul_pos hd' (Real.sqrt_pos.2 hr')) h
  aesop
lemma ῳ {r d s : ℕ} (a : 0 < s)
    (h : (d : ℝ) * į r ≤ s) :
    (r : ℝ) * d / s ≤ į r := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast a
  apply (div_le_iff₀ hs').2
  calc
    (r : ℝ) * d = į r * ((d : ℝ) * į r) := by
      calc
        (r : ℝ) * d = (d : ℝ) * (į r * į r) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg r)]
          exact mul_comm _ _
        _ = _ := by ac_rfl
    _ ≤ į r * s := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
lemma 𝒪 {r d s : ℕ} (b : 0 < r) (a : 0 < s) :
    ((r.factorial * d : ℕ) : ℝ) / (((r - 1).factorial * s : ℕ) : ℝ) =
      (r : ℝ) * d / s := by
  have c : ((r - 1).factorial : ℝ) ≠ 0 := by positivity
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast a.ne'
  rw [← Nat.mul_factorial_pred b.ne']
  grind
lemma 𝓊 {r d s : ℕ} (b : 0 < r) (c : 0 < d)
    (h : (d : ℝ) * į r ≤ s) :
    0 < r.factorial * d ∧ 0 < (r - 1).factorial * s ∧
      ((r.factorial * d : ℕ) : ℝ) / (((r - 1).factorial * s : ℕ) : ℝ) ≤
        į r := by
  have a := 𝒟 b c h
  refine ⟨Nat.mul_pos (Nat.factorial_pos _) c,
    Nat.mul_pos (Nat.factorial_pos _) a, ?_⟩
  rw [𝒪 b a]
  exact ῳ a h
lemma Ἐ (r d m : ℕ) (hr : ¬ IsSquare r) :
    (d : ℝ) / m ≠ į r := by
  intro heq
  apply hr
  apply Rat.isSquare_natCast_iff.1
  refine ⟨(d : ℚ) / m, ?_⟩
  apply Rat.cast_injective (α := ℝ)
  aesop
lemma Ἑ {r d m : ℕ} (a : ¬ IsSquare r)
    (h : (d : ℝ) / m ≤ į r) : (d : ℝ) / m < į r :=
  lt_of_le_of_ne h (Ἐ r d m a)
lemma Ὼ {α : Type*} [ŀ α] [ĝ α]
    (m : α → ℕ) (i j : α) :
    (∑ σ : ī α, m (σ i)) = ∑ σ : ī α, m (σ j) := by
  apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j))
  aesop
lemma ῖ {α : Type*} [ŀ α] [ĝ α]
    (m : α → ℕ) (i : α) :
    ę α * (∑ σ : ī α, m (σ i)) =
      (ę α).factorial * ∑ j, m j := by
  calc
    ę α * (∑ σ : ī α, m (σ i)) =
        ∑ j : α, ∑ σ : ī α, m (σ j) := by
      simp_rw [← Ὼ m i]
      simp
    _ = ∑ σ : ī α, ∑ j : α, m (σ j) := Finset.sum_comm
    _ = ∑ _σ : ī α, ∑ j : α, m j := by
      apply ă rfl
      intro σ _
      exact Equiv.sum_comp σ m
    _ = (ę α).factorial * ∑ j, m j := by
      simp [Fintype.card_perm]
lemma Ό {r : ℕ} (b : 0 < r)
    (m : Fin r → ℕ) (i : Fin r) :
    (∑ σ : ī (Fin r), m (σ i)) =
      (r - 1).factorial * ∑ j, m j := by
  apply Nat.eq_of_mul_eq_mul_left b
  have h := ῖ m i
  simp at h
  have a := Nat.factorial_succ (r - 1)
  grind
lemma Ἵ {ι : Type*} (s : Finset ι)
    (p : ŵ) (m : ι → ℕ) (F : ι → Ò)
    (h : ∀ i ∈ s, ġ (F i) p (m i)) :
    ġ (∏ i ∈ s, F i) p (∑ i ∈ s, m i) := by
  induction s using Finset.induction_on with
  | empty =>
      simpa using Ϥ (1 : Ò) p
  | @insert a s ha ih =>
      simp [Finset.sum_insert ha, Finset.prod_insert ha]
      exact ϥ (h a (Finset.mem_insert_self a s))
        (ih (λ i b ↦ h i (Finset.mem_insert_of_mem b)))
lemma ᾚ {r d : ℕ} {m : Fin r → ℕ}
    (h : Ě r d m) (σ : ī (Fin r)) :
    Ě r d (λ i ↦ m (σ i)) := by
  intro p
  obtain ⟨F, b, a, c⟩ := h
    ⟨λ j ↦ p.1 (σ.symm j), p.2.comp σ.symm.injective⟩
  grind
lemma Ῠ {r d : ℕ} (g : 0 < r)
    {m : Fin r → ℕ} (h : Ě r d m) :
    Ě r (r.factorial * d)
      (λ _ ↦ (r - 1).factorial * ∑ i, m i) := by
  intro p
  have b : ∀ σ : ī (Fin r),
      ∃ F : Ò,
        F ≠ 0 ∧ F.IsHomogeneous d ∧
          ∀ i, ġ F (p.1 i) (m (σ i)) :=
    λ σ ↦ ᾚ h σ p
  let F := λ σ ↦ Classical.choose (b σ)
  have c := λ σ ↦ (Ú (b σ)).1
  have a := λ σ ↦ (Ú (b σ)).2.1
  have j := λ σ ↦ (Ú (b σ)).2.2
  have e := 𝒬 Finset.univ F (λ _ ↦ d)
    (λ σ _ ↦ a σ) (λ σ _ ↦ c σ)
  refine ⟨∏ σ, F σ, e.1, ?_, ?_⟩
  · simpa [Fintype.card_perm] using e.2.1
  · intro i
    have f := Ἵ Finset.univ (p.1 i)
      (λ σ ↦ m (σ i)) F (λ σ _ ↦ j σ i)
    rw [Ό g m i] at f
    exact f
lemma 𝓉 {r d e : ℕ} {m : Fin r → ℕ} (a : d ≤ e)
    (h : Ě r d m) : Ě r e m := by
  intro p
  obtain ⟨F, b, f, c⟩ := h p
  let G : Ò := Č 0 ^ (e - d)
  have g : G.IsHomogeneous (e - d) := by
    simpa [G] using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 3)).pow (e-d)
  refine ⟨F * G, ğ b (Ğ _ (MvPolynomial.X_ne_zero _)), ?_, ?_⟩
  · simpa [ù a] using f.mul g
  · intro i
    simpa using ϥ (c i) (Ϥ G (p.1 i))
lemma ᾭ {r d : ℕ} (p : 10 ≤ r) (l : ¬ IsSquare r) (w : 0 < d) (m : Fin r → ℕ)
    (c : (d : ℝ)*į r ≤ ∑ i, (m i : ℝ)) (n : Ě r d m) :
    ∃ D M : ℕ, 0 < M ∧ 3 < (D : ℝ)/M ∧ (D : ℝ)/M < į r ∧ Ě r D (λ _ ↦ M) := by
  have b : 0 < r := by omega
  let D := r.factorial*d
  let M := (r-1).factorial * ∑ i, m i
  have e := 𝓊 b w (s := ∑ i, m i) (by simpa using c)
  have j : 0 < M := e.2.1
  have o : (D : ℝ)/M ≤ į r := e.2.2
  have u : Ě r D (λ _ ↦ M) := Ῠ b n
  have a := Ἑ l o
  by_cases f : 3 < (D : ℝ)/M
  · aesop
  · have hm' : (0:ℝ) < M := by exact_mod_cast j
    have t : D ≤ 3*M := by exact_mod_cast (div_le_iff₀ hm').1 (le_of_not_gt f)
    have k := ᾆ u 10
    have v : Ě r (30*M+1) (λ _ ↦ M*10) := 𝓉 (by omega) k
    have h := Real.sq_sqrt (Nat.cast_nonneg r)
    have hr' : (10:ℝ) ≤ r := by exact_mod_cast p
    have g : (31/10:ℝ) < į r := by nlinarith [Real.sqrt_nonneg (r:ℝ)]
    have q : (1:ℝ) ≤ M := by exact_mod_cast j
    refine ⟨30*M+1, M*10, by positivity, ?_, ?_, v⟩
    · apply (lt_div_iff₀ (by positivity)).2
      push_cast; linarith
    · apply (div_lt_iff₀ (by positivity)).2
      push_cast; nlinarith [mul_lt_mul_of_pos_right g hm']
section
open MvPolynomial
abbrev ô := MvPolynomial (Fin 2) ℂ
def ſ (p : Fin 2 → ℂ) : Ideal ô :=
  Ideal.span (Set.range (λ j : Fin 2 ↦ (MvPolynomial.X j : ô) - MvPolynomial.C (p j)))
lemma ë {R : Type*} [CommSemiring R] {F : Ò} {d : ℕ}
    (hF : F.IsHomogeneous d) (φ : ℂ →+* R) (a : R) (g : Fin 3 → R) :
    eval₂ φ (λ j ↦ a * g j) F = a ^ d * eval₂ φ g F := by
  rw [eval₂_eq', eval₂_eq', č]
  refine ă rfl λ b hb ↦ ?_
  have hd :=  by
    have := hF (mem_support_iff.1 hb)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (λ _ ↦ rfl), Fin.sum_univ_three] at this
    simpa using this
  simp [Fin.prod_univ_three, ł]
  rw [← hd, Ń, Ń]; ring

lemma ň (m : ℕ) (f : Ò) :
    Ý (0 : Fin 3 → ℂ) m f ↔ ∀ a : Fin 3 →₀ ℕ, a 0 + a 1 + a 2 < m → coeff a f = 0 := by
  constructor
  · intro hf
    induction m generalizing f with
    | zero => intro a ha; omega
    | succ m ih =>
      rw [Ý, Ļ] at hf
      refine Submodule.mul_induction_on hf (λ x hx y hy a ha ↦ ?_) (λ x y hx hy a ha ↦ by simp [hx a ha, hy a ha])
      have hy0 : coeff 0 y = 0 := by change eval 0 y = 0 at hy; rwa [eval_zero] at hy
      rw [coeff_mul]
      refine Finset.sum_eq_zero λ p hp ↦ ?_
      have hsum : p.1 + p.2 = a := by simpa using hp
      have h0 := congrArg (· 0) hsum; have h1 := congrArg (· 1) hsum; have h2 := congrArg (· 2) hsum
      simp at h0 h1 h2
      by_cases hp2 : p.2 = 0
      · rw [hp2, hy0, mul_zero]
      · have hp2_pos : 0 < p.2 0 + p.2 1 + p.2 2 := by
          by_contra hle
          exact hp2 (Finsupp.ext λ i ↦ by fin_cases i <;> dsimp <;> omega)
        rw [ih x hx p.1 (by omega), zero_mul]
  · intro h
    rw [Ý, f.as_sum]
    refine Ideal.sum_mem _ λ a ha ↦ ?_
    have hge : m ≤ a 0 + a 1 + a 2 := not_lt.1 λ hlt ↦ (mem_support_iff.1 ha) (h a hlt)
    have hmon : monomial a (coeff a f) = C (coeff a f) * (X 0 ^ a 0 * X 1 ^ a 1 * X 2 ^ a 2) := by
      simp [monomial_eq, Finsupp.prod_fintype _ _ (λ _ ↦ pow_zero _), Fin.prod_univ_three, ı]
    rw [hmon]
    have hx (i : Fin 3) : X i ∈ Ê (0 : Fin 3 → ℂ) := by simp [Ê]
    have hpow : X 0 ^ a 0 * X 1 ^ a 1 * X 2 ^ a 2 ∈ Ê (0 : Fin 3 → ℂ) ^ (a 0 + a 1 + a 2) := by
      rw [Ń, Ń]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (û (hx 0) _) (û (hx 1) _)) (û (hx 2) _)
    exact ö _ _ (Ideal.pow_le_pow_right hge hpow)

lemma ć (v : Fin 3 → ℂ) (m : ℕ) (f : Ò) :
    Ý v m f ↔ ∀ a : Fin 3 →₀ ℕ, a 0 + a 1 + a 2 < m → coeff a (â v f) = 0 := by
  rw [← ň]
  have hmap (w : Fin 3 → ℂ) : Ķ (â w) (Ê w) ≤ Ê 0 := by
    refine Ideal.map_le_iff_le_comap.2 λ g hg ↦ ?_
    change eval 0 (â w g) = 0
    have : (eval 0).comp (â w) = eval w := ringHom_ext (by simp [â]) (by simp [â])
    rw [← ñ, this]; exact hg
  have hinv (w : Fin 3 → ℂ) : Ķ (â (-w)) (Ê 0) ≤ Ê w := by
    refine Ideal.map_le_iff_le_comap.2 λ g hg ↦ ?_
    change eval w (â (-w) g) = 0
    have : (eval w).comp (â (-w)) = eval 0 := ringHom_ext (by simp [â]) (by simp [â])
    rw [← ñ, this]; exact hg
  have hcomp : (â (-v)).comp (â v) = RingHom.id _ := ringHom_ext (by simp [â]) (by simp [â])
  constructor
  · intro hf
    exact à (hmap v) m (by rw [← Ē]; exact á _ hf)
  · intro hf
    have h1 := à (hinv v) m (by rw [← Ē]; exact á _ hf)
    have h2 : â (-v) (â v f) = f := ø hcomp f
    unfold Ý; rwa [h2] at h1

lemma ŏ {F : Ò} {d : ℕ} (hF : F.IsHomogeneous d)
    (p : ŵ) (m : ℕ) (h : Ý p.rep m F) : ġ F p m := by
  intro c hc
  let φ : Ò →+* ē (ϳ c) ℂ :=
    eval₂Hom C (λ j ↦ if hj : j = c then C (p.rep c) else C (p.rep c) * X ⟨j, hj⟩)
  have hφ_id : Ķ φ (Ê p.rep) ≤ Ê (Ŭ c p) := by
    refine Ideal.map_le_iff_le_comap.2 λ g hg ↦ ?_
    change eval (Ŭ c p) (φ g) = 0
    have : (eval (Ŭ c p)).comp φ = eval p.rep := by
      refine ringHom_ext (by simp [φ]) (λ j ↦ ?_)
      by_cases hj : j = c
      · subst hj; simp [φ]
      · simp [φ, hj, Ŭ, mul_div_cancel₀ _ hc]
    rw [← ñ, this]; exact hg
  have hmem : φ F ∈ Ê (Ŭ c p) ^ m :=
    à hφ_id m (by rw [← Ē]; exact á _ h)
  have hhom : φ F = C (p.rep c ^ d) * ľ c F := by
    change eval₂ C _ F = _
    have h1 : (λ j : Fin 3 ↦ if hj : j = c then C (p.rep c) else C (p.rep c) * X (⟨j, hj⟩ : ϳ c)) =
        (λ j ↦ C (p.rep c) * (if hj : j = c then 1 else X (⟨j, hj⟩ : ϳ c))) := by
      funext j; split_ifs <;> simp
    rw [h1, ë hF, map_pow]; rfl
  rw [hhom] at hmem
  have h2 := ö _ (C ((p.rep c ^ d)⁻¹)) hmem
  rwa [← ı, ← map_mul, inv_mul_cancel₀ (Ğ d hc), map_one, one_mul] at h2

lemma ř (p : Fin 2 → ℂ) (m : ℕ) (F : ô) (h : F ∈ ſ p ^ m)
    (G : Ò) (hG : G.IsHomogeneous F.totalDegree) (he : Í 0 G = F) :
    Ý (λ j : Fin 3 ↦ if j = 0 then 1 else if j = 1 then p 0 else p 1) m G := by
  let v : Fin 3 → ℂ := λ j ↦ if j = 0 then 1 else if j = 1 then p 0 else p 1
  let ρ : Ò →+* Ò :=
    eval₂Hom C (λ j ↦ if j = 0 then X 0 + 1 else if j = 1 then (X 0 + 1) * (X 1 + C (p 0)) else (X 0 + 1) * (X 2 + C (p 1)))
  let σ : Ò →+* Ò :=
    eval₂Hom C (λ j ↦ if j = 0 then X 0 else if j = 1 then (X 0 + 1) * X 1 + C (p 0) * X 0 else (X 0 + 1) * X 2 + C (p 1) * X 0)
  have hρσ : ρ = σ.comp (â v) := by
    refine ringHom_ext (by simp [ρ, σ, â]) (λ j ↦ ?_)
    fin_cases j <;> simp [ρ, σ, â, v] <;> ring
  let ψ : ô →+* Ò := eval₂Hom C (λ j : Fin 2 ↦ X j.succ + C (p j))
  have hρG : ρ G = (X 0 + 1) ^ F.totalDegree * ψ F := by
    have h1 : (λ j : Fin 3 ↦ if j = 0 then (X 0 : Ò) + 1 else if j = 1 then (X 0 + 1) * (X 1 + C (p 0)) else (X 0 + 1) * (X 2 + C (p 1))) =
        (λ j ↦ (X 0 + 1) * Đ (α := λ _ ↦ Ò) 0 1 (λ k : Fin 2 ↦ X k.succ + C (p k)) j) := by
      funext j; refine Fin.cases (by simp [Đ]) (λ k ↦ ?_) j
      fin_cases k <;> simp [Đ]; exact Or.inl rfl
    change eval₂ C _ G = _
    rw [h1, ë hG]
    congr 1
    rw [← he, Í]; dsimp only [ψ]
    have hc : (eval₂Hom C (λ k : Fin 2 ↦ X k.succ + C (p k))).comp (eval₂Hom C (Đ (0 : Fin 3) 1 X)) =
        eval₂Hom C (Đ (α := λ _ ↦ Ò) (0 : Fin 3) 1 (λ k : Fin 2 ↦ X k.succ + C (p k))) := by
      refine ringHom_ext (by simp) (λ j ↦ Fin.cases (by simp) (λ k ↦ by simp) j)
    exact (ø hc G).symm
  have hψ_mem : ψ F ∈ Ê (0 : Fin 3 → ℂ) ^ m := by
    have hle : Ķ ψ (ſ p) ≤ Ê (0 : Fin 3 → ℂ) := by
      refine Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)
      rintro _ ⟨j, rfl⟩
      change eval 0 (ψ (X j - C (p j))) = 0
      simp [ψ]
    exact à hle m (by rw [← Ē]; exact á _ h)
  have hρ_mem : ρ G ∈ Ê (0 : Fin 3 → ℂ) ^ m := by
    rw [hρG]; exact ö _ _ hψ_mem
  let u : Ò := ∑ k ∈ ė m, (-X (0 : Fin 3)) ^ k
  let τ : Ò →+* Ò :=
    eval₂Hom C (λ j ↦ if j = 0 then X 0 else if j = 1 then u * (X 1 - C (p 0) * X 0) else u * (X 2 - C (p 1) * X 0))
  have hτ_id : Ķ τ (Ê (0 : Fin 3 → ℂ)) ≤ Ê (0 : Fin 3 → ℂ) := by
    refine Ideal.map_le_iff_le_comap.2 λ g hg ↦ ?_
    change eval 0 (τ g) = 0
    have : (eval 0).comp τ = eval 0 := by
      refine ringHom_ext (by simp [τ]) (λ j ↦ ?_)
      fin_cases j <;> simp [τ]
    rw [← ñ, this]; exact hg
  have hτ_mem : τ (σ (â v G)) ∈ Ê (0 : Fin 3 → ℂ) ^ m := by
    have h1 : σ (â v G) = ρ G := by rw [hρσ]; rfl
    rw [h1]
    exact à hτ_id m (by rw [← Ē]; exact á _ hρ_mem)
  have hu : (X (0 : Fin 3) + 1) * u - 1 = -(-X (0 : Fin 3)) ^ m := by
    have hgeom := mul_geom_sum (-X (0 : Fin 3) : Ò) m
    have : (X (0 : Fin 3) + 1) * u - 1 = -((-X 0 - 1) * u + 1) := by ring
    rw [this, hgeom]; ring
  have hdiff : ∀ f : Ò, τ (σ f) - f ∈ Ê (0 : Fin 3 → ℂ) ^ m := by
    intro f
    let q := ú (Ê (0 : Fin 3 → ℂ) ^ m)
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    change q.comp (τ.comp σ) f = q f
    have heq : q.comp (τ.comp σ) = q := by
      refine ringHom_ext (by simp [τ, σ]) (λ j ↦ ?_)
      rw [ñ, ñ, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      have hx0 : (-X (0 : Fin 3)) ^ m ∈ Ê (0 : Fin 3 → ℂ) ^ m :=
        û (by simp [Ê]) m
      fin_cases j
      · simp [τ, σ]
      · dsimp
        have h1 : τ (σ (X 1)) - X 1 = ((X 0 + 1) * u - 1) * (X 1 - C (p 0) * X 0) := by simp [τ, σ]; ring
        rw [h1, hu]; exact Ideal.mul_mem_right _ _ (Submodule.neg_mem _ hx0)
      · dsimp
        have h2 : τ (σ (X 2)) - X 2 = ((X 0 + 1) * u - 1) * (X 2 - C (p 1) * X 0) := by simp [τ, σ]; ring
        rw [h2, hu]; exact Ideal.mul_mem_right _ _ (Submodule.neg_mem _ hx0)
    exact ø heq f
  have htH_mem : â v G ∈ Ê (0 : Fin 3 → ℂ) ^ m := by
    have := Ideal.sub_mem _ hτ_mem (hdiff (â v G))
    simpa using this
  exact (ć v m G).2 ((ň m (â v G)).1 htH_mem)

lemma ì {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (M : Matrix I J ℂ) (hinj : Function.Injective M.mulVec) :
    ∃ s : J → I, (M.submatrix s id).det ≠ 0 := by
  have hspan : Submodule.span ℂ (Set.range (λ i : I ↦ M i)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    by_contra hv
    obtain ⟨f, hfv, hf0⟩ := Submodule.exists_le_ker_of_notMem hv
    let c : J → ℂ := λ j ↦ f (Pi.single j 1)
    have hmc : M.mulVec c = 0 := by
      funext i
      have hmi : M i ∈ LinearMap.ker f := hf0 (Submodule.subset_span ⟨i, rfl⟩)
      have hdecomp : M i = ∑ j : J, M i j • Pi.single j 1 := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [LinearMap.mem_ker, hdecomp, map_sum] at hmi
      simpa [Matrix.mulVec, dotProduct, map_smul, c] using hmi
    have hc0 : c = 0 := hinj (by rw [hmc, Matrix.mulVec_zero])
    have hvdecomp : v = ∑ j : J, v j • Pi.single j 1 := by ext j; simp [Finset.sum_apply, Pi.single_apply]
    apply hfv
    rw [hvdecomp, map_sum]
    simp [map_smul, show ∀ j, f (Pi.single j 1) = 0 from congrFun hc0]
  obtain ⟨S, hSsub, hSsp, hSli⟩ := exists_linearIndependent ℂ (Set.range (λ i : I ↦ M i))
  have hSfin : S.Finite := (Set.finite_range _).subset hSsub
  let _ : Fintype S := hSfin.fintype
  have hcard : Fintype.card S = Fintype.card J := by
    have h1 := finrank_span_eq_card hSli
    have hsp2 : Submodule.span ℂ (Set.range ((↑) : S → (J → ℂ))) = ⊤ := by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hSsp, hspan]
    rw [hsp2, finrank_top, Module.finrank_pi] at h1
    exact h1.symm
  let e : J ≃ S := Fintype.equivOfCardEq hcard.symm
  have hs_ex : ∀ j : J, ∃ i : I, M i = (e j).1 := λ j ↦ hSsub (e j).2
  choose s hs using hs_ex
  refine ⟨s, ?_⟩
  have hli_rows : LinearIndependent ℂ (λ j : J ↦ M (s j)) := by
    have h1 : LinearIndependent ℂ (λ j : J ↦ ((e j).1 : J → ℂ)) := hSli.comp e e.injective
    simpa [hs] using h1
  intro hdet
  have hdetT : (M.submatrix s id).transpose.det = 0 := by rwa [Matrix.det_transpose]
  obtain ⟨v, hv0, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetT
  apply hv0
  rw [Fintype.linearIndependent_iff] at hli_rows
  funext j
  apply hli_rows v
  funext k
  simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply, Finset.sum_apply, mul_comm] using congrFun hmv k

lemma Ū {σ : Type*} (P : ē σ ℂ) : Continuous (λ v : σ → ℂ ↦ eval v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using continuous_const
  | add f g hf hg => simp [eval_add]; exact hf.add hg
  | mul_X f i hf => simp; exact hf.mul (continuous_apply i)

lemma í {r : ℕ} (Q : ē (Fin r × Fin 3) ℂ) (v₀ : Fin r × Fin 3 → ℂ)
    (hv : ∀ v : Fin r × Fin 3 → ℂ, (∀ i, v (i, 0) ≠ 0) → eval v Q = 0) : eval v₀ Q = 0 := by
  let vn (n : ℕ) : Fin r × Fin 3 → ℂ := λ ij ↦ if ij.2 = 0 ∧ v₀ ij = 0 then ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) else v₀ ij
  have hvn0 (n : ℕ) (i : Fin r) : vn n (i, 0) ≠ 0 := by
    simp only [vn, true_and]; split_ifs with h
    · exact Complex.ofReal_ne_zero.2 (by positivity)
    · exact h
  have hlim : Tendsto vn atTop (𝓝 v₀) := by
    rw [tendsto_pi_nhds]; intro ij
    by_cases h : ij.2 = 0 ∧ v₀ ij = 0
    · simp only [vn, h, and_self, ite_true]
      have hc : Tendsto (λ n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [h.2] using hc
    · simp only [vn, h, ite_false]; exact tendsto_const_nhds
  have h1 : Tendsto (λ n : ℕ ↦ eval (vn n) Q) atTop (𝓝 (eval v₀ Q)) :=
    ((Ū Q).tendsto v₀).comp hlim
  have hzero (n : ℕ) : eval (vn n) Q = 0 := hv (vn n) (hvn0 n)
  exact (by simpa [hzero] using h1 : 0 = eval v₀ Q).symm

lemma ᾘ {r : ℕ} (d : ℕ) (m : Fin r → ℕ)
    (hn : ¬ ∃ q : MvPolynomial (Fin r × Fin 2) ℂ, q ≠ 0 ∧
      ∀ p : Fin r → Fin 2 → ℂ, Function.Injective p → ∀ F : ô, F ≠ 0 →
      F.totalDegree = d → (∀ i, F ∈ ſ (p i) ^ m i) →
      eval (λ ij ↦ p ij.1 ij.2) q = 0) : Ě r d m := by
  by_contra hU
  unfold Ě at hU
  push Not at hU
  obtain ⟨P₀, hP₀⟩ := hU
  let J := {β : Fin 3 →₀ ℕ // β 0 + β 1 + β 2 = d}
  let I := Σ i : Fin r, {α : Fin 3 →₀ ℕ // α 0 + α 1 + α 2 < m i}
  let Jfin : Fintype J := Fintype.ofInjective (λ β : J ↦ (λ k : Fin 3 ↦ (⟨β.1 k, by have := β.2; fin_cases k <;> dsimp <;> omega⟩ : Fin (d + 1))))
    (λ a b h ↦ Subtype.ext (Finsupp.ext λ k ↦ by simpa using congrArg Fin.val (congrFun h k)))
  let _ (i : Fin r) : Fintype {α : Fin 3 →₀ ℕ // α 0 + α 1 + α 2 < m i} := Fintype.ofInjective
    (λ α ↦ (λ k : Fin 3 ↦ (⟨α.1 k, by have := α.2; fin_cases k <;> dsimp <;> omega⟩ : Fin (m i))))
    (λ a b h ↦ Subtype.ext (Finsupp.ext λ k ↦ by simpa using congrArg Fin.val (congrFun h k)))
  let R := MvPolynomial (Fin r × Fin 3) ℂ
  let MP : Matrix I J R := λ ia β ↦
    (â (λ j : Fin 3 ↦ (X (ia.1, j) : R)) (monomial β.1 1 : MvPolynomial (Fin 3) R)).coeff ia.2.1
  let v₀ : Fin r × Fin 3 → ℂ := λ ij ↦ (P₀.1 ij.1).rep ij.2
  have hMP_eval (v : Fin r × Fin 3 → ℂ) (c : J → ℂ) (ia : I) :
      (MP.map (eval v)).mulVec c ia =
        coeff ia.2.1 (â (λ j ↦ v (ia.1, j)) (∑ β : J, monomial β.1 (c β))) := by
    simp [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, coeff_sum]
    refine Finset.sum_congr rfl λ β _ ↦ ?_
    have h1 : eval v (MP ia β) = coeff ia.2.1 (â (λ j ↦ v (ia.1, j)) (monomial β.1 1)) := by
      change eval v ((â (λ j : Fin 3 ↦ (X (ia.1, j) : R)) (monomial β.1 1)).coeff ia.2.1) = _
      rw [← coeff_map]
      congr 1
      have : (MvPolynomial.map (eval v)).comp (â (λ j : Fin 3 ↦ (X (ia.1, j) : R))) =
          (â (λ j ↦ v (ia.1, j))).comp (MvPolynomial.map (eval v)) :=
        ringHom_ext (by simp [â]) (λ j ↦ by simp [â])
      simpa [map_monomial] using RingHom.congr_fun this (monomial β.1 (1 : R))
    rw [h1]
    have h3 : monomial β.1 (c β) = C (c β) * monomial β.1 1 := by simp [C_mul_monomial]
    rw [h3, map_mul, â, eval₂Hom_C, coeff_C_mul, mul_comm]
  have hmon_hom (β : J) (a : ℂ) : (monomial β.1 a).IsHomogeneous d := λ α hα ↦ by
    rw [coeff_monomial] at hα
    split_ifs at hα with h
    · subst h
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (λ _ ↦ rfl), Fin.sum_univ_three]
      simpa using β.2
    · exact (hα rfl).elim
  have hinj : Function.Injective (MP.map (eval v₀)).mulVec := by
    have hlin : (MP.map (eval v₀)).mulVec = (MP.map (eval v₀)).mulVecLin := rfl
    rw [hlin, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    by_contra hc0
    let F : MvPolynomial (Fin 3) ℂ := ∑ β : J, monomial β.1 (c β)
    have hF0 : F ≠ 0 := by
      obtain ⟨β, hβ⟩ : ∃ β : J, c β ≠ 0 := by by_contra h; exact hc0 (funext λ β ↦ by push Not at h; exact h β)
      intro hFz
      have h1 := congrArg (coeff β.1) hFz
      rw [coeff_zero, coeff_sum, Finset.sum_eq_single β] at h1
      · simp at h1; exact hβ h1
      · intro x _ hx; simp [coeff_monomial, show x.1 ≠ β.1 from λ h ↦ hx (Subtype.ext h)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hFhom : F.IsHomogeneous d := IsHomogeneous.sum _ _ _ λ β _ ↦ hmon_hom β (c β)
    have hFmAL : ∀ i, ġ F (P₀.1 i) (m i) := λ i ↦ ŏ hFhom (P₀.1 i) (m i) <|
      (ć _ _ _).mpr λ α hα ↦ by
        have := congrFun hc ⟨i, ⟨α, hα⟩⟩
        simpa [hMP_eval v₀ c ⟨i, ⟨α, hα⟩⟩, F] using this
    obtain ⟨i, hi⟩ := hP₀ F hF0 hFhom
    exact hi (hFmAL i)
  obtain ⟨s, hs⟩ := ì (MP.map (eval v₀)) hinj
  let Q : R := (MP.submatrix s id).det
  have hmap_det (u : Fin r × Fin 3 → ℂ) : eval u Q = ((MP.map (eval u)).submatrix s id).det := by
    change eval u ((MP.submatrix s id).det) = _
    rw [RingHom.map_det]; congr 1
  have hQv0 : eval v₀ Q ≠ 0 := by rwa [hmap_det]
  have hMP_scale (a : Fin r → ℂ) (ha : ∀ i, a i ≠ 0) (v : Fin r × Fin 3 → ℂ) (ia : I) (β : J) :
      eval (λ ij ↦ a ij.1 * v ij) (MP ia β) =
        a ia.1 ^ (d - (ia.2.1 0 + ia.2.1 1 + ia.2.1 2)) * eval v (MP ia β) := by
    have hev (u : Fin r × Fin 3 → ℂ) : eval u (MP ia β) = coeff ia.2.1 (â (λ j ↦ u (ia.1, j)) (monomial β.1 1)) := by
      rw [← coeff_map]
      have : (MvPolynomial.map (eval u)).comp (â (λ j : Fin 3 ↦ (X (ia.1, j) : R))) =
          (â (λ j ↦ u (ia.1, j))).comp (MvPolynomial.map (eval u)) :=
        ringHom_ext (by simp [â]) (λ j ↦ by simp [â])
      simpa [MP, map_monomial] using congrArg (coeff ia.2.1) (RingHom.congr_fun this (monomial β.1 (1 : R)))
    rw [hev, hev]
    let sc : MvPolynomial (Fin 3) ℂ →+* MvPolynomial (Fin 3) ℂ := eval₂Hom C (λ j ↦ C (a ia.1) * X j)
    have hsc_coeff (g : MvPolynomial (Fin 3) ℂ) (α : Fin 3 →₀ ℕ) :
        coeff α (sc g) = a ia.1 ^ (α 0 + α 1 + α 2) * coeff α g := by
      induction g using MvPolynomial.induction_on' with
      | add p q hp hq => simp [hp, hq, mul_add]
      | monomial b r =>
        have hsc_m : sc (monomial b r) = monomial b (r * a ia.1 ^ (b 0 + b 1 + b 2)) := by
          simp [sc, monomial_eq, Finsupp.prod_fintype _ _ (λ _ ↦ pow_zero _), Fin.prod_univ_three, mul_pow, pow_add]; ring
        rw [hsc_m, coeff_monomial, coeff_monomial]
        split_ifs with h
        · subst h; ring
        · simp
    have hsc_eq : sc (â (λ j ↦ a ia.1 * v (ia.1, j)) (monomial β.1 1)) =
        C (a ia.1 ^ d) * â (λ j ↦ v (ia.1, j)) (monomial β.1 1) := by
      have hcomp : sc.comp (â (λ j ↦ a ia.1 * v (ia.1, j))) =
          eval₂Hom C (λ j ↦ C (a ia.1) * (X j + C (v (ia.1, j)))) := by
        refine ringHom_ext (by simp [sc, â]) (λ j ↦ by simp [sc, â]; ring)
      rw [← RingHom.comp_apply, hcomp]
      change eval₂ C (λ j ↦ C (a ia.1) * (X j + C (v (ia.1, j)))) (monomial β.1 1) =
        C (a ia.1 ^ d) * eval₂ C (λ j ↦ X j + C (v (ia.1, j))) (monomial β.1 1)
      rw [ë (hmon_hom β 1), map_pow]
    have hce := congrArg (coeff ia.2.1) hsc_eq
    rw [hsc_coeff, coeff_C_mul] at hce
    by_cases hle : ia.2.1 0 + ia.2.1 1 + ia.2.1 2 ≤ d
    · apply mul_left_cancel₀ (pow_ne_zero (ia.2.1 0 + ia.2.1 1 + ia.2.1 2) (ha ia.1))
      rw [hce, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
    · have hdeg (w : Fin 3 → ℂ) : (â w (monomial β.1 (1 : ℂ))).totalDegree ≤ d := by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (λ _ ↦ pow_zero _), map_mul, map_one, map_one, one_mul, map_prod]
        calc (∏ j : Fin 3, â w (X j ^ β.1 j)).totalDegree
            ≤ ∑ j : Fin 3, (â w (X j ^ β.1 j)).totalDegree := totalDegree_finsetProd _ _
          _ ≤ ∑ j : Fin 3, β.1 j := Finset.sum_le_sum λ j _ ↦ by
              rw [map_pow, â, eval₂Hom_X']
              calc ((X j + C (w j)) ^ β.1 j).totalDegree ≤ β.1 j * (X j + C (w j)).totalDegree := totalDegree_pow _ _
                _ ≤ β.1 j * 1 := Nat.mul_le_mul_left _ (by
                    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
                    · simp [totalDegree_X]
                    · simp [totalDegree_C])
                _ = β.1 j := mul_one _
          _ = d := by rw [Fin.sum_univ_three, β.2]
      have hz (w : Fin 3 → ℂ) : coeff ia.2.1 (â w (monomial β.1 (1 : ℂ))) = 0 := by
        by_contra hnz
        have hlt := le_totalDegree (mem_support_iff.mpr hnz)
        rw [Finsupp.sum_fintype _ _ (λ _ ↦ rfl), Fin.sum_univ_three] at hlt
        have := hdeg w; omega
      simp [hz]
  let affHom : R →+* MvPolynomial (Fin r × Fin 2) ℂ :=
    eval₂Hom C (λ ij ↦ if ij.2 = 0 then 1 else if ij.2 = 1 then X (ij.1, 0) else X (ij.1, 1))
  let q : MvPolynomial (Fin r × Fin 2) ℂ := affHom Q
  have hq_eval (p : Fin r → Fin 2 → ℂ) :
      eval (λ ij ↦ p ij.1 ij.2) q =
        eval (λ ij : Fin r × Fin 3 ↦ if ij.2 = 0 then 1 else if ij.2 = 1 then p ij.1 0 else p ij.1 1) Q := by
    have : (eval (λ ij : Fin r × Fin 2 ↦ p ij.1 ij.2)).comp affHom =
        eval (λ ij : Fin r × Fin 3 ↦ if ij.2 = 0 then 1 else if ij.2 = 1 then p ij.1 0 else p ij.1 1) := by
      refine ringHom_ext (by simp [affHom]) (λ ij ↦ ?_)
      rcases ij with ⟨i, j⟩; fin_cases j <;> simp [affHom]
    exact RingHom.congr_fun this Q
  have hq_nz : q ≠ 0 := by
    intro hq0
    apply hQv0
    refine í Q v₀ λ v hv0 ↦ ?_
    let p : Fin r → Fin 2 → ℂ := λ i j ↦ v (i, j.succ) / v (i, 0)
    let w : Fin r × Fin 3 → ℂ := λ ij ↦ if ij.2 = 0 then 1 else if ij.2 = 1 then p ij.1 0 else p ij.1 1
    have hvw : (λ ij ↦ v (ij.1, 0) * w ij) = v := by
      funext ⟨i, j⟩; fin_cases j <;> simp [w, p, mul_div_cancel₀ _ (hv0 i)]
    have hQw : eval w Q = 0 := by rw [← hq_eval p, hq0, map_zero]
    let f : J → ℂ := λ k ↦ v ((s k).1, 0) ^ (d - ((s k).2.1 0 + (s k).2.1 1 + (s k).2.1 2))
    have hmat : ((MP.map (eval v)).submatrix s id) =
        Matrix.diagonal f * ((MP.map (eval w)).submatrix s id) := by
      ext k l
      simp [Matrix.diagonal_mul, Matrix.submatrix_apply, Matrix.map_apply, id_eq, f]
      conv_lhs => rw [← hvw]
      exact hMP_scale (λ i ↦ v (i, 0)) hv0 w (s k) l
    rw [hmap_det v, hmat, Matrix.det_mul, Matrix.det_diagonal, ← hmap_det w, hQw, mul_zero]
  apply hn
  refine ⟨q, hq_nz, ?_⟩
  intro p _ F hF hdeg hm
  obtain ⟨G, hGhom, hGdch⟩ := ϋ F le_rfl
  have hGnz : G ≠ 0 := λ hz ↦ hF (by simpa [hz] using hGdch.symm)
  have hGdeg : G.IsHomogeneous d := by rwa [← hdeg]
  let c : J → ℂ := λ β ↦ coeff β.1 G
  have hGc : ∑ β : J, monomial β.1 (c β) = G := by
    ext α
    rw [coeff_sum]
    by_cases hα : α 0 + α 1 + α 2 = d
    · rw [Finset.sum_eq_single ⟨α, hα⟩]
      · simp [c]
      · intro β _ hne; simp [coeff_monomial, show β.1 ≠ α from λ h ↦ hne (Subtype.ext h)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hc0 : coeff α G = 0 := by
        by_contra hnz
        have := hGdeg hnz
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (λ _ ↦ rfl), Fin.sum_univ_three] at this
        simp at this; exact hα this
      rw [hc0]
      exact Finset.sum_eq_zero λ β _ ↦ by simp [coeff_monomial, show β.1 ≠ α from λ h ↦ hα (h ▸ β.2)]
  have hc_nz : c ≠ 0 := λ h ↦ hGnz (by rw [← hGc]; simp [h])
  let w : Fin r × Fin 3 → ℂ := λ ij ↦ if ij.2 = 0 then 1 else if ij.2 = 1 then p ij.1 0 else p ij.1 1
  have hker : ((MP.map (eval w)).submatrix s id).mulVec c = 0 := by
    funext k
    change (MP.map (eval w)).mulVec c (s k) = 0
    rw [hMP_eval w c (s k), hGc]
    have ho : Ý (λ j ↦ w ((s k).1, j)) (m (s k).1) G := by
      have := ř (p (s k).1) (m (s k).1) F (hm (s k).1) G hGhom hGdch
      simpa [w] using this
    exact (ć _ _ _).mp ho (s k).2.1 (s k).2.2
  rw [hq_eval p, hmap_det w]
  by_contra hdet
  have hinv := Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr hdet))
  exact hc_nz (hinv (by rwa [Matrix.mulVec_zero]))


set_option maxRecDepth 20000 in
set_option maxHeartbeats 2400000 in
theorem sol : ∀ (r : ℕ), 10 ≤ r → ¬ IsSquare r → ∀ (d : ℕ) (m : Fin r → ℕ), 0 < d → (d : ℝ)*Real.sqrt r ≤ ∑ i, (m i : ℝ) →
  ¬ (∃ q : MvPolynomial (Fin r × Fin 2) ℂ, q ≠ 0 ∧ ∀ p : Fin r → Fin 2 → ℂ, Function.Injective p → ∀ F : MvPolynomial (Fin 2) ℂ, F ≠ 0 → F.totalDegree = d → (∀ i, F ∈ (Ideal.span (Set.range (λ j : Fin 2 ↦ (MvPolynomial.X j : MvPolynomial (Fin 2) ℂ) - MvPolynomial.C (p i j))))^m i) → MvPolynomial.eval (λ ij ↦ p ij.1 ij.2) q = 0) →
  ∃ D M : ℕ, 0 < M ∧ 3 < (D : ℝ)/M ∧ (D : ℝ)/M < Real.sqrt r ∧ ∀ (n : ℕ) (x : Fin 9 → ℝ), Function.Injective x → (∀ i, 0 < x i ∧ x i < 1/2) →
    ∀ᶠ t : ℝ in 𝓝[>] 0, let T := (t : ℂ); let e := λ s : ℝ ↦ ((t ^ s : ℝ) : ℂ);
    let d := ((n*D : ℕ) : ℤ); let m := ((n*M : ℕ) : ℤ); let s := ∑ i, x i;
    let L := e ((s+3*(Real.sqrt r-3))/3); let A := λ (b : ℤ) (c : ℂ) (f : ℂ → ℂ) ↦ f 0 = 0 ∧ (∀ z ≠ 0, DifferentiableAt ℂ f z) ∧ ∀ z ≠ 0, f (T*z) = c*z^(-b)*f z;
    let θ := λ z : ℂ ↦ ∏' k : ℕ, (1-T^k*z);
    let P := λ z : ℂ ↦ if z = 0 then 0 else ∏ i, (θ (z/e (x i))*θ (T*(z/e (x i))⁻¹));
    0 < t ∧ t < 1 ∧ ∃ U : Set ℂ, IsOpen U ∧ 0 ∈ U ∧ ∀ p : Fin (r-9) → ℂ,
      Function.Injective p → (∀ i, p i ∈ U) → ∃ F : Polynomial (ℂ → ℂ), F ≠ 0 ∧
      (∀ j > (d/3).toNat, F.coeff j = 0) ∧ (∀ j : ℕ, if (j : ℤ) ≤ m then
        A (3*(d-3*m)) (L^(d-3*m)*(L^3/(-e s))^(m-j)) (F.coeff j) else
        ∃ f, A (3*(d-3*j)) (L^(d-3*j)) f ∧ (λ z ↦ P z ^ ((j : ℤ)-m).toNat * f z) = F.coeff j) ∧
      ∀ i, ∃ S : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ,
        HasFPowerSeriesAt (λ z ↦ F.sum λ j f ↦ f (e (1/2)*Complex.exp z.1)*(Complex.exp z.2)^j) S (p i,0) ∧ ∀ k < n*M, S k = 0 := by
  intro r hr hs d m hd hb hn
  obtain ⟨D, M, hm, hl, hu, u⟩ := ᾭ hr hs hd m hb
    (ᾘ d m hn)
  refine ⟨D, M, hm, hl, hu, ?_⟩
  intro n x hx hbx
  apply (ᾢ (by omega) u n x hx hbx (3*(Real.sqrt r-3))).mono
  rintro t ⟨ht,ht1,U,hU,h0,h⟩
  refine ⟨ht,ht1,U,hU,h0,?_⟩
  intro p hp hpu
  obtain ⟨F,hF,hv⟩ := h p hp hpu
  refine ⟨F.val, λ hz ↦ hF (Subtype.ext hz), F.property.1, ?_, hv⟩
  intro j
  have hc := F.property.2 j
  unfold ᾄ at hc
  split <;> rename_i hj
  · rw [if_pos hj] at hc; exact hc
  · rw [if_neg hj] at hc; exact hc
end
end OMA_NAGATA_H1
end

theorem OMA.solution : OMA.R_wp_nagata_s_conjecture_on_curves_R1_H3_R1.H1 :=
  OMA_NAGATA_H1.sol
