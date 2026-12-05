import FormalConjectures.ErdosProblems.«976»
import Mathlib

/-!
# Erdős Problem 976, variant of Erdős (1952): `F_f(n) ≫ n (log n)^{c log log log n}`

Complete proof of P. Erdős, *On the greatest prime factor of `∏_{k=1}^x f(k)`*,
J. London Math. Soc. 27 (1952), 379–384.

Reuses the verified `Growth976`, `Split976`, `Kummer975`, `Field975`, `Companion975`,
`Charge976`, `Box975`, `ShortRep976`, `Occupancy976`, `RootsEuler975`, `Budget976`,
`Average976`, `Weighted976`, `Scalar976`, `Sharp976`, and `Small976` infrastructure from
the merged `Erdos976.erdos_976.variants.tenenbaum.R1.{H1,H3}` proofs, and proves:
1. The sharp root-weighted Mertens lower bound `log N - C ≤ ∑_{p ≤ N} ρ_f(p) log p / p`
   via box-averaging of the norm form of `ℤ[θ]` over `[1, t]^d` and a uniform ideal-lattice
   shaved upper bound.
2. Erdős (1952) Lemmas 1–5 (semiprime divisor hit count, prime-avoidance count, smooth-part
   lower bounds, and final contradiction against Lemma 6 `Small976.of_mertens`).
-/

section
/- The next four polynomial growth and factorial lemmas are from Lane C's
merged Nagell–Ricci proof, contributed by @koolkao to open-math-agents.
The aggregate estimate below is the same elementary factorial comparison. -/
namespace OMA.Growth976
open Finset Real Polynomial Filter
theorem eval_ne_zero {f : ℤ[X]} (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (k : ℤ) :
    f.eval k ≠ 0 := by
  intro h
  have hdvd : X - C k ∣ f := dvd_iff_isRoot.mpr h
  obtain ⟨g, hg⟩ := hdvd
  rcases hf.isUnit_or_isUnit hg with hu | hu
  · have := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_sub_C] at this; exact one_ne_zero this
  · have h0 : g ≠ 0 := by rintro rfl; simp at hg; exact hf.ne_zero hg
    have := natDegree_eq_zero_of_isUnit hu
    have h2 := congrArg natDegree hg
    rw [natDegree_mul (X_sub_C_ne_zero k) h0, natDegree_X_sub_C, this] at h2
    omega

/-- `|f(k)| ≤ S k^d` for `k ≥ 1`. -/
theorem natAbs_eval_le (f : ℤ[X]) : ∃ S : ℕ, 1 ≤ S ∧ ∀ k : ℕ, 1 ≤ k →
    (f.eval ((k : ℕ) : ℤ)).natAbs ≤ S * k ^ f.natDegree := by
  refine ⟨∑ i ∈ range (f.natDegree + 1), (f.coeff i).natAbs + 1, by omega, fun k hk ↦ ?_⟩
  have h1 : (f.eval ((k : ℕ) : ℤ)).natAbs ≤ ∑ i ∈ range (f.natDegree + 1), (f.coeff i).natAbs * k ^ i := by
    rw [eval_eq_sum_range]
    refine (Int.natAbs_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  refine h1.trans ?_
  calc ∑ i ∈ range (f.natDegree + 1), (f.coeff i).natAbs * k ^ i
      ≤ ∑ i ∈ range (f.natDegree + 1), (f.coeff i).natAbs * k ^ f.natDegree :=
        Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    _ = (∑ i ∈ range (f.natDegree + 1), (f.coeff i).natAbs) * k ^ f.natDegree := by
        rw [Finset.sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- `d log k - C ≤ log |f(k)|` for all `k ≥ 1`. -/
theorem log_abs_eval_ge {f : ℤ[X]} (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → f.natDegree * Real.log k - C ≤ Real.log |((f.eval ((k : ℕ) : ℤ) : ℤ) : ℝ)| := by
  set fR := f.map (Int.castRingHom ℝ)
  have hlead : fR.leadingCoeff = f.leadingCoeff := by
    rw [leadingCoeff_map_of_injective (RingHom.injective_int _)]; rfl
  have hdeg : fR.natDegree = f.natDegree := natDegree_map_eq_of_injective (RingHom.injective_int _) _
  have ha : (f.leadingCoeff : ℝ) ≠ 0 := by
    exact_mod_cast leadingCoeff_ne_zero.mpr hf.ne_zero
  have hequiv := Polynomial.isEquivalent_atTop_lead fR
  rw [hlead, hdeg] at hequiv
  have hz : ∀ᶠ x : ℝ in atTop, (f.leadingCoeff : ℝ) * x ^ f.natDegree ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact mul_ne_zero ha (pow_ne_zero _ hx.ne')
  have htend := (Asymptotics.isEquivalent_iff_tendsto_one hz).mp hequiv
  have hev : ∀ᶠ x : ℝ in atTop, 1 / 2 ≤ fR.eval x / (f.leadingCoeff * x ^ f.natDegree) := by
    have := htend.eventually (Ici_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
    filter_upwards [this] with x hx
    simpa using hx
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  set k0 := ⌈x0⌉₊
  have hla : 1 ≤ |(f.leadingCoeff : ℝ)| := by
    have : (1 : ℝ) ≤ |f.leadingCoeff| := by exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hf.ne_zero)
    simpa using this
  refine ⟨f.natDegree * Real.log (k0 + 1) + Real.log 2, fun k hk ↦ ?_⟩
  have hfk : (1 : ℝ) ≤ |((f.eval ((k : ℕ) : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (eval_ne_zero hf hd (k : ℤ))
  have hlogf : 0 ≤ Real.log |((f.eval ((k : ℕ) : ℤ) : ℤ) : ℝ)| := Real.log_nonneg hfk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  by_cases hkk : (k : ℝ) < x0
  · have : Real.log k ≤ Real.log (k0 + 1) := by
      apply Real.log_le_log (by linarith)
      have := Nat.le_ceil x0; linarith
    have hd0 : (0 : ℝ) ≤ f.natDegree := by positivity
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num), mul_le_mul_of_nonneg_left this hd0]
  · push Not at hkk
    obtain ⟨h1, -⟩ := hx0 k hkk
    have hpos : 0 < (k : ℝ) ^ f.natDegree := by positivity
    have heval : fR.eval (k : ℝ) = ((f.eval ((k : ℕ) : ℤ) : ℤ) : ℝ) := by
      simp [fR, eval_map]
    rw [heval] at h1
    have h2 : |(f.leadingCoeff : ℝ)| * (k : ℝ) ^ f.natDegree / 2 ≤ |((f.eval ((k : ℕ) : ℤ) : ℤ) : ℝ)| := by
      set F := ((f.eval ((k : ℕ) : ℤ) : ℤ) : ℝ)
      set A := (f.leadingCoeff : ℝ) * (k : ℝ) ^ f.natDegree
      have hA : A ≠ 0 := mul_ne_zero ha hpos.ne'
      have e1 : |F| = |F / A| * |A| := by
        rw [abs_div, div_mul_cancel₀ _ (abs_ne_zero.mpr hA)]
      have e2 : 1 / 2 ≤ |F / A| := le_trans h1 (le_abs_self _)
      have e3 : |A| = |(f.leadingCoeff : ℝ)| * (k : ℝ) ^ f.natDegree := by
        rw [abs_mul, abs_of_pos hpos]
      rw [e1, ← e3]
      nlinarith [abs_nonneg A]
    have h4 : (k : ℝ) ^ f.natDegree / 2 ≤ |((f.eval ((k : ℕ) : ℤ) : ℤ) : ℝ)| := by
      refine le_trans ?_ h2
      apply div_le_div_of_nonneg_right _ (by norm_num)
      nlinarith
    have h5 := Real.log_le_log (by positivity) h4
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at h5
    have : 0 ≤ f.natDegree * Real.log (k0 + 1) := by
      have : (0 : ℝ) ≤ Real.log (k0 + 1) := Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) k0; linarith)
      positivity
    linarith

theorem log_factorial_ge (n : ℕ) : n * Real.log n - n ≤ Real.log (n.factorial) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hf] at h
  have := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp] at this
  linarith


theorem total {f : Polynomial ℤ} (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    ∃ D : ℝ, ∀ n : ℕ, (f.natDegree:ℝ)*n*log n-D*n ≤
      ∑ k ∈ Icc 1 n, log ((f.eval (k:ℤ)).natAbs : ℝ) := by
  obtain ⟨C,hC⟩ := log_abs_eval_ge hf hd
  refine ⟨f.natDegree+C, fun n => ?_⟩
  have cmp := sum_le_sum (s:=Icc 1 n) (fun k hk => hC k (mem_Icc.mp hk).1)
  have fac : ∑ k ∈ Icc 1 n, log (k:ℝ) = log n.factorial := by
    have iset : Icc 1 n = Ico 1 (n+1) := by ext; simp only [mem_Icc,mem_Ico]; omega
    rw [←Real.log_prod (fun k hk => by have := (mem_Icc.mp hk).1; positivity),
      ←Nat.cast_prod,iset,Finset.prod_Ico_id_eq_factorial]
  rw [sum_sub_distrib, ←Finset.mul_sum,fac] at cmp
  simp only [sum_const, Nat.card_Icc, Nat.add_one_sub_one, nsmul_eq_mul] at cmp
  have e : ∀ k : ℕ, (((f.eval (k:ℤ)).natAbs:ℕ):ℝ) = |((f.eval (k:ℤ):ℤ):ℝ)| := by
    intro k
    rw [←Int.cast_abs, ←Int.natCast_natAbs,Int.cast_natCast]
  simp_rw [e]
  nlinarith [mul_le_mul_of_nonneg_left (log_factorial_ge n) (Nat.cast_nonneg (α:=ℝ) f.natDegree)]
end OMA.Growth976
end

section
/- Large prime factors of a polynomial value. A divisor in the upper half
of [1,n] takes the place of one of the large prime factors, including multiplicity. -/
namespace OMA.Split976
open Nat

def big (B m : ℕ) : List ℕ := m.primeFactorsList.filter (B < ·)
def small (B m : ℕ) : ℕ := (m.primeFactorsList.filter (· ≤ B)).prod

theorem split (B m : ℕ) (hm : m ≠ 0) : small B m * (big B m).prod = m := by
  unfold small big
  conv_rhs => rw [← Nat.prod_primeFactorsList hm]
  generalize m.primeFactorsList = l
  change (l.filter (· ≤ B)).prod * (l.filter (B < ·)).prod = l.prod
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : a ≤ B
    · simp [h,not_lt.mpr h,mul_assoc,ih]
    · simpa [h,Nat.lt_of_not_ge h,List.filter_cons,mul_left_comm,mul_assoc] using
        congrArg (a * ·) ih

theorem small_pos (B m : ℕ) (hm : 0 < m) : 0 < small B m :=
  Nat.pos_of_ne_zero fun h => by have := split B m hm.ne'; rw [h,zero_mul] at this; omega

theorem divisor_small {B m t : ℕ} (hm : 0 < m) (ht : t ∣ m) (hle : t ≤ B) :
    t ∣ small B m := by
  obtain ⟨q,rfl⟩ := ht
  have ht0 : 0 < t := Nat.pos_of_mul_pos_right hm
  have hq : 0 < q := Nat.pos_of_mul_pos_left hm
  have e := ((Nat.perm_primeFactorsList_mul ht0.ne' hq.ne').filter
    (fun x => decide (x ≤ B))).prod_eq
  have hfilter : t.primeFactorsList.filter (· ≤ B) = t.primeFactorsList := by
    refine List.filter_eq_self.mpr fun p hp => ?_
    exact decide_eq_true <| (Nat.le_of_dvd ht0 (Nat.dvd_of_mem_primeFactorsList hp)).trans hle
  simpa only [small,List.filter_append,List.prod_append,hfilter,Nat.prod_primeFactorsList ht0.ne'] using
    (show t ∣ ((t*q).primeFactorsList.filter (· ≤ B)).prod from by
      rw [e,List.filter_append,List.prod_append,hfilter,Nat.prod_primeFactorsList ht0.ne']
      exact dvd_mul_right ..)

theorem large_count {S n d m : ℕ} (hS : 1 ≤ S) (hn : 1 ≤ n) (hd : 2 ≤ d)
    (hm : 0 < m) (hu : m ≤ S*n^d) :
    (big (2*S*n) m).length ≤ d-1 ∧
    (∀ t : ℕ, n/2 < t → t ≤ n → t ∣ m → (big (2*S*n) m).length ≤ d-2) := by
  let B := 2*S*n
  let l := big B m
  have hB : 1 ≤ B := by dsimp [B]; nlinarith
  have hl : B^l.length ≤ l.prod := by
    apply List.pow_card_le_prod
    intro p hp
    exact le_of_lt (of_decide_eq_true (List.mem_filter.mp hp).2)
  have hs : small B m * l.prod = m := split B m hm.ne'
  have hsmall := small_pos B m hm
  have upper (j : ℕ) (hj : j ≤ l.length) :
      small B m * ((2*S)^j * n^j) ≤ S*n^d := by
    rw [← mul_pow]
    exact (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hB hj).trans hl)).trans (hs.le.trans hu)
  constructor
  · by_contra! h
    have E := upper d (by change _ ≤ (big (2*S*n) m).length; omega)
    have s : 2*S ≤ (2*S)^d := by
      simpa using Nat.pow_le_pow_right (show 1 ≤ 2*S by omega) (show 1 ≤ d by omega)
    have w : S < small B m * (2*S)^d := by
      have z := Nat.mul_le_mul_right ((2*S)^d) hsmall
      simp only [Nat.succ_eq_add_one,zero_add,one_mul] at z
      omega
    have v := Nat.mul_lt_mul_of_pos_right w (show 0 < n^d by positivity)
    nlinarith only [v,E]
  · intro t ht htn htm
    have hnb : n ≤ B := by dsimp [B]; nlinarith
    have hts := Nat.le_of_dvd hsmall (divisor_small hm htm (htn.trans hnb))
    by_contra! h
    have E := upper (d-1) (by change _ ≤ (big (2*S*n) m).length; omega)
    have s : 2*S ≤ (2*S)^(d-1) := by
      simpa using Nat.pow_le_pow_right (show 1 ≤ 2*S by omega) (show 1 ≤ d-1 by omega)
    have w : S*n < small B m * (2*S)^(d-1) := by
      have h2 : n < 2*t := by omega
      nlinarith [Nat.mul_lt_mul_of_pos_left h2 (by omega : 0 < S),
        Nat.mul_le_mul hts s]
    have v := Nat.mul_lt_mul_of_pos_right w (show 0 < n^(d-1) by positivity)
    rw [show n^d = n^(d-1)*n by rw [←pow_succ]; congr 1; omega] at E
    nlinarith only [v,E]

end OMA.Split976
end

section
namespace OMA.Kummer975

open Polynomial NumberField Ideal
open scoped NumberField

private noncomputable def linearFactorEquiv {F : Type*} [Field F] [DecidableEq F] (g : F[X]) (hg : g ≠ 0) :
    {r : F // g.IsRoot r} ≃
      {Q : (UniqueFactorizationMonoid.normalizedFactors g).toFinset // Q.val.natDegree = 1} where
  toFun r := ⟨⟨X - C r.val, by
    rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hg]
    exact ⟨irreducible_X_sub_C _, monic_X_sub_C _, dvd_iff_isRoot.mpr r.property⟩⟩,
      natDegree_X_sub_C _⟩
  invFun Q := ⟨-Q.val.val.coeff 0, by
    obtain ⟨_, hm, hd⟩ := (Polynomial.mem_normalizedFactors_iff hg).mp
      (Multiset.mem_toFinset.mp Q.val.property)
    have e := eq_X_add_C_of_degree_eq_one
      ((degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 1)).mpr Q.property)
    apply dvd_iff_isRoot.mp
    convert! hd using 1
    simp [hm.leadingCoeff] at e
    simpa using e.symm⟩
  left_inv r := by ext; simp
  right_inv Q := by
    apply Subtype.ext
    apply Subtype.ext
    obtain ⟨_, hm, _⟩ := (Polynomial.mem_normalizedFactors_iff hg).mp
      (Multiset.mem_toFinset.mp Q.val.property)
    simpa [hm.leadingCoeff] using (eq_X_add_C_of_degree_eq_one
      ((degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 1)).mpr Q.property)).symm

private def primesEquiv {K : Type*} [Field K] [NumberField K] (p : ℕ) (hp : p.Prime) :
    {P : Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 K) // P.val.inertiaDeg ℤ = 1} ≃
      {P : Ideal (𝓞 K) // P.absNorm = p} where
  toFun P := ⟨P.val.val, by
    have : P.val.val.IsPrime := P.val.property.1
    have : P.val.val.LiesOver (Ideal.span {(p : ℤ)}) := P.val.property.2
    simpa [P.property] using (Ideal.natAbs_pow_inertiaDeg (p : ℤ) P.val.val).symm⟩
  invFun P := by
    have hprime : P.val.absNorm.Prime := P.property.symm ▸ hp
    have : P.val.IsPrime := Ideal.isPrime_of_irreducible_absNorm hprime
    have : P.val.LiesOver (Ideal.span {(p : ℤ)}) :=
      ⟨by simpa only [P.property] using Ideal.span_singleton_absNorm hprime⟩
    refine ⟨⟨P.val, inferInstance, inferInstance⟩, ?_⟩
    apply (Nat.pow_right_injective hp.one_lt)
    simpa [P.property] using Ideal.natAbs_pow_inertiaDeg (p : ℤ) P.val
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def rootIdealEquiv {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K)
    (p : ℕ) [hp : Fact p.Prime] (good : ¬ p ∣ RingOfIntegers.exponent θ) :
    {r : ZMod p // ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))).IsRoot r} ≃
      {P : Ideal (𝓞 K) // P.absNorm = p} := by
  classical
  let e := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod good
  apply (linearFactorEquiv _ (Polynomial.map_monic_ne_zero (minpoly.monic θ.isIntegral))).trans
  apply Equiv.trans _ (primesEquiv p hp.out)
  refine Equiv.subtypeEquiv e.symm (fun Q => ?_)
  rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' good Q.property]

open Filter
open scoped Topology

/-- Landau's ideal-count asymptotic, with the count grouped by its positive norm.
The reindexing follows Mathlib's proof of the Dirichlet class number formula. -/
lemma coefficient_mean (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N,
      (Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} : ℝ)) / N)
      atTop (𝓝 (NumberField.dedekindZeta_residue K)) := by
  refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp
    tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr
  rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // I.absNorm = 0} by simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

end OMA.Kummer975
end

section
namespace OMA.Field975

open Polynomial NumberField
open scoped NumberField

/-- Changing variables by a unit identifies the integral normalization over the rationals. -/
theorem irreducible_normalization (f : ℤ[X]) (hf : Irreducible f) (hd : 0 < f.natDegree) :
    Irreducible (f.integralNormalization.map (Int.castRingHom ℚ)) := by
  let a : ℚ := f.leadingCoeff
  have ha : a ≠ 0 := by dsimp [a]; exact_mod_cast leadingCoeff_ne_zero.mpr hf.ne_zero
  let : Invertible a := invertibleOfNonzero ha
  let e := Polynomial.algEquivCMulXAddC a 0
  apply (MulEquiv.irreducible_iff e).mp
  have he : e (f.integralNormalization.map (Int.castRingHom ℚ)) =
      C (a ^ (f.natDegree - 1)) * f.map (Int.castRingHom ℚ) := by
    simp only [e, algEquivCMulXAddC_apply, map_zero, add_zero, ← comp_eq_aeval]
    ext j
    simp only [comp_C_mul_X_coeff, coeff_map, coeff_C_mul, Int.coe_castRingHom, a]
    rw [mul_comm ((f.leadingCoeff : ℚ) ^ _) _]
    exact_mod_cast f.integralNormalization_coeff_mul_leadingCoeff_pow j hd
  rw [he]
  apply (irreducible_isUnit_mul ((isUnit_iff_ne_zero.mpr (pow_ne_zero _ ha)).map C)).mpr
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hf.isPrimitive hd.ne')).mp hf

noncomputable def scaledRoots (f : ℤ[X]) (hd : 0 < f.natDegree) (p : ℕ) [Fact p.Prime]
    (good : (f.leadingCoeff : ZMod p) ≠ 0) :
    {r : ZMod p // (f.map (Int.castRingHom (ZMod p))).IsRoot r} ≃
      {r : ZMod p // (f.integralNormalization.map (Int.castRingHom (ZMod p))).IsRoot r} := by
  apply Equiv.subtypeEquiv (Equiv.mulLeft₀ (f.leadingCoeff : ZMod p) good)
  intro r
  simp only [Polynomial.IsRoot, eval_map, Equiv.mulLeft₀_apply]
  rw [show (f.leadingCoeff : ZMod p) = (Int.castRingHom (ZMod p)) f.leadingCoeff from rfl,
    f.integralNormalization_eval₂_leadingCoeff_mul hd]
  simp [good]

lemma exponent_pos {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K)
    (hθ : (minpoly ℤ θ).natDegree = Module.finrank ℚ K) :
    0 < RingOfIntegers.exponent θ := by
  let A := Algebra.adjoin ℤ ({θ} : Set (𝓞 K))
  have hfull : Module.finrank ℤ A.toSubmodule = Module.finrank ℤ (𝓞 K) := by
    change Module.finrank ℤ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))) = _
    rw [(Algebra.adjoin.powerBasis' θ.isIntegral).finrank, Algebra.adjoin.powerBasis'_dim,
      hθ, RingOfIntegers.rank]
  let U := (𝓞 K) ⧸ A.toSubmodule
  have : Finite U := Submodule.finiteQuotientOfFreeOfRankEq _ hfull
  let m := Nat.card U
  have hm : 0 < m := Nat.card_pos
  have hmθ : (m : 𝓞 K) ∈ conductor ℤ θ := by
    apply mem_conductor_iff.mpr
    intro b
    change (m : 𝓞 K) * b ∈ A.toSubmodule
    rw [← nsmul_eq_mul, ← Submodule.Quotient.mk_eq_zero]
    change A.toSubmodule.mkQ (m • b) = 0
    rw [map_nsmul]
    exact card_nsmul_eq_zero'
  rw [RingOfIntegers.exponent_eq_sInf]
  exact (Nat.sInf_mem (show {d : ℕ | 0 < d ∧ (d : 𝓞 K) ∈ conductor ℤ θ}.Nonempty from
    ⟨m, hm, hmθ⟩)).1

private lemma original_isRoot_cast (f : ℤ[X]) (p r : ℕ) :
    (f.map (Int.castRingHom (ZMod p))).IsRoot (r : ZMod p) ↔
      (p : ℤ) ∣ f.eval (r : ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Polynomial.IsRoot, eval_map]
  have he := eval₂_at_apply (p := f) (Int.castRingHom (ZMod p)) (r : ℤ)
  simpa only [Int.coe_castRingHom, Int.cast_natCast] using congrArg (· = 0) he |>.to_iff

theorem root_count (f : ℤ[X]) (p : ℕ) [NeZero p] :
    Nat.count (fun r : ℕ => (p : ℤ) ∣ f.eval (r : ℤ)) p =
      Nat.card {r : ZMod p // (f.map (Int.castRingHom (ZMod p))).IsRoot r} := by
  classical
  rw [Nat.count_eq_card_fintype]
  have aux (A : Type) (i : Fintype A) : @Fintype.card A i = Nat.card A :=
    (@Nat.card_eq_fintype_card A i).symm
  rw [aux]
  apply Nat.card_congr
  exact {
    toFun := fun r => ⟨r.val, (original_isRoot_cast f p r.val).mpr r.property.2⟩
    invFun := fun r => ⟨r.val.val, ZMod.val_lt _, (original_isRoot_cast f p _).mp
      (by simpa only [ZMod.natCast_zmod_val] using r.property)⟩
    left_inv := fun r => Subtype.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt r.property.1])
    right_inv := fun r => Subtype.ext (ZMod.natCast_zmod_val _)
  }

noncomputable abbrev definingPolynomial (f : ℤ[X]) := f.integralNormalization.map (Int.castRingHom ℚ)

abbrev canonicalField (f : ℤ[X]) := AdjoinRoot (definingPolynomial f)

theorem canonical_link (f : ℤ[X]) (hf : Irreducible f) (hd : 0 < f.natDegree)
    [Fact (Irreducible (definingPolynomial f))] :
    ∃ M : ℕ, 0 < M ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ M →
        Nat.count (fun r : ℕ => (p : ℤ) ∣ f.eval (r : ℤ)) p =
          Nat.card {I : Ideal (𝓞 (canonicalField f)) // I.absNorm = p} := by
  let g := f.integralNormalization
  let F := g.map (Int.castRingHom ℚ)
  have irr : Irreducible F := irreducible_normalization f hf hd
  let K := AdjoinRoot F
  let x := AdjoinRoot.root F
  have mon : g.Monic := f.monic_integralNormalization hf.ne_zero
  have hx : Polynomial.aeval x g = 0 := by
    rw [← aeval_map_algebraMap ℚ]
    change Polynomial.aeval (AdjoinRoot.root F) F = 0
    rw [Polynomial.aeval_def]
    exact AdjoinRoot.eval₂_root F
  have hxint : IsIntegral ℤ x := ⟨g, mon, hx⟩
  let θ : 𝓞 K := ⟨x, hxint⟩
  have hmin : minpoly ℤ θ = g := by
    rw [← RingOfIntegers.minpoly_coe]
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    change (minpoly ℤ x).map (algebraMap ℤ ℚ) = F
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hxint]
    exact AdjoinRoot.minpoly_powerBasis_gen_of_monic (mon.map _) irr.ne_zero
  have hdeg : (minpoly ℤ θ).natDegree = Module.finrank ℚ K := by
    rw [hmin, (AdjoinRoot.powerBasis irr.ne_zero).finrank]
    exact (Polynomial.natDegree_map_eq_of_injective Int.cast_injective g).symm
  refine ⟨f.leadingCoeff.natAbs * RingOfIntegers.exponent θ,
    Nat.mul_pos (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hf.ne_zero))
      (exponent_pos θ hdeg), ?_⟩
  intro p hp good
  let : Fact p.Prime := ⟨hp⟩
  have h1 : ¬ p ∣ f.leadingCoeff.natAbs := fun h => good (dvd_mul_of_dvd_left h _)
  have h2 : ¬ p ∣ RingOfIntegers.exponent θ := fun h => good (dvd_mul_of_dvd_right h _)
  have hnon : (f.leadingCoeff : ZMod p) ≠ 0 := by
    intro h
    exact h1 (Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h))
  rw [root_count]
  apply Nat.card_congr
  apply (scaledRoots f hd p hnon).trans
  simpa [hmin] using OMA.Kummer975.rootIdealEquiv θ p h2

theorem field_link (f : ℤ[X]) (hf : Irreducible f) (hd : 0 < f.natDegree) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), ∃ M : ℕ, 0 < M ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ M →
        Nat.count (fun r : ℕ => (p : ℤ) ∣ f.eval (r : ℤ)) p =
          Nat.card {I : Ideal (𝓞 K) // I.absNorm = p} := by
  let : Fact (Irreducible (definingPolynomial f)) := ⟨irreducible_normalization f hf hd⟩
  exact ⟨canonicalField f, inferInstance, inferInstance, canonical_link f hf hd⟩

end OMA.Field975
end

section
namespace OMA.Companion975

open Polynomial Finset

def vEval {R : Type*} [CommRing R] {d : ℕ} (r : R) (b : Fin d → ℤ) : R :=
  ∑ i, (b i : R) * r ^ i.val

/-- Columns of multiplication by the integral element aX on the original power coordinates. -/
def column (f : ℤ[X]) (i j : Fin f.natDegree) : ℤ :=
  if i.val + 1 < f.natDegree then (if j.val = i.val + 1 then f.leadingCoeff else 0)
  else - f.coeff j.val

def T (f : ℤ[X]) (b : Fin f.natDegree → ℤ) (j : Fin f.natDegree) : ℤ :=
  ∑ i, b i * column f i j

def matrix (f : ℤ[X]) (b : Fin f.natDegree → ℤ) :
    Matrix (Fin f.natDegree) (Fin f.natDegree) ℤ :=
  fun i j => (T f)^[j.val] b i

private lemma eval_column {R : Type*} [CommRing R] (f : ℤ[X]) (r : R)
    (hr : f.eval₂ (Int.castRingHom R) r = 0) (i : Fin f.natDegree) :
    vEval r (column f i) = (f.leadingCoeff : R) * r ^ (i.val + 1) := by
  classical
  by_cases hi : i.val + 1 < f.natDegree
  · let t : Fin f.natDegree := ⟨i.val + 1, hi⟩
    have ee (j : Fin f.natDegree) : (j.val = i.val + 1) ↔ j = t :=
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    simp [vEval, column, hi, ee, t, ite_mul]
  · have he : i.val + 1 = f.natDegree := by omega
    rw [eval₂_eq_sum_range, sum_range_succ, ← Fin.sum_univ_eq_sum_range] at hr
    simp only [Int.coe_castRingHom, coeff_natDegree] at hr
    simp only [vEval, column, if_neg hi, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
    rw [he]
    linear_combination -hr

lemma eval_T {R : Type*} [CommRing R] (f : ℤ[X]) (r : R)
    (hr : f.eval₂ (Int.castRingHom R) r = 0) (b : Fin f.natDegree → ℤ) :
    vEval r (T f b) = ((f.leadingCoeff : R) * r) * vEval r b := by
  classical
  simp only [vEval, T, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [mul_assoc, ← Finset.mul_sum]
  change (b i : R) * vEval r (column f i) = _
  rw [eval_column f r hr, pow_succ]
  ring

lemma eval_iterate {R : Type*} [CommRing R] (f : ℤ[X]) (r : R)
    (hr : f.eval₂ (Int.castRingHom R) r = 0) (b : Fin f.natDegree → ℤ) (j : ℕ) :
    vEval r ((T f)^[j] b) = ((f.leadingCoeff : R) * r) ^ j * vEval r b := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', eval_T f r hr, ih, pow_succ']; ring

private lemma eval_coeffs_zero {R : Type*} [Field R] [Algebra ℚ R] {d : ℕ} (r : R)
    (basis : LinearIndependent ℚ (fun i : Fin d => r ^ i.val)) (b : Fin d → ℤ)
    (zero : vEval r b = 0) : b = 0 := by
  apply _root_.funext
  intro i
  have hz := (Fintype.linearIndependent_iff.mp basis) (fun j => (b j : ℚ))
  have zero' : ∑ j : Fin d, (b j : ℚ) • r ^ j.val = 0 := by
    simpa [Algebra.smul_def, vEval] using zero
  exact_mod_cast hz zero' i

private lemma eval_lincomb {R : Type*} [CommRing R] {d : ℕ} (r : R)
    (M : Matrix (Fin d) (Fin d) ℤ) (g : Fin d → ℤ) :
    vEval r (∑ i, g i • M.col i) = ∑ i, (g i : R) * vEval r (M.col i) := by
  classical
  simp only [vEval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma det_ne_zero (f : ℤ[X]) (hf : Irreducible f) (hd : f.natDegree ≠ 0)
    (b : Fin f.natDegree → ℤ) (hb : b ≠ 0) : (matrix f b).det ≠ 0 := by
  classical
  let F := f.map (Int.castRingHom ℚ)
  have irr : Irreducible F :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hf.isPrimitive hd)).mp hf
  let : Fact (Irreducible F) := ⟨irr⟩
  let r := AdjoinRoot.root F
  have hr : f.eval₂ (Int.castRingHom (AdjoinRoot F)) r = 0 := by
    have heq : (AdjoinRoot.of F).comp (Int.castRingHom ℚ) =
        Int.castRingHom (AdjoinRoot F) := Subsingleton.elim _ _
    simpa only [F, Polynomial.eval₂_map, heq] using AdjoinRoot.eval₂_root F
  have e : F.natDegree = f.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (Int.cast_injective) _
  have hlin : LinearIndependent ℚ (fun i : Fin F.natDegree => r ^ i.val) := by
    let pb := AdjoinRoot.powerBasis irr.ne_zero
    have heq : (fun i : Fin F.natDegree => r ^ i.val) = pb.basis :=
      _root_.funext fun i => (pb.basis_eq_pow i).symm
    rw [heq]
    exact pb.basis.linearIndependent
  have basis : LinearIndependent ℚ (fun i : Fin f.natDegree => r ^ i.val) := by
    exact hlin.comp (Fin.cast e.symm) (Fin.cast_injective _)
  have vne : vEval r b ≠ 0 := fun z => hb (eval_coeffs_zero r basis b z)
  rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_col_iff,
    Fintype.linearIndependent_iff]
  intro g hg i
  have hzero := congrArg (vEval r) hg
  rw [eval_lincomb] at hzero
  have hcol (j : Fin f.natDegree) :
      vEval r ((matrix f b).col j) = ((f.leadingCoeff : AdjoinRoot F) * r) ^ j.val * vEval r b :=
    eval_iterate f r hr b j.val
  simp only [hcol, ← mul_assoc, ← Finset.sum_mul] at hzero
  have heval0 : vEval r (0 : Fin f.natDegree → ℤ) = 0 := by simp [vEval]
  rw [heval0] at hzero
  have hz := (mul_eq_zero.mp hzero).resolve_right vne
  let coeff (j : Fin f.natDegree) := g j * f.leadingCoeff ^ j.val
  have rel : vEval r coeff = 0 := by
    simpa [vEval, coeff, mul_pow, mul_assoc] using hz
  have hc := congrFun (eval_coeffs_zero r basis coeff rel) i
  exact (mul_eq_zero.mp hc).resolve_right (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hf.ne_zero))

/-- One common bound on the column sums of multiplication by aX. -/
private def stepSize (f : ℤ[X]) : ℕ :=
  1 + ∑ j, ∑ i, (column f i j).natAbs

private lemma step_bound (f : ℤ[X]) (t : ℕ) (b : Fin f.natDegree → ℤ)
    (hb : ∀ i, (b i).natAbs ≤ t) (j : Fin f.natDegree) : (T f b j).natAbs ≤ stepSize f * t := by
  have hcol := Finset.single_le_sum (f := fun j : Fin f.natDegree => ∑ i, (column f i j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  calc
    (T f b j).natAbs ≤ ∑ i, (b i * column f i j).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ i, (column f i j).natAbs * t := Finset.sum_le_sum fun i _ => by
      rw [Int.natAbs_mul, mul_comm]; exact Nat.mul_le_mul_left _ (hb i)
    _ ≤ stepSize f * t := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ (le_trans hcol (by unfold stepSize; omega))

private lemma iterate_bound (f : ℤ[X]) (t : ℕ) (b : Fin f.natDegree → ℤ)
    (hb : ∀ i, (b i).natAbs ≤ t) (j : ℕ) (i : Fin f.natDegree) :
    ((T f)^[j] b i).natAbs ≤ stepSize f ^ j * t := by
  induction j generalizing i with
  | zero => simpa using hb i
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact step_bound f _ _ ih i

lemma determinant_bound (f : ℤ[X]) :
    ∃ K : ℕ, ∀ (t : ℕ) (b : Fin f.natDegree → ℤ), (∀ i, (b i).natAbs ≤ t) →
      (matrix f b).det.natAbs ≤ K * t ^ f.natDegree := by
  classical
  let d := f.natDegree
  let A := stepSize f ^ d
  refine ⟨Fintype.card (Equiv.Perm (Fin d)) * A ^ d, ?_⟩
  intro t b hb
  have entry (i j : Fin d) : ((matrix f b) i j).natAbs ≤ A * t := by
    apply (iterate_bound f t b hb j.val i).trans
    have hpos : 0 < stepSize f := by unfold stepSize; omega
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hpos j.isLt.le)
  rw [Matrix.det_apply]
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), (A * t) ^ d := Finset.sum_le_sum fun σ _ => by
      rw [Units.smul_def, smul_eq_mul, Int.natAbs_mul, Int.units_natAbs, one_mul]
      change Int.natAbsHom (∏ i, (matrix f b) (σ i) i) ≤ _
      rw [map_prod]
      exact (Finset.prod_le_prod' (fun i _ => entry (σ i) i)).trans_eq (by simp)
    _ = _ := by simp [d, mul_pow, mul_assoc]

lemma columns_divisible (f : ℤ[X]) (q r : ℕ) (b : Fin f.natDegree → ℤ)
    (hroot : (q : ℤ) ∣ f.eval (r : ℤ))
    (hzero : ∑ i, (b i : ZMod q) * (r : ZMod q) ^ i.val = 0) (j : Fin f.natDegree) :
    (q : ℤ) ∣ ∑ i, (r : ℤ) ^ i.val * matrix f b i j := by
  have hr : f.eval₂ (Int.castRingHom (ZMod q)) (r : ZMod q) = 0 := by
    have h := Polynomial.eval₂_at_apply (p := f) (Int.castRingHom (ZMod q)) (r : ℤ)
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using
      h.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hroot)
  have ev := eval_iterate f (r : ZMod q) hr b j.val
  change vEval (r : ZMod q) b = 0 at hzero
  rw [hzero, mul_zero] at ev
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
  simpa [vEval, matrix, mul_comm] using ev

end OMA.Companion975
end

section
/- Each distinct root at which a coefficient vector vanishes forces a separate
factor of p in its norm determinant. A Vandermonde matrix separates the roots. -/
namespace OMA.Charge976
open Finset Matrix Polynomial

theorem rows_dvd {d p : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (s : Finset (Fin d))
    (h : ∀ i ∈ s, ∀ j, (p:ℤ) ∣ M i j) : (p:ℤ)^s.card ∣ M.det := by
  classical
  let a (i : Fin d) : ℤ := if i ∈ s then p else 1
  let N : Matrix (Fin d) (Fin d) ℤ := fun i j =>
    if hi : i ∈ s then (h i hi j).choose else M i j
  have eq : M = diagonal a * N := by
    ext i j
    simp only [diagonal_mul]
    by_cases hi : i ∈ s
    · simpa [a,N,hi] using (h i hi j).choose_spec
    · simp [a,N,hi]
  rw [eq,det_mul,det_diagonal]
  have prod : (∏ i, a i) = (p:ℤ)^s.card := by
    simp [a]
  rw [prod]
  exact dvd_mul_right _ _

theorem root_charge {d p : ℕ} (hp : p.Prime) (hdp : d ≤ p)
    (A : Matrix (Fin d) (Fin d) ℤ) (s : Finset ℕ)
    (hs : s ⊆ range p) (hsd : s.card ≤ d)
    (hz : ∀ r ∈ s, ∀ j, (p:ℤ) ∣ ∑ i : Fin d, (r:ℤ)^i.val * A i j) :
    p^s.card ∣ A.det.natAbs := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,hst,htp,htd⟩ := exists_subsuperset_card_eq hs hsd (by simpa using hdp : d ≤ (range p).card)
  let e := (t.equivFinOfCardEq htd).symm
  let v (i : Fin d) : ℤ := (e i).val
  let V := vandermonde v
  let I := univ.filter fun i : Fin d => (e i).val ∈ s
  have hI : I.card = s.card := by
    apply card_bij (fun i _ => (e i).val)
    · intro i hi; exact (mem_filter.mp hi).2
    · intro i _ j _ he; exact e.injective (Subtype.ext he)
    · intro r hr
      let i := e.symm ⟨r,hst hr⟩
      have hi : e i = ⟨r,hst hr⟩ := e.apply_symm_apply _
      exact ⟨i, mem_filter.mpr ⟨mem_univ _,by rw [hi]; exact hr⟩, congrArg Subtype.val hi⟩
  have hr : ∀ i ∈ I, ∀ j : Fin d, (p:ℤ) ∣ (V*A) i j := by
    intro i hi j
    exact hz (e i).val (mem_filter.mp hi).2 j
  have div := rows_dvd (V*A) I hr
  rw [hI,det_mul] at div
  have hn : ¬ p ∣ V.det.natAbs := by
    intro h
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd V.det p).mpr (Int.natCast_dvd.mpr h)
    have eq : (V.det : ZMod p) = (vandermonde fun i => ((e i).val : ZMod p)).det := by
      rw [Int.cast_det]; congr 1; ext i j; simp [V,v,vandermonde_apply]
    rw [eq] at z
    apply (det_vandermonde_ne_zero_iff (v:=fun i : Fin d => ((e i).val : ZMod p))).mpr ?_ z
    intro i j he
    apply e.injective
    apply Subtype.ext
    have hi : (e i).val < p := mem_range.mp (htp (e i).property)
    have hj : (e j).val < p := mem_range.mp (htp (e j).property)
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using congrArg ZMod.val he
  have dnat : p^s.card ∣ V.det.natAbs*A.det.natAbs := by
    rw [←Int.natAbs_mul,←Int.natCast_dvd]
    simpa only [Nat.cast_pow] using div
  exact ((hp.coprime_iff_not_dvd.mpr hn).pow_left _).dvd_of_dvd_mul_left dnat

end OMA.Charge976
end

section
/- Short evaluation vectors and the size of their integer boxes. -/

namespace OMA.Box975
open Finset
open scoped BigOperators

/-- The largest integer side length whose d-th power fits in q. -/
def radius (d q : ℕ) := Nat.findGreatest (fun n => n^d ≤ q) q

theorem radius_pow {d q : ℕ} (hd : 0 < d) : (radius d q)^d ≤ q :=
  Nat.findGreatest_spec (P := fun n => n^d ≤ q) (Nat.zero_le q) (by simp [hd.ne'])

theorem radius_pos {d q : ℕ} (hq : 0 < q) : 1 ≤ radius d q :=
  Nat.le_findGreatest (P := fun n => n^d ≤ q) hq (by simpa using (show 1 ≤ q from hq))

theorem lt_succ_radius_pow {d q : ℕ} (hd : 0 < d) : q < (radius d q+1)^d := by
  by_contra! he
  have hle : radius d q+1 ≤ q := (le_self_pow₀ (by omega : 1 ≤ radius d q+1) hd.ne').trans he
  have h := Nat.le_findGreatest (P := fun n => n^d ≤ q) hle he
  change radius d q + 1 ≤ radius d q at h
  omega

/-- Two vectors in the positive box have the same value modulo q. Subtract them
to obtain a nonzero vector in the centered box. -/
theorem short_vector {d q : ℕ} (hd : 0 < d) (hq : 0 < q) (r : ℕ) :
    ∃ b : Fin d → ℤ, b ≠ 0 ∧ (∀ i, (b i).natAbs ≤ radius d q) ∧
      (∑ i, (b i : ZMod q) * (r : ZMod q)^i.val) = 0 := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let t := radius d q
  let E (u : Fin d → Fin (t+1)) := ∑ i, ((u i).val : ZMod q) * (r : ZMod q)^i.val
  have hcard : Fintype.card (ZMod q) < Fintype.card (Fin d → Fin (t+1)) := by
    simpa [Fintype.card_pi_const, ZMod.card, t] using lt_succ_radius_pow (q:=q) hd
  obtain ⟨u,v,huv,he⟩ := Fintype.exists_ne_map_eq_of_card_lt E hcard
  let b (i : Fin d) : ℤ := ((u i).val : ℤ) - (v i).val
  refine ⟨b, ?_, ?_, ?_⟩
  · intro hb
    apply huv
    funext i
    apply Fin.ext
    have h := congrFun hb i
    change ((u i).val : ℤ) - (v i).val = 0 at h
    omega
  · intro i
    have hu := (u i).isLt
    have hv := (v i).isLt
    change (((u i).val : ℤ) - (v i).val).natAbs ≤ t
    omega
  · change (∑ i, ((((u i).val : ℤ) - (v i).val : ℤ) : ZMod q) * _) = 0
    simpa only [Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib,
      sub_eq_zero] using he

def box (d t : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ => Icc (-(t:ℤ)) (t:ℤ))

theorem mem_box {d t : ℕ} {b : Fin d → ℤ} (hb : ∀ i, (b i).natAbs ≤ t) : b ∈ box d t := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have := hb i
  apply mem_Icc.mpr
  omega

theorem card_box {d N : ℕ} (hd : 0 < d) (hN : 0 < N) :
    (box d (radius d N)).card ≤ 3^d * N := by
  let t := radius d N
  have ht : 1 ≤ t := radius_pos hN
  have hc : (Icc (-(t:ℤ)) (t:ℤ)).card = 2*t+1 := by rw [Int.card_Icc]; omega
  calc
    (box d t).card = (2*t+1)^d := by simp [box, hc]
    _ ≤ (3*t)^d := Nat.pow_le_pow_left (by omega) _
    _ ≤ 3^d*N := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (radius_pow hd)

end OMA.Box975
end

section
/- Small representatives for all residue classes in the polynomial evaluation lattice. -/


namespace OMA.ShortRep976

open Finset Polynomial
open OMA.Companion975

/-- Round in a rational basis to land in its fundamental parallelotope. -/
theorem round {d B : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (nonsing : A.det ≠ 0)
    (small : ∀ i j, (A i j).natAbs ≤ B) (v : Fin d → ℤ) :
    ∃ c : Fin d → ℤ, ∀ i, (v i - ∑ j, A i j * c j).natAbs ≤ d*B := by
  classical
  let M : Matrix (Fin d) (Fin d) ℚ := A.map (Int.castRingHom ℚ)
  have hdet : M.det ≠ 0 := by
    rw [show M.det = (A.det : ℚ) from ((Int.castRingHom ℚ).map_det A).symm]
    exact_mod_cast nonsing
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet))
  obtain ⟨q,hq⟩ := hs (fun i => (v i : ℚ))
  let c (i : Fin d) : ℤ := ⌊q i⌋
  refine ⟨c,fun i => ?_⟩
  have he : ((v i - ∑ j, A i j * c j : ℤ) : ℚ) =
      ∑ j, (A i j : ℚ) * (q j - (c j : ℚ)) := by
    have eq := congrFun hq i
    change ∑ j, (A i j : ℚ) * q j = _ at eq
    simp only [Int.cast_sub,Int.cast_sum,Int.cast_mul,mul_sub,Finset.sum_sub_distrib,eq]
  have bound : |((v i - ∑ j, A i j * c j : ℤ) : ℚ)| ≤ (d : ℚ)*B := calc
    _ = |∑ j, (A i j : ℚ) * (q j - (c j : ℚ))| := congrArg abs he
    _ ≤ ∑ j, |(A i j : ℚ) * (q j - (c j : ℚ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, (B : ℚ) := by
      apply sum_le_sum
      intro j _
      have le : (c j : ℚ) ≤ q j := Int.floor_le _
      have lt : q j < (c j : ℚ)+1 := Int.lt_floor_add_one _
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr le)]
      calc
        _ ≤ |(A i j : ℚ)| * 1 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ ≤ B := by
          rw [mul_one, ← Int.cast_abs, ← Int.natCast_natAbs]
          exact_mod_cast small i j
    _ = _ := by simp
  rw [← Int.cast_abs, ← Int.natCast_natAbs] at bound
  exact_mod_cast bound

theorem representatives (f : ℤ[X]) (hf : Irreducible f) (hd : 0 < f.natDegree) :
    ∃ C : ℕ, 0 < C ∧ ∀ (q : ℕ) (_ : 0 < q) (r : ZMod q),
      f.eval₂ (Int.castRingHom _) r = 0 → ∀ u : ZMod q,
      ∃ w : Fin f.natDegree → ℤ, (∀ i, (w i).natAbs ≤ C * Box975.radius f.natDegree q) ∧
        vEval r w = u := by
  classical
  let d := f.natDegree
  let K := OMA.Companion975.stepSize f ^ d
  have hstep : 0 < OMA.Companion975.stepSize f := by unfold OMA.Companion975.stepSize; omega
  have hk : 0 < K := pow_pos hstep _
  refine ⟨d*K,Nat.mul_pos hd hk,?_⟩
  intro q hq r hr u
  let : NeZero q := ⟨hq.ne'⟩
  let t := Box975.radius d q
  obtain ⟨b,hb,bnd,zero⟩ := Box975.short_vector hd hq r.val
  have bzero : vEval r b = 0 := by simpa only [vEval,ZMod.natCast_zmod_val] using zero
  let A := matrix f b
  have hbnd (i j : Fin d) : (A i j).natAbs ≤ K*t :=
    (OMA.Companion975.iterate_bound f t b bnd j.val i).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hstep j.isLt.le))
  have colzero (j : Fin d) : vEval r (A.col j) = 0 := by
    change vEval r ((T f)^[j.val] b) = 0
    rw [eval_iterate f r hr,bzero,mul_zero]
  let j₀ : Fin d := ⟨0,hd⟩
  let v (i : Fin d) : ℤ := if j₀ = i then u.val else 0
  have val : vEval r v = u := by simp [vEval,v,ite_mul,j₀]
  obtain ⟨c,roundBound⟩ := round A (det_ne_zero f hf hd.ne' b hb) hbnd v
  let w (i : Fin d) := v i - ∑ j, A i j*c j
  refine ⟨w,fun i => (roundBound i).trans_eq (Nat.mul_assoc ..).symm,?_⟩
  have hz : (∑ i, ∑ j, (c j : ZMod q) * ((A i j : ZMod q)*r^i.val)) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    change (∑ j, (c j : ZMod q)*vEval r (A.col j))=0
    simp [colzero]
  unfold vEval at val ⊢
  simp only [w,Int.cast_sub,Int.cast_sum,Int.cast_mul,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
  rw [val,sub_eq_self]
  simpa only [mul_left_comm,mul_assoc,mul_comm] using hz

end OMA.ShortRep976
end

section
/- A centered box small enough to survive every residue-dependent shift gives
a lower bound on the number of coefficient vectors evaluating to zero. -/

namespace OMA.Occupancy976
open Finset Polynomial OMA.Companion975

/-- Integer coefficients chosen independently from `1,…,t`. -/
def box (d t : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d => Icc 1 (t : ℤ))

@[simp] theorem mem_box {d t : ℕ} {v : Fin d → ℤ} :
    v ∈ box d t ↔ ∀ i, 1 ≤ v i ∧ v i ≤ (t : ℤ) := by
  simp only [box,Fintype.mem_piFinset,mem_Icc]

@[simp] theorem card_box (d t : ℕ) : (box d t).card = t^d := by
  simp [box,Fintype.card_piFinset,Int.card_Icc]

theorem nonzero {d t : ℕ} (hd : 0 < d) {v : Fin d → ℤ} (hv : v ∈ box d t) : v ≠ 0 := by
  rintro rfl
  have h := ((mem_box.mp hv) ⟨0,hd⟩).1
  simp at h

/-- The interior box embeds in the zero fiber times the residue ring. -/
theorem shaved {d q : ℕ} (hq : 0 < q) (r : ZMod q) (R t : ℕ)
    (rep : ∀ u : ZMod q, ∃ w : Fin d → ℤ, (∀ i, (w i).natAbs ≤ R) ∧ vEval r w=u) :
    (t-2*R)^d ≤ q*((box d t).filter (fun v => vEval r v=0)).card := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  choose w bound right using rep
  let mid (v : Fin d → ℤ) (i : Fin d) := v i + R
  let res (v : Fin d → ℤ) := vEval r (mid v)
  let adjust (v : Fin d → ℤ) (i : Fin d) := mid v i - w (res v) i
  let target := (box d t).filter (fun v => vEval r v=0)
  have embed : (box d (t-2*R)).card ≤ ((univ : Finset (ZMod q)) ×ˢ target).card := by
    apply card_le_card_of_injOn (fun v => (res v,adjust v))
    · intro v hv
      refine mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_box.mpr ?_,?_⟩⟩
      · intro i
        obtain ⟨vlo,vhi⟩ := mem_box.mp hv i
        have b := bound (res v) i
        change 1 ≤ v i + (R:ℤ) - w (res v) i ∧ v i + (R:ℤ) - w (res v) i ≤ (t:ℤ)
        omega
      · simp only [adjust,vEval,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
        change res v - vEval r (w (res v)) = 0
        rw [right,sub_self]
    · intro v _ u _ eq
      have e := congrArg Prod.fst eq
      change res v = res u at e
      have h := congrArg Prod.snd eq
      ext i
      have eqi := congrFun h i
      change v i+R-w (res v) i = u i+R-w (res u) i at eqi
      rw [e] at eqi
      omega
  simpa [target,card_product,ZMod.card] using embed

/-- Bernoulli's inequality bounds the loss of at most `2R` layers in each dimension. -/
private theorem boundary {d t R : ℕ} (hd : 0 < d) (ht : 0 < t) :
    1 - (2*d:ℝ)*R/t ≤ (((t-2*R:ℕ):ℝ)/(t:ℝ))^d := by
  have tp : 0 < (t : ℝ) := by exact_mod_cast ht
  by_cases fits : 2*R ≤ t
  · rw [Nat.cast_sub fits,Nat.cast_mul,Nat.cast_ofNat]
    have le : (2:ℝ)*R/t ≤ 1 := (div_le_iff₀ tp).mpr (by exact_mod_cast (by simpa using fits : 2*R ≤ 1*t))
    have b := one_add_mul_le_pow (a := -((2:ℝ)*R/t)) (by linarith : -2 ≤ -((2:ℝ)*R/t)) d
    calc
      _ = 1 + (d:ℝ) * -(2*(R:ℝ)/t) := by ring
      _ ≤ _ := b
      _ = _ := by rw [sub_div,div_self tp.ne']; rfl
  · have hover : (t:ℝ) ≤ 2*R := by exact_mod_cast (by omega : t ≤ 2*R)
    have big : (t:ℝ) ≤ (2*(d:ℝ))*R := by
      have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
      nlinarith [mul_nonneg (sub_nonneg.mpr hd') (show (0:ℝ) ≤ R by positivity)]
    exact (sub_nonpos.mpr ((le_div_iff₀ tp).mpr (by simpa using big))).trans (by positivity)

theorem fiber_lower (f : ℤ[X]) (hf : Irreducible f) (hd : 0 < f.natDegree) :
    ∃ C : ℕ, 0 < C ∧ ∀ (q : ℕ) (_ : 0 < q) (r : ZMod q),
      f.eval₂ (Int.castRingHom _) r = 0 → ∀ t : ℕ, 0 < t →
      (1 - (C : ℝ)*Box975.radius f.natDegree q/t)/q ≤
        (((box f.natDegree t).filter (fun v => vEval r v=0)).card : ℝ)/(t:ℝ)^f.natDegree := by
  obtain ⟨K,hK,represent⟩ := ShortRep976.representatives f hf hd
  let d := f.natDegree
  refine ⟨2*d*K,by dsimp [d]; positivity,?_⟩
  intro q hq r hr t ht
  let R := K * Box975.radius d q
  let count := ((box d t).filter (fun v => vEval r v=0)).card
  have card : (((t-2*R:ℕ):ℝ))^d ≤ (q:ℝ)*count := by
    exact_mod_cast shaved hq r R t (represent q hq r hr)
  have qr : (0:ℝ)<q := by exact_mod_cast hq
  have tr : (0:ℝ)<t := by exact_mod_cast ht
  have h := boundary (R:=R) hd ht
  rw [div_pow] at h
  change (1 - ((2*d*K:ℕ):ℝ)*Box975.radius d q/t)/q ≤ (count:ℝ)/t^d
  apply (div_le_iff₀ qr).mpr
  calc
    _ = 1 - (2*(d:ℝ))*(R:ℝ)/t := by simp [R]; ring
    _ ≤ _ := h
    _ ≤ _ := by rw [div_mul_eq_mul_div, mul_comm (count:ℝ) (q:ℝ)]; exact div_le_div_of_nonneg_right card (by positivity)

end OMA.Occupancy976
end

section
namespace OMA.Kummer975

open Polynomial NumberField Ideal
open scoped NumberField

open Filter
open scoped Topology

end OMA.Kummer975
end

section
/- The ordinary root-counting function is multiplicative by the Chinese remainder
theorem.  Away from the leading coefficient, its prime values are bounded by the degree. -/
namespace OMA.RootsEuler975

open Polynomial

noncomputable def rho (f : ℤ[X]) : ArithmeticFunction ℝ :=
  ⟨fun n => (Nat.count (fun r : ℕ => (n:ℤ) ∣ f.eval (r:ℤ)) n : ℝ), by simp⟩

@[simp] theorem rho_apply (f : ℤ[X]) (n : ℕ) : rho f n =
    (Nat.count (fun r : ℕ => (n:ℤ) ∣ f.eval (r:ℤ)) n : ℝ) := rfl

@[simp] theorem rho_one (f : ℤ[X]) : rho f 1 = 1 := by simp [Nat.count_succ]

private abbrev Root (f : ℤ[X]) (n : ℕ) :=
  {x : ZMod n // (f.map (Int.castRingHom (ZMod n))).IsRoot x}

private lemma commute {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (f : ℤ[X]) (x : R) :
    g ((f.map (Int.castRingHom R)).eval x) = (f.map (Int.castRingHom S)).eval (g x) := by
  simp only [eval_map, hom_eval₂]
  congr 1
  exact Subsingleton.elim ..

private noncomputable def rootsCRT (f : ℤ[X]) {m n : ℕ} (h : m.Coprime n) :
    Root f (m*n) ≃ Root f m × Root f n := by
  let e := ZMod.chineseRemainder h
  let g : ZMod (m*n) →+* ZMod m := (RingHom.fst _ _).comp e.toRingHom
  let q : ZMod (m*n) →+* ZMod n := (RingHom.snd _ _).comp e.toRingHom
  refine (Equiv.subtypeEquiv e.toEquiv ?_).trans Equiv.subtypeProdEquivProd
  intro x
  change (f.map _).eval x = 0 ↔ (f.map _).eval (g x) = 0 ∧ (f.map _).eval (q x) = 0
  rw [← commute g, ← commute q]
  constructor
  · intro hz; simp [hz]
  · intro hz
    apply e.injective
    rw [map_zero]
    exact Prod.ext hz.1 hz.2

theorem multiplicative (f : ℤ[X]) : (rho f).IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨rho_one f, ?_⟩
  intro m n hm hn cop
  let : NeZero m := ⟨hm⟩
  let : NeZero n := ⟨hn⟩
  simp only [rho_apply, Field975.root_count]
  exact_mod_cast (Nat.card_congr (rootsCRT f cop)).trans (Nat.card_prod ..)

theorem prime_le_degree (f : ℤ[X]) (p : ℕ) (hp : p.Prime)
    (good : (f.leadingCoeff : ZMod p) ≠ 0) : rho f p ≤ f.natDegree := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let F := f.map (Int.castRingHom (ZMod p))
  have nz : F ≠ 0 := by
    intro h
    apply good
    simpa only [F,coeff_map,coeff_natDegree,Int.coe_castRingHom,coeff_zero] using
      congrArg (fun q : (ZMod p)[X] => q.coeff f.natDegree) h
  have e : Root f p ≃ ↥F.roots.toFinset :=
    Equiv.subtypeEquivRight fun x => by simp [F,mem_roots nz]
  rw [rho_apply,Field975.root_count]
  have card : Nat.card (Root f p) ≤ f.natDegree := calc
    _ = Nat.card ↥F.roots.toFinset := Nat.card_congr e
    _ = F.roots.toFinset.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    _ ≤ F.roots.card := Multiset.toFinset_card_le _
    _ ≤ _ := f.card_roots_map_le_natDegree
  exact_mod_cast card

theorem prime_le_degree_of_not_dvd (f : ℤ[X]) (p : ℕ) (hp : p.Prime)
    (h : ¬ (p:ℤ) ∣ f.leadingCoeff) : rho f p ≤ f.natDegree :=
  prime_le_degree f p hp fun he => h ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp he)

end OMA.RootsEuler975
end

section
/- Charge all simultaneous polynomial-root incidences to a single integer
determinant by summing its prime factorization. -/
namespace OMA.Budget976
open Finset Real Polynomial OMA.Companion975
open scoped Classical

def rows (f : ℤ[X]) (p : ℕ) : Finset ℕ :=
  (range p).filter fun r => (p:ℤ) ∣ f.eval (r:ℤ)

def zeros (f : ℤ[X]) (p : ℕ) (v : Fin f.natDegree → ℤ) : Finset ℕ :=
  (rows f p).filter fun r => vEval (r:ZMod p) v = 0

theorem rows_count (f : ℤ[X]) (p : ℕ) : ((rows f p).card:ℝ) = OMA.RootsEuler975.rho f p := by
  rw [OMA.RootsEuler975.rho_apply,Nat.count_eq_card_filter_range]; rfl

theorem zeros_dvd (f : ℤ[X]) (p : ℕ) (hp : p.Prime) (hdp : f.natDegree ≤ p)
    (hlc : (f.leadingCoeff:ZMod p) ≠ 0) (v : Fin f.natDegree → ℤ) :
    p^(zeros f p v).card ∣ (matrix f v).det.natAbs := by
  apply OMA.Charge976.root_charge hp hdp
  · exact (filter_subset ..).trans (filter_subset ..)
  · apply (card_le_card (show zeros f p v ⊆ rows f p from filter_subset ..)).trans
    have h := OMA.RootsEuler975.prime_le_degree f p hp hlc
    rw [←rows_count] at h
    exact_mod_cast h
  · intro r hr j
    obtain ⟨hm,hz⟩ := mem_filter.mp hr
    exact columns_divisible f p r v (mem_filter.mp hm).2 hz j

theorem factor_sum {D : ℕ} (hne : D ≠ 0) (G : Finset ℕ) (k : ℕ → ℕ)
    (hp : ∀ p ∈ G, p.Prime) (hdiv : ∀ p ∈ G, p^(k p) ∣ D) :
    ∑ p ∈ G, (k p:ℝ)*log p ≤ log D := by
  classical
  let F (p : ℕ) : ℝ := D.factorization p * log p
  have h : ∀ p ∈ G, (k p:ℝ) * log p ≤ F p := by
    intro p hpg
    have e := ((hp p hpg).pow_dvd_iff_le_factorization hne).mp (hdiv p hpg)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast e) (log_natCast_nonneg _)
  apply (sum_le_sum h).trans
  rw [log_nat_eq_sum_factorization]
  change ∑ p ∈ G, F p ≤ ∑ p ∈ D.factorization.support, F p
  calc
    _ ≤ ∑ p ∈ G ∪ D.factorization.support, F p :=
      sum_le_sum_of_subset_of_nonneg subset_union_left
        (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))
    _ = _ := by
      symm
      apply sum_subset subset_union_right
      intro p _ hp
      simp [F,Finsupp.notMem_support_iff.mp hp]

theorem budget {f : ℤ[X]} (hf : Irreducible f) (hd : 0 < f.natDegree) :
    ∃ K : ℕ, 0 < K ∧ ∀ (G : Finset ℕ),
    (∀ p ∈ G, p.Prime ∧ f.natDegree ≤ p ∧ (f.leadingCoeff:ZMod p) ≠ 0) →
    ∀ t : ℕ, 0 < t → ∀ v ∈ OMA.Occupancy976.box f.natDegree t,
      (∑ p ∈ G, ((zeros f p v).card:ℝ)*log p) ≤ log (K * t^f.natDegree : ℕ) := by
  obtain ⟨K,bound⟩ := determinant_bound f
  refine ⟨K+1,by omega,?_⟩
  intro G hG t ht v hv
  have hdet := det_ne_zero f hf hd.ne' v (OMA.Occupancy976.nonzero hd hv)
  have h0 : 0 < (matrix f v).det.natAbs := Int.natAbs_pos.mpr hdet
  have E := factor_sum h0.ne' G (fun p => (zeros f p v).card)
    (fun p hp => (hG p hp).1) (fun p hp =>
      zeros_dvd f p (hG p hp).1 (hG p hp).2.1 (hG p hp).2.2 v)
  have hD := bound t v (fun i => by
    have e := OMA.Occupancy976.mem_box.mp hv i
    omega)
  apply E.trans (log_le_log (by exact_mod_cast h0) ?_)
  exact_mod_cast hD.trans (Nat.mul_le_mul_right _ (Nat.le_succ K))

end OMA.Budget976
end

section
/- Average the norm determinant over a box to bound the weighted number
of roots modulo primes, retaining the additive boundary error. -/
namespace OMA.Average976
open Finset Real Polynomial OMA.Companion975 OMA.Occupancy976 OMA.Budget976
open scoped Classical

theorem switch (f : ℤ[X]) (p : ℕ) (V : Finset (Fin f.natDegree → ℤ)) :
    (∑ r ∈ rows f p, ((V.filter fun v => vEval (r:ZMod p) v=0).card:ℝ)) =
    ∑ v ∈ V, ((zeros f p v).card:ℝ) := by
  classical
  simp only [zeros,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_comm]

theorem averaged (f : ℤ[X]) (hf : Irreducible f) (hd : 0 < f.natDegree) :
    ∃ C K : ℕ, 0 < K ∧ ∀ G : Finset ℕ,
    (∀ p ∈ G, p.Prime ∧ f.natDegree ≤ p ∧ (f.leadingCoeff:ZMod p) ≠ 0) →
    ∀ t : ℕ, 0 < t → (∑ p ∈ G, OMA.RootsEuler975.rho f p*(log p/p)*
      (1-(C:ℝ)*OMA.Box975.radius f.natDegree p/t)) ≤ log (K*t^f.natDegree : ℕ) := by
  obtain ⟨K,hK,upper⟩ := budget hf hd
  obtain ⟨C,_,occ⟩ := fiber_lower f hf hd
  refine ⟨C,K,hK,?_⟩
  intro G hG t ht
  let V := box f.natDegree t
  let T := (t:ℝ)^f.natDegree
  have hT : 0 < T := by dsimp [T]; positivity
  have mass : (V.card : ℝ) = T := by simp [V,T]
  let loss (p : ℕ) := 1-(C:ℝ)*OMA.Box975.radius f.natDegree p/t
  have one (p : ℕ) (hp : p∈G) : OMA.RootsEuler975.rho f p*(log p/p)*loss p ≤
      ∑ v ∈ V, ((zeros f p v).card:ℝ)*log p/T := by
    have pp := (hG p hp).1
    have corr (r : ℕ) (hr : r ∈ rows f p) :
        loss p/p ≤ ((V.filter fun v => vEval (r:ZMod p) v=0).card:ℝ)/T := by
      have e := Polynomial.eval₂_at_apply (p:=f) (Int.castRingHom (ZMod p)) (r:ℤ)
      have he := e.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (mem_filter.mp hr).2)
      apply occ p pp.pos (r:ZMod p) _ t ht
      simpa only [Int.coe_castRingHom,Int.cast_natCast] using he
    have combined := sum_le_sum (s:=rows f p) corr
    simp only [sum_const,nsmul_eq_mul,←Finset.sum_div] at combined
    rw [switch] at combined
    have mul := mul_le_mul_of_nonneg_right combined (log_natCast_nonneg p)
    rw [←rows_count,←Finset.sum_div,←Finset.sum_mul]
    simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using mul
  calc
    _ ≤ ∑ p ∈ G, ∑ v ∈ V, ((zeros f p v).card:ℝ)*log p/T := sum_le_sum one
    _ = ∑ v ∈ V, (∑ p ∈ G, ((zeros f p v).card:ℝ)*log p)/T := by
      rw [sum_comm]; simp only [sum_div]
    _ ≤ ∑ _v ∈ V, log (K*t^f.natDegree:ℕ)/T := sum_le_sum (fun v hv =>
      div_le_div_of_nonneg_right (upper G hG t ht v hv) hT.le)
    _ = _ := by simp only [sum_const,nsmul_eq_mul,mass]; field_simp

end OMA.Average976
end

section
/- A weighted form of the elementary Chebyshev bound by splitting at half the
current scale. The constant is finite for every strictly positive exponent. -/

open Finset
namespace OMA.Weighted976

theorem estimate (s : ℝ) (hs : 0<s) (hs' : s≤1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ,
      (∑ p ∈ n.primesLE, Real.log p * (p:ℝ)^(s-1)) ≤ A*(n:ℝ)^s := by
  let A := 2*Real.log 4/((2:ℝ)^s-1)
  have hs2 : 1 < (2:ℝ)^s := Real.one_lt_rpow (by norm_num) hs
  have hh : 0 ≤ A := div_nonneg (by positivity) (by linarith)
  have hA : A+2*Real.log 4 = A*2^s := by
    have e : A*((2:ℝ)^s-1) = 2*Real.log 4 := div_mul_cancel₀ _ (by linarith)
    linarith
  refine ⟨A,hh,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hs.ne']
    let P := n.primesLE
    let Q := (n/2).primesLE
    have QP : Q ⊆ P := Nat.primesLE_mono (Nat.div_le_self n 2)
    let x := (n:ℝ)/2
    have xpos : 0 < x := by dsimp [x]; positivity
    have hd : ((n/2:ℕ):ℝ) ≤ x := by simpa [x] using (Nat.cast_div_le (m:=n) (n:=2) (α:=ℝ))
    have low : (∑ p ∈ Q,Real.log p*(p:ℝ)^(s-1)) ≤ A*x^s :=
      (ih (n/2) (Nat.div_lt_self hn (by decide))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hd hs.le) hh)
    have interval (p : ℕ) (hp : p∈P\Q) : x ≤ p := by
      obtain ⟨hP,hQ⟩ := mem_sdiff.mp hp
      have pp := Nat.prime_of_mem_primesLE hP
      have h : n/2 < p := lt_of_not_ge (fun hz => hQ (Nat.mem_primesLE.mpr ⟨hz,pp⟩))
      dsimp [x]
      apply (div_le_iff₀ (by norm_num)).mpr
      exact_mod_cast (show n ≤ p*2 by omega)
    have w (p : ℕ) (hp : p∈P\Q) : Real.log p*(p:ℝ)^(s-1) ≤ Real.log p*x^(s-1) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos xpos (interval p hp) (by linarith))
        (Real.log_natCast_nonneg _)
    have θ : (∑ p ∈ P\Q,Real.log p) ≤ Real.log 4*n := by
      refine (sum_le_sum_of_subset_of_nonneg (sdiff_subset (s:=P) (t:=Q))
        (fun p _ _ => Real.log_natCast_nonneg p)).trans ?_
      rw [show P=n.primesLE from rfl,←Chebyshev.theta_eq_sum_primesLE_log]
      exact Chebyshev.theta_le_log4_mul_x (by positivity)
    have nx : (n:ℝ) = 2*x := by dsimp [x]; ring
    have up : (∑ p ∈ P\Q,Real.log p*(p:ℝ)^(s-1)) ≤ 2*Real.log 4*x^s := by
      refine (sum_le_sum w).trans ?_
      rw [←sum_mul]
      refine (mul_le_mul_of_nonneg_right θ (Real.rpow_nonneg xpos.le _)).trans ?_
      apply le_of_eq
      rw [nx,Real.rpow_sub_one xpos.ne']
      field_simp
    change (∑ p ∈ P,_) ≤ _
    rw [←sum_sdiff QP,nx,Real.mul_rpow (by norm_num) xpos.le,←mul_assoc,←hA,add_mul]
    linarith

end OMA.Weighted976

namespace OMA.Weighted976

theorem radius (d : ℕ) (hd : 0<d) (r : ℕ → ℝ) (U : ℝ) (hU : 0 ≤ U)
    (hr : ∀ p : ℕ, p.Prime → r p ≤ U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
      (∑ p ∈ n.primesLE,r p*(Real.log p/(p:ℝ))*OMA.Box975.radius d p) ≤
        K*(n:ℝ)^(1/(d:ℝ)) := by
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  obtain ⟨A,hA,est⟩ := estimate (1/(d:ℝ)) (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast hd) dp.le)
  refine ⟨U*A,mul_nonneg hU hA,fun n => ?_⟩
  have each (p : ℕ) (hp : p∈n.primesLE) :
      r p*(Real.log p/(p:ℝ))*Box975.radius d p ≤
        U*(Real.log p*(p:ℝ)^(1/(d:ℝ)-1)) := by
    have pp := Nat.prime_of_mem_primesLE hp
    have ppos : (0:ℝ)<p := by exact_mod_cast pp.pos
    have R : (Box975.radius d p:ℝ) ≤ (p:ℝ)^(1/(d:ℝ)) := by
      rw [one_div,Real.le_rpow_inv_iff_of_pos (by positivity) ppos.le dp,Real.rpow_natCast]
      exact_mod_cast Box975.radius_pow (q:=p) hd
    rw [Real.rpow_sub_one ppos.ne']
    calc _ ≤ (U*(Real.log p/p))*(p:ℝ)^(1/(d:ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hr p pp) (by positivity)) R
            (by positivity) (by positivity)
         _ = _ := by ring
  calc _ ≤ _ := sum_le_sum each
       _ = U*(∑ p ∈ n.primesLE,Real.log p*(p:ℝ)^(1/(d:ℝ)-1)) := by rw [mul_sum]
       _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (est n) hU

end OMA.Weighted976
end

section
/- Sum the loss from the boundary of the coefficient box at the scale
`1 + floor(n^(1/d))`. Its total contribution is bounded independently of n. -/

namespace OMA.Scalar976
open Finset Real

theorem mertens (d C K : ℕ) (hd : 0 < d) (hK : 0 < K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 0 < n → ∀ G ⊆ n.primesLE, ∀ ρ : ℕ → ℝ,
      (∀ p ∈ G, ρ p ≤ d) →
      (∀ t : ℕ, 0 < t →
        ∑ p ∈ G, ρ p*(log p/(p:ℝ))*(1-(C:ℝ)*Box975.radius d p/t) ≤ log (K*t^d : ℕ)) →
      ∑ p ∈ G, ρ p*(log p/(p:ℝ)) ≤ log n + B := by
  obtain ⟨A,hA,weight⟩ := Weighted976.radius d hd (fun _ => (d:ℝ)) d
    (by positivity) (fun _ _ => le_rfl)
  let L := K*2^d
  have lp : 0 < L := Nat.mul_pos hK (by positivity)
  refine ⟨log (L:ℝ)+(C:ℝ)*A,add_nonneg (Real.log_natCast_nonneg _) (by positivity),?_⟩
  intro n hn G sub ρ rh avg
  let R := Box975.radius d n
  let t := R+1
  have tp : 0 < t := Nat.succ_pos _
  have tr : (0:ℝ) < t := by exact_mod_cast tp
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have rootle : (n:ℝ)^(1/(d:ℝ)) ≤ t := by
    rw [one_div,Real.rpow_inv_le_iff_of_pos (by positivity) tr.le dp,Real.rpow_natCast]
    exact_mod_cast (Box975.lt_succ_radius_pow (q:=n) hd).le
  let w (p : ℕ) := ρ p * (log p/(p:ℝ))
  have hpartial : (∑ p ∈ G, w p*Box975.radius d p) ≤ A*t := calc
    _ ≤ ∑ p ∈ G, (d:ℝ)*(log p/(p:ℝ))*Box975.radius d p := by
      apply sum_le_sum
      exact fun p hp => mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rh p hp)
        (by positivity)) (by positivity)
    _ ≤ ∑ p ∈ n.primesLE, (d:ℝ)*(log p/(p:ℝ))*Box975.radius d p :=
      sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => by positivity)
    _ ≤ _ := (weight n).trans (mul_le_mul_of_nonneg_left rootle hA)
  have err : (∑ p ∈ G, w p*Box975.radius d p) * ((C:ℝ)/t) ≤ C*A := by
    exact (mul_le_mul_of_nonneg_right hpartial (by positivity : 0 ≤ (C:ℝ)/t)).trans_eq
      (by field_simp)
  have logBound : log (K*t^d : ℕ) ≤ log n + log (L:ℝ) := by
    have rpos : 1 ≤ R := Box975.radius_pos hn
    have sz : t ≤ 2*R := by dsimp only [t]; omega
    have sq : t^d ≤ 2^d*n :=
      (Nat.pow_le_pow_left sz d).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Box975.radius_pow hd))
    have kl : K*t^d ≤ L*n := (Nat.mul_le_mul_left K sq).trans_eq (Nat.mul_assoc ..).symm
    have H := Real.log_le_log (by exact_mod_cast Nat.mul_pos hK (pow_pos tp d) : 0 < ((K*t^d : ℕ):ℝ)) (by exact_mod_cast kl : ((K*t^d:ℕ):ℝ) ≤ (L*n:ℕ))
    simpa [Nat.cast_mul,Real.log_mul (by exact_mod_cast lp.ne' : (L:ℝ) ≠ 0)
        (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0),add_comm] using H
  have split : (∑ p ∈ G, w p*(1-(C:ℝ)*Box975.radius d p/t)) =
      (∑ p ∈ G, w p) - (∑ p ∈ G,w p*Box975.radius d p)*((C:ℝ)/t) := by
    rw [sum_mul, ←sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    ring
  have bound := avg t tp
  change (∑ p ∈ G, w p*(1-(C:ℝ)*Box975.radius d p/t)) ≤ _ at bound
  rw [split] at bound
  change ∑ p ∈ G, w p ≤ _
  linarith

end OMA.Scalar976
end

section
/- The finitely many small primes and primes dividing the leading coefficient
contribute a fixed amount to the logarithmic root sum. -/

open Finset Filter Polynomial Real OMA.RootsEuler975
namespace OMA.Sharp976

theorem close (f : ℤ[X]) (hf : Irreducible f) (hd : 0 < f.natDegree)
    (averaged : ∃ C K : ℕ, 0 < K ∧ ∀ G : Finset ℕ,
      (∀ p ∈ G, p.Prime ∧ f.natDegree ≤ p ∧ (f.leadingCoeff : ZMod p) ≠ 0) →
      ∀ t : ℕ, 0 < t → (∑ p ∈ G, rho f p*(log p/p)*(1-(C:ℝ)*Box975.radius f.natDegree p/t)) ≤
        log (K*t^f.natDegree : ℕ)) :
    ∃ A : ℝ, ∀ᶠ n : ℕ in atTop,
      ∑ p ∈ n.primesLE, rho f p*(log p/(p:ℝ)) ≤ log n + A := by
  classical
  obtain ⟨C,K,hK,avg⟩ := averaged
  obtain ⟨B,_,est⟩ := Scalar976.mertens f.natDegree C K hd hK
  let S := range f.natDegree ∪ f.leadingCoeff.natAbs.primeFactors
  let w (p : ℕ) := rho f p*(log p/(p:ℝ))
  refine ⟨B + ∑ p ∈ S,w p,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  let G := n.primesLE \ S
  have good (p : ℕ) (hp : p ∈ G) : p.Prime ∧ f.natDegree ≤ p ∧
      (f.leadingCoeff : ZMod p) ≠ 0 := by
    obtain ⟨mem,ns⟩ := mem_sdiff.mp hp
    have prime := Nat.prime_of_mem_primesLE mem
    obtain ⟨big,bad⟩ := not_or.mp (fun h => ns (mem_union.mpr h))
    refine ⟨prime,by simpa using big,fun h => bad ?_⟩
    apply Nat.mem_primeFactors.mpr
    exact ⟨prime,Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h),
      Int.natAbs_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf.ne_zero)⟩
  have gBound : (∑ p ∈ G, w p) ≤ log n + B := est n hn G sdiff_subset (rho f)
    (fun p hp => prime_le_degree f p (good p hp).1 (good p hp).2.2) (avg G good)
  have subset : n.primesLE \ G ⊆ S := by
    intro p hp
    obtain ⟨h,hg⟩ := mem_sdiff.mp hp
    exact Classical.byContradiction (fun ns => hg (mem_sdiff.mpr ⟨h,ns⟩))
  have extra : (∑ p ∈ n.primesLE \ G, w p) ≤ ∑ p ∈ S,w p :=
    sum_le_sum_of_subset_of_nonneg subset (fun p _ _ => by dsimp [w,rho_apply]; positivity)
  change (∑ p ∈ n.primesLE,w p) ≤ _
  rw [← sum_sdiff (s₁:=G) (s₂:=n.primesLE) sdiff_subset]
  linarith

end OMA.Sharp976
end

section
/- Integral Bézout and Taylor estimates for counts of polynomial roots modulo prime powers. -/

open Polynomial Finset

namespace OMA.Local975

theorem resultant_nonzero (f : ℤ[X]) (hf : Irreducible f) (hd : f.natDegree ≠ 0) :
    f.resultant f.derivative ≠ 0 := by
  let φ := Int.castRingHom ℚ
  have hφ : Function.Injective φ := Int.cast_injective
  have hirr : Irreducible (f.map φ) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (hf.isPrimitive hd)).mp hf
  have hcop : IsCoprime (f.map φ) ((f.derivative).map φ) := by
    rw [← Polynomial.derivative_map]
    exact hirr.separable
  have hn := Polynomial.resultant_ne_zero _ _ hcop
  intro he
  apply hn
  rw [natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ,
    resultant_map_map, he, map_zero]

theorem derivative_not_dvd (f : ℤ[X]) (hd : f.natDegree ≠ 0) {p : ℕ} [Fact p.Prime]
    (hn : f.resultant f.derivative ≠ 0) {k : ℕ} {r : ℤ}
    (hk : padicValInt p (f.resultant f.derivative) < k) (hr : (p:ℤ)^k ∣ f.eval r) :
    ¬ (p:ℤ)^(padicValInt p (f.resultant f.derivative)+1) ∣ f.derivative.eval r := by
  let D := f.resultant f.derivative
  let w := padicValInt p D
  obtain ⟨a,b,_,_,hab⟩ := exists_mul_add_mul_eq_C_resultant f f.derivative le_rfl le_rfl (Or.inl hd)
  have hev : f.eval r * a.eval r + f.derivative.eval r * b.eval r = D := by
    simpa [D] using congrArg (fun P : ℤ[X] => P.eval r) hab
  intro hder
  have hroot : (p:ℤ)^(w+1) ∣ f.eval r := dvd_trans (pow_dvd_pow _ hk) hr
  have hD : (p:ℤ)^(w+1) ∣ D := hev ▸ dvd_add (dvd_mul_of_dvd_left hroot _) (dvd_mul_of_dvd_left hder _)
  have hbad := ((padicValInt_dvd_iff (p:=p) _ _).mp hD).resolve_left hn
  change w+1 ≤ w at hbad
  omega

/-- In a fixed residue class modulo p^(w+1), two roots agree modulo p^(k-w).
Only the bound on the valuation of the derivative at the first root is needed. -/
theorem root_separation (f : ℤ[X]) {p : ℕ} [Fact p.Prime] {k w : ℕ} {r s : ℤ}
    (hr : (p:ℤ)^k ∣ f.eval r) (hs : (p:ℤ)^k ∣ f.eval s)
    (hder : ¬ (p:ℤ)^(w+1) ∣ f.derivative.eval r)
    (hclose : (p:ℤ)^(w+1) ∣ s-r) : (p:ℤ)^(k-w) ∣ s-r := by
  by_cases heq : s-r=0
  · simp [heq]
  obtain ⟨c,hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add r (s-r)
  rw [add_sub_cancel] at hc
  let b := f.derivative.eval r + c*(s-r)
  have hprod : (p:ℤ)^k ∣ (s-r)*b := by
    rw [show (s-r)*b = f.eval s-f.eval r by dsimp [b]; linarith only [hc]]
    exact dvd_sub hs hr
  have hnd : ¬ (p:ℤ)^(w+1) ∣ b := by
    intro hb
    apply hder
    have h := dvd_sub hb (dvd_mul_of_dvd_right hclose c)
    simpa [b] using h
  have hb : b≠0 := fun e => hnd (by rw [e]; exact dvd_zero _)
  have hval : padicValInt p b ≤ w := by
    by_contra! h
    exact hnd ((padicValInt_dvd_iff _ _).mpr (Or.inr h))
  have hle := ((padicValInt_dvd_iff _ _).mp hprod).resolve_left (mul_ne_zero heq hb)
  rw [padicValInt.mul heq hb] at hle
  exact (padicValInt_dvd_iff _ _).mpr (Or.inr (by omega))

theorem count (f : ℤ[X]) (hd : f.natDegree ≠ 0) (hD : f.resultant f.derivative ≠ 0)
    (p : ℕ) (hp : p.Prime) (k : ℕ) :
    Nat.count (fun r : ℕ => ((p^k:ℕ):ℤ) ∣ f.eval (r:ℤ)) (p^k) ≤
      p^(2*padicValInt p (f.resultant f.derivative)+1) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let w := padicValInt p (f.resultant f.derivative)
  change _ ≤ p^(2*w+1)
  by_cases hk : k≤2*w+1
  · exact (Nat.count_le _).trans (Nat.pow_le_pow_right hp.pos hk)
  let a := p^(w+1)
  let b := p^(k-w)
  let S := (range (p^k)).filter (fun r : ℕ => ((p^k:ℕ):ℤ) ∣ f.eval (r:ℤ))
  let key (r : ℕ) := (r%a, r/b)
  have hpa : 0<a := pow_pos hp.pos _
  have hpb : 0<b := pow_pos hp.pos _
  have hb : p^k = p^w*b := by dsimp [b]; rw [← pow_add]; congr 1; omega
  rw [Nat.count_eq_card_filter_range]
  change S.card ≤ _
  suffices S.card ≤ ((range a) ×ˢ (range (p^w))).card by
    simpa [a,Finset.card_product,← pow_add,show w+1+w=2*w+1 by omega] using this
  apply Finset.card_le_card_of_injOn key
  · intro r hr
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt r hpa), Finset.mem_range.mpr ?_⟩
    apply (Nat.div_lt_iff_lt_mul hpb).mpr
    rw [← hb]
    exact Finset.mem_range.mp (Finset.mem_filter.mp hr).1
  · intro r hr s hs he
    have hr' : (p:ℤ)^k ∣ f.eval (r:ℤ) := by simpa using (Finset.mem_filter.mp hr).2
    have hs' : (p:ℤ)^k ∣ f.eval (s:ℤ) := by simpa using (Finset.mem_filter.mp hs).2
    have hrem : r ≡ s [MOD a] := congrArg Prod.fst he
    have hquot : r/b = s/b := congrArg Prod.snd he
    have hcl : (p:ℤ)^(w+1) ∣ (s:ℤ)-r := by
      simpa [a] using (Int.natCast_modEq_iff.mpr hrem).dvd
    have hsep := root_separation f hr' hs'
      (derivative_not_dvd f hd hD (show w<k by omega) hr') hcl
    change (p:ℤ)^(k-w) ∣ (s:ℤ)-r at hsep
    have hfin : r ≡ s [MOD b] := by
      apply Int.natCast_modEq_iff.mp
      exact Int.modEq_of_dvd (by simpa only [b,Nat.cast_pow] using hsep)
    have e : r%b=s%b := hfin
    calc r = r%b+b*(r/b) := (Nat.mod_add_div _ _).symm
         _ = s := by rw [e,hquot,Nat.mod_add_div]

theorem bounded (f : ℤ[X]) (hf : Irreducible f) (hd : f.natDegree ≠ 0) (p : ℕ) (hp : p.Prime) :
    ∃ B : ℕ, ∀ k : ℕ,
      Nat.count (fun r : ℕ => ((p^k:ℕ):ℤ) ∣ f.eval (r:ℤ)) (p^k) ≤ B :=
  ⟨_, count f hd (resultant_nonzero f hf hd) p hp⟩

/-- A simple root modulo p^k, k positive, lifts to the next power. The new
base-p digit is solved in the field Z/pZ. -/
theorem lift (f : ℤ[X]) {p k r : ℕ} [hp : Fact p.Prime] (hk : 0<k)
    (hrange : r < p^k) (hr : (p:ℤ)^k ∣ f.eval (r:ℤ))
    (hsimple : ¬ (p:ℤ) ∣ f.derivative.eval (r:ℤ)) :
    ∃ s : ℕ, s < p^(k+1) ∧ (p:ℤ)^(k+1) ∣ f.eval (s:ℤ) ∧ s % (p^k) = r := by
  obtain ⟨u,hu⟩ := hr
  let d := f.derivative.eval (r:ℤ)
  have hd : (d : ZMod p) ≠ 0 := fun e => hsimple ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)
  let t : ZMod p := -(u:ZMod p)/(d:ZMod p)
  have h0 : (u:ZMod p) + (d:ZMod p)*t = 0 := by
    dsimp [t]; field_simp; ring
  have hdiv : (p:ℤ) ∣ u+d*(t.val:ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val] using h0
  let s := r+p^k*t.val
  have hpk : 0<p^k := pow_pos hp.out.pos k
  refine ⟨s, ?_, ?_, ?_⟩
  · have ht := t.val_lt
    have h : p^k*(t.val+1) ≤ p^k*p := Nat.mul_le_mul_left _ ht
    dsimp [s]; rw [pow_succ]; nlinarith
  · obtain ⟨c,hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add (r:ℤ) ((p:ℤ)^k*t.val)
    have hs : (s:ℤ) = (r:ℤ)+(p:ℤ)^k*t.val := by simp [s]
    rw [hs, ← hc, hu]
    change (p:ℤ)^(k+1) ∣ c*((p:ℤ)^k*t.val)^2+d*((p:ℤ)^k*t.val)+(p:ℤ)^k*u
    have hv : (p:ℤ) ∣ (p:ℤ)^k := dvd_pow_self _ hk.ne'
    obtain ⟨v,hv'⟩ := hdiv
    obtain ⟨w,hw⟩ := hv
    refine ⟨v + c*w*(t.val:ℤ)^2, ?_⟩
    calc c*((p:ℤ)^k*t.val)^2 + d*((p:ℤ)^k*t.val) + (p:ℤ)^k*u =
            (p:ℤ)^k * ((u+d*t.val) + c*(p:ℤ)^k*(t.val:ℤ)^2) := by ring
         _ = _ := by simp only [hv',pow_succ (p:ℤ) k,hw]; ring
  · simp [s,Nat.add_mod, Nat.mod_eq_of_lt hrange, Nat.mul_mod_right]

private noncomputable def residues (f : ℤ[X]) (q : ℕ) : Finset ℕ :=
  (range q).filter fun r : ℕ => (q:ℤ) ∣ f.eval (r:ℤ)

theorem hensel (f : ℤ[X]) (hd : f.natDegree ≠ 0) (p : ℕ) (hp : p.Prime)
    (hgood : ¬ (p:ℤ) ∣ f.resultant f.derivative) (k : ℕ) (hk : 0 < k) :
    Nat.count (fun r : ℕ => ((p^k:ℕ):ℤ) ∣ f.eval (r:ℤ)) (p^k) =
      Nat.count (fun r : ℕ => (p:ℤ) ∣ f.eval (r:ℤ)) p := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hD : f.resultant f.derivative ≠ 0 := fun e => hgood (e ▸ dvd_zero _)
  have hw : padicValInt p (f.resultant f.derivative) = 0 := by
    by_contra! e
    apply hgood
    have h := (padicValInt_dvd_iff (p:=p) 1 (f.resultant f.derivative)).mpr (Or.inr (by omega))
    simpa using h
  have simple {m r : ℕ} (hm : 0 < m) (hr : (p:ℤ)^m ∣ f.eval (r:ℤ)) :
      ¬ (p:ℤ) ∣ f.derivative.eval (r:ℤ) := by
    simpa only [hw, zero_add, pow_one] using derivative_not_dvd f hd hD (hw ▸ hm) hr
  have step (m : ℕ) (hm : 0 < m) : (residues f (p^(m+1))).card = (residues f (p^m)).card := by
    let big := residues f (p^(m+1))
    let small := residues f (p^m)
    let red (r : ℕ) := r % p^m
    have red_mem (r : ℕ) (hr : r∈big) : red r∈small := by
      have hmpos : 0<p^m := pow_pos hp.pos _
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hmpos), ?_⟩
      have hr' : (p:ℤ)^(m+1) ∣ f.eval (r:ℤ) := by simpa using (Finset.mem_filter.mp hr).2
      have hroot : (p:ℤ)^m ∣ f.eval (r:ℤ) := (pow_dvd_pow _ (Nat.le_succ m)).trans hr'
      have hmod : red r ≡ r [MOD p^m] := Nat.mod_modEq _ _
      have hh := (Int.natCast_modEq_iff.mpr hmod.symm).dvd.trans
        (Polynomial.sub_dvd_eval_sub (red r:ℤ) (r:ℤ) f)
      have hroot' : ((p^m:ℕ):ℤ) ∣ f.eval (r:ℤ) := by simpa only [Nat.cast_pow] using hroot
      simpa using dvd_add hh hroot'
    have eq : big.image red = small := by
      apply Finset.Subset.antisymm
      · exact Finset.image_subset_iff.mpr red_mem
      · intro r hr
        have hrange := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        have hr' : (p:ℤ)^m ∣ f.eval (r:ℤ) := by simpa using (Finset.mem_filter.mp hr).2
        obtain ⟨s,hs,hs',hsr⟩ := lift f hm hrange hr' (simple hm hr')
        exact Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs,
          by simpa only [Nat.cast_pow] using hs'⟩,hsr⟩
    have inj : Set.InjOn red big := by
      intro r hr s hs he
      have hrange := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hsrange := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
      have hr' : (p:ℤ)^(m+1) ∣ f.eval (r:ℤ) := by simpa using (Finset.mem_filter.mp hr).2
      have hs' : (p:ℤ)^(m+1) ∣ f.eval (s:ℤ) := by simpa using (Finset.mem_filter.mp hs).2
      have hmod : r ≡ s [MOD p^m] := he
      have hpmod : r ≡ s [MOD p] := hmod.of_dvd (dvd_pow_self p hm.ne')
      have hcl := (Int.natCast_modEq_iff.mpr hpmod).dvd
      have hsep := root_separation (w:=0) f hr' hs'
        (by simpa using simple (Nat.succ_pos m) hr') (by simpa using hcl)
      have hstrong : r ≡ s [MOD p^(m+1)] :=
        Int.natCast_modEq_iff.mp (Int.modEq_of_dvd (by simpa only [Nat.cast_pow,Nat.sub_zero] using hsep))
      exact hstrong.eq_of_lt_of_lt hrange hsrange
    calc big.card = (big.image red).card := (Finset.card_image_of_injOn inj).symm
         _ = small.card := congrArg Finset.card eq
  rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
  change (residues f (p^k)).card = (residues f p).card
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih => exact (step m hm).trans ih

end OMA.Local975
end

section
namespace OMA.IdealEuler975

open Finset NumberField Ideal ArithmeticFunction
open scoped NumberField Classical

noncomputable def atom (d : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≠ 0 ∧ n = d then 1 else 0, by simp⟩

lemma atom_mul (b : ArithmeticFunction ℝ) {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    (atom d * b) n = if d ∣ n then b (n / d) else 0 := by
  classical
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal fun i j => atom d i * b j]
  have h (i : ℕ) : atom d i * b (n / i) = if i = d then b (n / d) else 0 := by
    by_cases hi : i = d <;> simp [atom, hi, hd.ne']
  simp_rw [h]
  simp [Nat.mem_divisors, hn.ne']

variable (K : Type*) [Field K] [NumberField K]

noncomputable def fiber (n : ℕ) : Finset (Ideal (𝓞 K)) :=
  (Ideal.finite_setOfPred_absNorm_eq n).toFinset

lemma mem_fiber {n : ℕ} {I : Ideal (𝓞 K)} : I ∈ fiber K n ↔ I.absNorm = n := by
  simp [fiber]

noncomputable def avoid (S : Finset (Ideal (𝓞 K))) (n : ℕ) : Finset (Ideal (𝓞 K)) :=
  (fiber K n).filter fun I => ∀ P ∈ S, ¬P ∣ I

lemma mem_avoid {n : ℕ} {I : Ideal (𝓞 K)} {S : Finset (Ideal (𝓞 K))} :
    I ∈ avoid K S n ↔ I.absNorm = n ∧ ∀ P ∈ S, ¬P ∣ I := by
  simp [avoid, mem_fiber]

noncomputable def countAvoid (S : Finset (Ideal (𝓞 K))) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else (avoid K S n).card, by simp⟩

private lemma countAvoid_apply (S : Finset (Ideal (𝓞 K))) (n : ℕ) :
    countAvoid K S n = if n = 0 then (0 : ℝ) else ((avoid K S n).card : ℝ) := rfl

noncomputable abbrev a := countAvoid K ∅

private lemma norm_pos {P : Ideal (𝓞 K)} (hP : Prime P) : 0 < P.absNorm :=
  Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hP.ne_zero)

private lemma insert_count {S : Finset (Ideal (𝓞 K))} {P : Ideal (𝓞 K)} (hP : Prime P)
    (hPS : P ∉ S) (hs : ∀ Q ∈ S, Prime Q) :
    countAvoid K (insert P S) = (1 - atom P.absNorm) * countAvoid K S := by
  classical
  ext n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  rw [sub_mul, one_mul]
  change (countAvoid K (insert P S)) n = (countAvoid K S) n - (atom P.absNorm * countAvoid K S) n
  rw [atom_mul _ (norm_pos K hP) hn]
  have split : avoid K (insert P S) n = (avoid K S n).filter (fun I => ¬ P ∣ I) := by
    ext I; simp [mem_avoid]; tauto
  simp only [countAvoid_apply, if_neg hn.ne', split]
  by_cases hd : P.absNorm ∣ n
  · have hdiv : 0 < n / P.absNorm := Nat.div_pos (Nat.le_of_dvd hn hd) (norm_pos K hP)
    simp only [if_pos hd, if_neg hdiv.ne']
    have bij : (avoid K S (n / P.absNorm)).card =
        ((avoid K S n).filter (fun I => P ∣ I)).card := by
      apply card_nbij (fun J => P * J)
      · intro J hJ
        obtain ⟨hjn, hjs⟩ := (mem_avoid K).mp hJ
        apply mem_filter.mpr
        refine ⟨(mem_avoid K).mpr ⟨by rw [map_mul, hjn, Nat.mul_div_cancel' hd], ?_⟩, dvd_mul_right _ _⟩
        intro Q hQ h
        rcases (hs Q hQ).dvd_or_dvd h with h | h
        · exact hPS (associated_iff_eq.mp ((hs Q hQ).irreducible.associated_of_dvd hP.irreducible h) ▸ hQ)
        · exact hjs Q hQ h
      · exact fun J _ J' _ hh => mul_left_cancel₀ hP.ne_zero hh
      · intro I hI
        obtain ⟨hI, J, rfl⟩ := mem_filter.mp hI
        obtain ⟨hjn, hjs⟩ := (mem_avoid K).mp hI
        refine ⟨J, (mem_avoid K).mpr ?_, rfl⟩
        refine ⟨?_, fun Q hQ h => hjs Q hQ (dvd_mul_of_dvd_right h P)⟩
        rw [← hjn, map_mul, Nat.mul_div_cancel_left _ (norm_pos K hP)]
    have cnt := (avoid K S n).card_filter_add_card_filter_not (fun I => P ∣ I)
    rw [← bij] at cnt
    linarith only [show (((avoid K S (n / P.absNorm)).card : ℝ) +
      (((avoid K S n).filter fun I => ¬P ∣ I).card : ℝ)) = (avoid K S n).card by exact_mod_cast cnt]
  · simp only [if_neg hd, sub_zero]
    norm_cast
    congr 1
    apply filter_true_of_mem
    intro I hI h
    apply hd
    rw [← ((mem_avoid K).mp hI).1]
    exact map_dvd Ideal.absNorm h

noncomputable def euler (S : Finset (Ideal (𝓞 K))) : ArithmeticFunction ℝ :=
  ∏ P ∈ S, (1 - atom P.absNorm)

private lemma sieve (S : Finset (Ideal (𝓞 K))) (hs : ∀ P ∈ S, Prime P) :
    euler K S * a K = countAvoid K S := by
  induction S using Finset.induction_on with
  | empty => simp [euler, a]
  | @insert P S hp ih =>
    rw [insert_count K (hs P (mem_insert_self ..)) hp (fun Q hQ => hs Q (mem_insert_of_mem hQ))]
    rw [← ih (fun Q hQ => hs Q (mem_insert_of_mem hQ)), ← mul_assoc]
    simp [euler, hp]

noncomputable def smallPrimes (n : ℕ) : Finset (Ideal (𝓞 K)) :=
  (Ideal.finite_setOfPred_absNorm_le n).toFinset.filter Prime

lemma mem_small {P : Ideal (𝓞 K)} {n : ℕ} :
    P ∈ smallPrimes K n ↔ P.absNorm ≤ n ∧ Prime P := by simp [smallPrimes]

private lemma no_large_change (S T : Finset (Ideal (𝓞 K))) (hST : S ⊆ T) {n : ℕ} (hn : 0 < n)
    (exclude : ∀ P ∈ T \ S, Prime P ∧ ¬P.absNorm ∣ n) :
    (euler K T) n = (euler K S) n := by
  have main (U : Finset (Ideal (𝓞 K))) (hU : ∀ P ∈ U, Prime P ∧ ¬P.absNorm ∣ n) :
      (euler K U * euler K S) n = euler K S n := by
    induction U using Finset.induction_on with
    | empty => simp [euler]
    | @insert P U hp ih =>
      have hP := hU P (mem_insert_self ..)
      rw [show euler K (insert P U) = (1 - atom P.absNorm) * euler K U by simp [euler, hp],
        mul_assoc, sub_mul, one_mul]
      change (euler K U * euler K S) n - (atom P.absNorm * _) n = _
      rw [atom_mul _ (norm_pos K hP.1) hn, if_neg hP.2, sub_zero]
      exact ih (fun Q hQ => hU Q (mem_insert_of_mem hQ))
  rw [← show euler K (T \ S) * euler K S = euler K T from Finset.prod_sdiff hST]
  exact main _ exclude

noncomputable def mu : ArithmeticFunction ℝ :=
  ⟨fun n => euler K (smallPrimes K n) n, by simp⟩

lemma mu_eq {n N : ℕ} (hn : n ≤ N) :
    (mu K) n = euler K (smallPrimes K N) n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn'
  · simp
  symm
  exact no_large_change K _ _ (fun P hP => (mem_small K).mpr
    ⟨((mem_small K).mp hP).1.trans hn, ((mem_small K).mp hP).2⟩) hn' (by
      intro P hP
      obtain ⟨hPN,hnP⟩ := mem_sdiff.mp hP
      have hp := ((mem_small K).mp hPN).2
      exact ⟨hp, fun h => hnP ((mem_small K).mpr ⟨Nat.le_of_dvd hn' h, hp⟩)⟩)

lemma inverse : a K * mu K = 1 := by
  ext n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp
  rw [mul_comm]
  have h : (mu K * a K) n = (euler K (smallPrimes K n) * a K) n := by
    simp only [ArithmeticFunction.mul_apply]
    apply Finset.sum_congr rfl
    intro x hx
    rw [mu_eq K (Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hx))]
  rw [h, sieve K _ (fun P hP => ((mem_small K).mp hP).2), countAvoid_apply, if_neg hn.ne',
    ArithmeticFunction.one_apply]
  by_cases h1 : n = 1
  · subst n
    have hsingleton : avoid K (smallPrimes K 1) 1 = {1} := by
      ext I
      rw [mem_avoid, mem_singleton, Ideal.absNorm_eq_one_iff, Ideal.one_eq_top]
      refine ⟨fun h => h.1, ?_⟩
      rintro rfl
      exact ⟨rfl, fun P hP => Ideal.one_eq_top (R:=𝓞 K) ▸ ((mem_small K).mp hP).2.not_dvd_one⟩
    simp [hsingleton]
  · rw [if_neg h1]
    suffices avoid K (smallPrimes K n) n = ∅ by simp [this]
    apply eq_empty_iff_forall_notMem.mpr
    intro I hI
    obtain ⟨he, hnop⟩ := (mem_avoid K).mp hI
    have hnunit : ¬IsUnit I := fun h => h1 (he.symm.trans (Ideal.absNorm_eq_one_iff.mpr
      (Ideal.isUnit_iff.mp h)))
    have hne : I ≠ 0 := fun e => hn.ne' (by simp [← he,e])
    obtain ⟨P, irr, dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnunit hne
    exact hnop P ((mem_small K).mpr ⟨Nat.le_of_dvd hn (he ▸ map_dvd Ideal.absNorm dvd),
      UniqueFactorizationMonoid.irreducible_iff_prime.mp irr⟩) dvd

private lemma prime_dvd_factor {p n j : ℕ} (hp : p.Prime) (hn : n ≠ 1) (h : n ∣ p^j) : p ∣ n := by
  obtain ⟨k, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp h
  exact dvd_pow_self _ (by intro hk; simp [hk] at hn)

private lemma factor_mult {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    (1 - atom (p^e)).IsMultiplicative := by
  let t := p^e
  have ht : 1 < t := one_lt_pow₀ hp.one_lt he.ne'
  have hval (k : ℕ) : (1 - atom t : ArithmeticFunction ℝ) k =
      (if k = 1 then 1 else 0) - (if k = t then 1 else 0) := by
    change (if k = 1 then (1:ℝ) else 0) - (if k ≠ 0 ∧ k = t then 1 else 0) = _
    by_cases h : k = t <;> simp [h, Nat.ne_zero_of_lt (zero_lt_one.trans ht)]
  have hone : (1 - atom t : ArithmeticFunction ℝ) 1 = 1 := by simp [hval, ht.ne]
  refine ⟨hone, ?_⟩
  intro m n hmn
  change (1 - atom t : ArithmeticFunction ℝ) (m*n) =
    (1 - atom t : ArithmeticFunction ℝ) m * (1 - atom t : ArithmeticFunction ℝ) n
  by_cases hm : m = 1
  · simp [hm, hone]
  by_cases hn : n = 1
  · simp [hn, hone]
  have nc : ¬(p ∣ m ∧ p ∣ n) := fun h => hp.not_dvd_one (hmn ▸ Nat.dvd_gcd h.1 h.2)
  have ne : m*n ≠ t := by
    intro eq
    exact nc ⟨prime_dvd_factor hp hm (eq ▸ dvd_mul_right m n),
      prime_dvd_factor hp hn (eq ▸ dvd_mul_left n m)⟩
  have n1 : m*n ≠ 1 := fun h => hm (Nat.dvd_one.mp (h ▸ dvd_mul_right m n))
  change (1 - atom t : ArithmeticFunction ℝ) (m*n) =
    (1 - atom t : ArithmeticFunction ℝ) m * (1 - atom t : ArithmeticFunction ℝ) n
  simp only [hval, if_neg ne, if_neg n1, if_neg hm, if_neg hn, sub_self, zero_sub, neg_mul_neg]
  by_cases h : m = t
  · have hn' : n ≠ t := fun h' => nc ⟨h ▸ dvd_pow_self _ he.ne', h' ▸ dvd_pow_self _ he.ne'⟩
    simp [hn']
  · simp [h]

lemma multiplicative : (mu K).IsMultiplicative := by
  have fm (N : ℕ) : (euler K (smallPrimes K N)).IsMultiplicative := by
    apply ArithmeticFunction.isMultiplicative_finsetProd
    intro P hP
    have hp := ((mem_small K).mp hP).2
    have : P.IsPrime := Ideal.isPrime_of_prime hp
    have : P.IsMaximal := this.isMaximal hp.ne_zero
    obtain ⟨p, d, hd, _, hprime, eq⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    rw [eq]
    exact factor_mult hprime hd
  refine ⟨(mu_eq K (le_refl 1)).trans (fm 1).1, ?_⟩
  intro m n hmn
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [mu_eq K (le_refl (m*n)), mu_eq K (Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hn)),
    mu_eq K (Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hm))]
  exact (fm (m*n)).2 hmn

open Polynomial

end OMA.IdealEuler975
end

section
/- Uniform bounds for the prime-power coefficients of the root-counting function
and its correction by the inverse ideal-counting function. -/
namespace OMA.CoeffBound975
open Polynomial Finset ArithmeticFunction
open RootsEuler975

theorem roots_uniform (f : ℤ[X]) (hf : Irreducible f) (hd : f.natDegree ≠ 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℕ, p.Prime → ∀ j : ℕ, |rho f (p^j)| ≤ B := by
  classical
  let D := (f.resultant f.derivative).natAbs * f.leadingCoeff.natAbs
  have Dpos : 0 < D := Nat.mul_pos (Int.natAbs_pos.mpr (Local975.resultant_nonzero f hf hd))
    (Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hf.ne_zero))
  let b (p : ℕ) := if h : p.Prime then (Local975.bounded f hf hd p h).choose else 0
  have hb (p : ℕ) (hp : p.Prime) (j : ℕ) : rho f (p^j) ≤ b p := by
    dsimp only [b]
    rw [dif_pos hp,rho_apply]
    exact_mod_cast (Local975.bounded f hf hd p hp).choose_spec j
  let C := f.natDegree + 1 + ∑ p ∈ D.primeFactors, b p
  refine ⟨C, by positivity, fun p hp j => ?_⟩
  have pos : 0 ≤ rho f (p^j) := Nat.cast_nonneg _
  rw [abs_of_nonneg pos]
  by_cases bad : p ∣ D
  · have sub := single_le_sum (fun q (_ : q ∈ D.primeFactors) => Nat.zero_le (b q))
      (Nat.mem_primeFactors.mpr ⟨hp,bad,Dpos.ne'⟩)
    exact (hb p hp j).trans (by exact_mod_cast (show b p ≤ C by dsimp [C]; omega))
  · have hR : ¬(p:ℤ) ∣ f.resultant f.derivative :=
      fun h => bad (dvd_mul_of_dvd_left (Int.natAbs_dvd_natAbs.mpr h) _)
    have hL : ¬(p:ℤ) ∣ f.leadingCoeff :=
      fun h => bad (dvd_mul_of_dvd_right (Int.natAbs_dvd_natAbs.mpr h) _)
    cases j with
    | zero =>
      rw [pow_zero,rho_one]
      exact_mod_cast (show 1 ≤ C by dsimp [C]; omega)
    | succ j =>
      have eq : rho f (p^(j+1)) = rho f p := by
        simp only [rho_apply]
        rw [Local975.hensel f hd p hp hR _ (by omega)]
      rw [eq]
      exact (prime_le_degree_of_not_dvd f p hp hL).trans
        (by exact_mod_cast (show f.natDegree ≤ C by dsimp [C]; omega))

open scoped NumberField

end OMA.CoeffBound975
end

section
/- The logarithm of the small-prime part of the polynomial values, by counting
roots in residue classes modulo prime powers. -/

namespace OMA.Small976
open Finset Polynomial Filter RootsEuler975

theorem log_small (m B : ℕ) :
    Real.log (Split976.small B m) =
      ∑ p ∈ Nat.primesLE B, (m.factorization p : ℝ) * Real.log p := by
  let l := m.primeFactorsList.filter (· ≤ B)
  have hsub : l.toFinset ⊆ Nat.primesLE B := by
    intro a ha
    obtain ⟨hp,hB⟩ := List.mem_filter.mp (List.mem_toFinset.mp ha)
    exact Nat.mem_primesLE.mpr ⟨of_decide_eq_true hB,Nat.prime_of_mem_primeFactorsList hp⟩
  change Real.log (l.prod : ℝ) = _
  rw [prod_list_count_of_subset l _ hsub,Nat.cast_prod,Real.log_prod]
  · apply sum_congr rfl
    intro p hp
    have hple := Nat.le_of_mem_primesLE hp
    have hcount : l.count p = m.factorization p :=
      (List.count_filter (p := fun t : ℕ => decide (t ≤ B)) (decide_eq_true hple)).trans
        Nat.primeFactorsList_count_eq
    simp [hcount,Real.log_pow]
  · intro p hp
    exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primesLE hp).ne_zero

/-- Separate an index into its quotient and its root residue modulo q. -/
theorem count_mod (f : ℤ[X]) (n q : ℕ) (hq : 0 < q) :
    (((Icc 1 n).filter (fun k : ℕ => (q:ℤ) ∣ f.eval (k:ℤ))).card : ℝ) ≤
      (n/(q:ℝ)+1) * rho f q := by
  let R := (range q).filter (fun k : ℕ => (q:ℤ) ∣ f.eval (k:ℤ))
  let T := (Icc 1 n).filter (fun k : ℕ => (q:ℤ) ∣ f.eval (k:ℤ))
  have sub : T.card ≤ ((range (n/q+1)) ×ˢ R).card := by
    apply card_le_card_of_injOn (fun k : ℕ => (k/q,k%q))
    · intro k hk
      obtain ⟨hk,hf⟩ := mem_filter.mp hk
      refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Icc.mp hk).2)),mem_filter.mpr ⟨mem_range.mpr
          (Nat.mod_lt _ hq),?_⟩⟩
      have hm : k % q ≡ k [MOD q] := Nat.mod_modEq _ _
      have diff := dvd_trans (Int.natCast_modEq_iff.mpr hm).dvd
        (sub_dvd_eval_sub (k:ℤ) ((k%q:ℕ):ℤ) f)
      simpa using dvd_sub hf diff
    · intro a _ b _ he
      have d := congrArg Prod.fst he
      have r := congrArg Prod.snd he
      dsimp at d r
      simpa [d,r] using (Nat.mod_add_div a q).symm.trans
        (show a%q + q*(a/q) = b from by rw [d,r,Nat.mod_add_div])
  rw [card_product,card_range] at sub
  change (T.card:ℝ) ≤ _
  rw [rho_apply,Nat.count_eq_card_filter_range]
  calc _ ≤ ((n/q : ℕ)+1 : ℝ)*R.card := by exact_mod_cast sub
       _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add_left Nat.cast_div_le _) (Nat.cast_nonneg _)

/-- Total p-adic valuation, summing over positive exponents before summing over k. -/
theorem prime_weight (f : ℤ[X]) (p n H : ℕ) (hp : p.Prime) (hH : 0 < H)
    (hsize : ∀ k ∈ Icc 1 n, 0 < (f.eval (k:ℤ)).natAbs ∧ (f.eval (k:ℤ)).natAbs ≤ H)
    (b : ℝ) (hb : 0 ≤ b) (roots : ∀ j : ℕ, 0 < j → rho f (p^j) ≤ b) :
    (∑ k ∈ Icc 1 n, ((f.eval (k:ℤ)).natAbs.factorization p : ℝ)) * Real.log p ≤
      b * (n*Real.log p/((p:ℝ)-1)+Real.log H) := by
  let J := Nat.log p H
  have expcount (k : ℕ) (hk : k ∈ Icc 1 n) :
      ((f.eval (k:ℤ)).natAbs.factorization p : ℝ) =
        ∑ j ∈ Icc 1 J, if ((p^j:ℕ):ℤ) ∣ f.eval (k:ℤ) then (1:ℝ) else 0 := by
    have Hlt := (hsize k hk).2.trans_lt (Nat.lt_pow_succ_log_self hp.one_lt H)
    have v := Nat.factorization_eq_card_pow_dvd_of_lt hp (hsize k hk).1 Hlt
    have sets : (Ico 1 (J+1)).filter (fun j => p^j ∣ (f.eval (k:ℤ)).natAbs) =
        (Icc 1 J).filter (fun j => ((p^j:ℕ):ℤ) ∣ f.eval (k:ℤ)) := by
      ext j
      simp only [mem_filter,mem_Ico,mem_Icc,Nat.lt_succ_iff]
      rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    rw [v,sets,←sum_filter]
    simp
  have block (j : ℕ) (hj : j ∈ Icc 1 J) :
      (∑ k ∈ Icc 1 n, if ((p^j:ℕ):ℤ) ∣ f.eval (k:ℤ) then (1:ℝ) else 0) ≤
        (n/(p:ℝ)^j+1)*b := by
    rw [←sum_filter]
    simp only [sum_const,nsmul_eq_mul,mul_one]
    have h := count_mod f n (p^j) (pow_pos hp.pos _)
    calc _ ≤ (n/((p^j:ℕ):ℝ)+1)*rho f (p^j) := h
         _ = (n/(p:ℝ)^j+1)*rho f (p^j) := by rw [Nat.cast_pow]
         _ ≤ _ := by gcongr; exact roots j (mem_Icc.mp hj).1
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have geom (z : ℕ) : (∑ j ∈ Icc 1 z, 1/(p:ℝ)^j) ≤ 1/((p:ℝ)-1) := by
    have exactSum (t : ℕ) : ((p:ℝ)-1)*(∑ j ∈ Icc 1 t, 1/(p:ℝ)^j) =
        1-1/(p:ℝ)^t := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [sum_Icc_succ_top (by omega : 1 ≤ t+1),mul_add,ih,pow_succ]
        field_simp
        ring
    apply (le_div_iff₀ (by linarith)).mpr
    rw [mul_comm,exactSum]
    linarith [show 0 ≤ 1/(p:ℝ)^z by positivity]
  have sum_bound : (∑ k ∈ Icc 1 n, ((f.eval (k:ℤ)).natAbs.factorization p : ℝ)) ≤
      b*(n/((p:ℝ)-1)+J) := by
    rw [sum_congr rfl expcount,sum_comm]
    refine (sum_le_sum block).trans ?_
    rw [←sum_mul,sum_add_distrib]
    simp only [div_eq_mul_inv,←mul_sum,sum_const,Nat.card_Icc,Nat.add_sub_cancel,
      nsmul_eq_mul,mul_one]
    rw [mul_comm b]
    gcongr
    simpa only [one_div] using geom J
  have logJ : (J:ℝ)*Real.log p ≤ Real.log H := by
    have h := Nat.pow_log_le_self p hH.ne'
    have hc : (p:ℝ)^J ≤ H := by exact_mod_cast h
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hc
  have h := mul_le_mul_of_nonneg_right sum_bound (Real.log_natCast_nonneg p)
  refine h.trans ?_
  calc b*(n/((p:ℝ)-1)+J)*Real.log p =
        b*(n*Real.log p/((p:ℝ)-1)+J*Real.log p) := by ring
       _ ≤ _ := by gcongr

/-- Finite Euler estimate. The error for complete prime-power periods is bounded
by the contribution of the finitely many ramified primes. Incomplete periods
cost one polynomial-height logarithm per prime. -/
theorem finite (f : ℤ[X]) (hf : Irreducible f) (hd : f.natDegree ≠ 0) :
    ∃ U E : ℝ, 0 ≤ U ∧ 0 ≤ E ∧ ∀ B n H : ℕ, 0 < H →
      (∀ k ∈ Icc 1 n, 0 < (f.eval (k:ℤ)).natAbs ∧ (f.eval (k:ℤ)).natAbs ≤ H) →
      (∑ k ∈ Icc 1 n, Real.log (Split976.small B (f.eval (k:ℤ)).natAbs)) ≤
        n*((∑ p ∈ Nat.primesLE B, rho f p * (Real.log p / ((p:ℝ)-1)))+E) +
          (Nat.primeCounting B:ℝ)*U*Real.log H := by
  obtain ⟨U,hU,hu⟩ := CoeffBound975.roots_uniform f hf hd
  let D := (f.resultant f.derivative).natAbs
  have hD : D ≠ 0 := Int.natAbs_ne_zero.mpr (Local975.resultant_nonzero f hf hd)
  let w (p : ℕ) := Real.log p / ((p:ℝ)-1)
  have wpos (p : ℕ) (hp : p.Prime) : 0 ≤ w p :=
    div_nonneg (Real.log_natCast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hp.one_le))
  let E := ∑ p ∈ D.primeFactors,U*w p
  refine ⟨U,E,hU,sum_nonneg (fun p hp => mul_nonneg hU (wpos _ (Nat.prime_of_mem_primeFactors hp))),
    fun B n H hH hsize => ?_⟩
  let bad (p : ℕ) := if p ∈ D.primeFactors then U*w p else 0
  have each (p : ℕ) (hp : p ∈ B.primesLE) :
      (∑ k ∈ Icc 1 n, ((f.eval (k:ℤ)).natAbs.factorization p : ℝ)*Real.log p) ≤
        (n:ℝ)*(rho f p*w p+bad p)+U*Real.log H := by
    rw [←sum_mul]
    have pp := Nat.prime_of_mem_primesLE hp
    have hr : 0 ≤ rho f p := Nat.cast_nonneg _
    have wur := wpos p pp
    have wh : (n:ℝ)*Real.log p/((p:ℝ)-1) = n*w p := by dsimp [w]; ring
    by_cases hbad : p ∈ D.primeFactors
    · have z := prime_weight f p n H pp hH hsize U hU (fun j _ =>
        (le_abs_self _).trans (hu p pp j))
      rw [wh] at z
      simpa only [bad,if_pos hbad] using z.trans (show U*(n*w p+Real.log H) ≤
        n*(rho f p*w p+U*w p)+U*Real.log H by
          nlinarith only [mul_nonneg (Nat.cast_nonneg n) (mul_nonneg hr wur)])
    · have good : ¬ (p:ℤ) ∣ f.resultant f.derivative := fun hpD =>
        hbad (Nat.mem_primeFactors.mpr ⟨pp,Int.natAbs_dvd_natAbs.mpr hpD,hD⟩)
      have heq (j : ℕ) (hj : 0 < j) : rho f (p^j) = rho f p := by
        simp only [rho_apply]
        rw [Local975.hensel f hd p pp good j hj]
      have z := prime_weight f p n H pp hH hsize (rho f p) hr (fun j hj => (heq j hj).le)
      rw [wh] at z
      have hpU : rho f p ≤ U := (le_abs_self _).trans (by simpa using hu p pp 1)
      simpa only [bad,if_neg hbad,add_zero] using z.trans (show
        rho f p*(n*w p+Real.log H) ≤ n*(rho f p*w p)+U*Real.log H by
          nlinarith only [mul_nonneg (sub_nonneg.mpr hpU) (Real.log_natCast_nonneg H)])
  have badsum : (∑ p ∈ Nat.primesLE B,bad p) ≤ E := by
    dsimp only [bad]
    rw [←sum_filter]
    apply sum_le_sum_of_subset_of_nonneg (fun p h => (mem_filter.mp h).2)
    exact fun p hp _ => mul_nonneg hU (wpos _ (Nat.prime_of_mem_primeFactors hp))
  simp_rw [log_small]
  rw [sum_comm]
  refine (sum_le_sum each).trans ?_
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,Nat.primesLE_card_eq_primeCounting]
  dsimp only [w] at *
  nlinarith only [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr badsum)]

/-- An irreducible polynomial of degree at least two never vanishes on
integers, and its values on the interval have polynomial height. -/
theorem height (f : ℤ[X]) (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    ∃ S : ℕ, 0 < S ∧ ∀ k n : ℕ, 1 ≤ k → k ≤ n →
      0 < (f.eval (k:ℤ)).natAbs ∧ (f.eval (k:ℤ)).natAbs ≤ S*n^f.natDegree := by
  let s := ∑ i ∈ range (f.natDegree+1),(f.coeff i).natAbs
  refine ⟨s+1,by omega,fun k n hk hkn => ⟨Int.natAbs_pos.mpr ?_,?_⟩⟩
  · intro hz
    have ass := (irreducible_X_sub_C (k:ℤ)).associated_of_dvd hf (dvd_iff_isRoot.mpr hz)
    have de := natDegree_le_of_dvd ass.symm.dvd (X_sub_C_ne_zero (k:ℤ))
    rw [natDegree_X_sub_C] at de
    omega
  · rw [eval_eq_sum_range]
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc _ ≤ ∑ i ∈ range (f.natDegree+1),(f.coeff i).natAbs*n^f.natDegree :=
              sum_le_sum (fun i hi => by
                rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
                exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hkn i).trans
                  (Nat.pow_le_pow_right (by omega) (by have := mem_range.mp hi; omega))))
         _ ≤ _ := by rw [←sum_mul]; exact Nat.mul_le_mul_right _ (Nat.le_succ s)

theorem reduce (f : ℤ[X]) (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (mertens : ∃ A : ℝ, ∀ᶠ n : ℕ in atTop, (∑ p ∈ Nat.primesLE n,
      rho f p * (Real.log p / ((p:ℝ)-1))) ≤ Real.log n + A)
    (C : ℕ) (hC : 1 ≤ C) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      (∑ k ∈ Icc 1 n, Real.log (Split976.small (C*n) (f.eval (k:ℤ)).natAbs)) ≤
        (n:ℝ)*Real.log n + K*n := by
  obtain ⟨U,E,hU,_,fin⟩ := finite f hf (by omega)
  obtain ⟨S,hS,size⟩ := height f hf hd
  obtain ⟨A,ha⟩ := mertens
  have top : Tendsto (fun n : ℕ => C*n) atTop atTop := tendsto_atTop.2 fun z =>
    (eventually_ge_atTop z).mono fun n hn =>
      hn.trans (Nat.le_mul_of_pos_left n (by omega))
  have piev := (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one).filter_mono
    (tendsto_natCast_atTop_atTop.comp top)
  refine ⟨Real.log C+A+E+(Real.log 4+1)*C*U*(f.natDegree+1),?_⟩
  filter_upwards [top.eventually ha,piev,eventually_ge_atTop S,eventually_ge_atTop 2] with
    n hm hpi hSn hn
  have cn : n ≤ C*n := Nat.le_mul_of_pos_left n (by omega)
  have hSpos : (0:ℝ)<S := by exact_mod_cast hS
  have hnpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hCpos : (0:ℝ)<C := by exact_mod_cast (show 0<C by omega)
  have lpos : 0 < Real.log (C*n : ℕ) := Real.log_pos (by exact_mod_cast (show 1<C*n by omega))
  have hpi' : (Nat.primeCounting (C*n):ℝ)*Real.log (C*n:ℕ) ≤ (Real.log 4+1)*(C*n:ℕ) := by
    apply (le_div_iff₀ lpos).mp
    change (⌊((C*n:ℕ):ℝ)⌋₊.primeCounting:ℝ) ≤
      (Real.log 4+1)*((C*n:ℕ):ℝ)/Real.log (C*n:ℕ) at hpi
    simpa only [Nat.floor_natCast] using hpi
  have lh : Real.log (S*n^f.natDegree : ℕ) ≤ ((f.natDegree:ℝ)+1)*Real.log (C*n:ℕ) := by
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul hSpos.ne' (pow_ne_zero _ hnpos.ne'),Real.log_pow]
    have a := Real.log_le_log hSpos (by exact_mod_cast (hSn.trans cn) : (S:ℝ) ≤ (C*n:ℕ))
    have b := Real.log_le_log hnpos (by exact_mod_cast cn : (n:ℝ) ≤ (C*n:ℕ))
    linarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg f.natDegree)]
  have pe : (Nat.primeCounting (C*n):ℝ)*U*Real.log (S*n^f.natDegree:ℕ) ≤
      ((Real.log 4+1)*C*U*(f.natDegree+1))*n := by
    refine (mul_le_mul_of_nonneg_left lh (mul_nonneg (Nat.cast_nonneg _) hU)).trans ?_
    push_cast at hpi' ⊢
    nlinarith only [mul_le_mul_of_nonneg_right hpi'
      (mul_nonneg hU (by positivity : (0:ℝ) ≤ f.natDegree+1))]
  have z := fin (C*n) n (S*n^f.natDegree) (by positivity)
    (fun k hk => size k n (mem_Icc.mp hk).1 (mem_Icc.mp hk).2)
  change (∑ p ∈ (C*n).primesLE, _) ≤ Real.log (C*n:ℕ)+A at hm
  rw [Nat.cast_mul,Real.log_mul hCpos.ne' hnpos.ne'] at hm
  linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)]

/-- Replacing p by p−1 in the denominators costs only a bounded sum, because
log(p)/(p(p−1)) is dominated by 4/p^(3/2). -/
theorem shift (f : ℤ[X]) (hf : Irreducible f) (hd : f.natDegree ≠ 0) :
    ∃ T : ℝ, ∀ N : ℕ,
      (∑ p ∈ N.primesLE, rho f p * (Real.log p/((p:ℝ)-1))) ≤
        (∑ p ∈ N.primesLE, rho f p * (Real.log p/(p:ℝ))) + T := by
  obtain ⟨U,hU,hu⟩ := CoeffBound975.roots_uniform f hf hd
  let g (p : ℕ) := 1/(p:ℝ)^(3/2:ℝ)
  have gs : Summable g := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  refine ⟨(4*U)*∑' p : ℕ,g p,fun N => ?_⟩
  have leTerm (p : ℕ) (hp : p∈N.primesLE) : rho f p*(Real.log p/((p:ℝ)-1)) ≤
      rho f p*(Real.log p/(p:ℝ))+4*U*g p := by
    have pp := Nat.prime_of_mem_primesLE hp
    have p2 : (2:ℝ) ≤ p := by exact_mod_cast pp.two_le
    have p0 : (0:ℝ) < p := by linarith
    have p1 : (0:ℝ) < (p:ℝ)-1 := by linarith
    have id : Real.log p/((p:ℝ)-1) = Real.log p/p + Real.log p/((p:ℝ)*(p-1)) := by
      field_simp; ring
    have frac : Real.log p/((p:ℝ)*(p-1)) ≤ 4*g p := by
      have a := Real.log_natCast_le_rpow_div p (by norm_num : (0:ℝ)<1/2)
      have half : (p:ℝ)^(1/2:ℝ)*(p:ℝ)^(3/2:ℝ) = (p:ℝ)^2 := by
        rw [←Real.rpow_add p0]; norm_num
      have h := mul_le_mul_of_nonneg_right a (Real.rpow_nonneg p0.le (3/2))
      dsimp only [g]
      rw [mul_one_div,div_le_div_iff₀ (mul_pos p0 p1) (Real.rpow_pos_of_pos p0 _)]
      nlinarith only [h,half,mul_nonneg p0.le (sub_nonneg.mpr p2)]
    rw [id,mul_add]
    apply add_le_add_right
    have hru : rho f p ≤ U := (le_abs_self _).trans (by simpa using hu p pp 1)
    calc _ ≤ U*(4*g p) := mul_le_mul hru frac (by positivity) hU
         _ = _ := by ring
  refine (sum_le_sum leTerm).trans ?_
  rw [sum_add_distrib,←mul_sum]
  gcongr
  exact gs.sum_le_tsum _ (fun p _ => by dsimp [g]; positivity)

/-- The only analytic input is the sharp, additive-error Mertens estimate on
the distinct root-ideals with prime norm up to n. -/
theorem of_mertens (f : ℤ[X]) (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (mertens : ∃ A : ℝ, ∀ᶠ n : ℕ in atTop, (∑ p ∈ Nat.primesLE n,
      rho f p * (Real.log p / (p:ℝ))) ≤ Real.log n + A)
    (C : ℕ) (hC : 1 ≤ C) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      (∑ k ∈ Icc 1 n, Real.log (Split976.small (C*n) (f.eval (k:ℤ)).natAbs)) ≤
        (n:ℝ)*Real.log n + K*n := by
  apply reduce f hf hd _ C hC
  obtain ⟨A,ha⟩ := mertens
  obtain ⟨T,ht⟩ := shift f hf (by omega)
  refine ⟨A+T,?_⟩
  filter_upwards [ha] with n hn
  linarith [ht n]

end OMA.Small976

namespace OMA.Small976
open Finset Filter Polynomial RootsEuler975

/-- The portion supported on primes strictly between n and Cn is already O(n),
without any sharp Mertens hypothesis. -/
theorem medium (f : ℤ[X]) (hf : Irreducible f) (hd : 2 ≤ f.natDegree) (C : ℕ) (hC : 1 ≤ C) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop,
      (∑ k ∈ Icc 1 n, Real.log (Split976.small (C*n) (f.eval (k:ℤ)).natAbs)) ≤
      (∑ k ∈ Icc 1 n, Real.log (Split976.small n (f.eval (k:ℤ)).natAbs)) + K*n := by
  obtain ⟨U,hU,hu⟩ := CoeffBound975.roots_uniform f hf (by omega)
  obtain ⟨S,hS,size⟩ := height f hf hd
  let D := U*((f.natDegree:ℝ)+2)
  have hD : 0 ≤ D := mul_nonneg hU (by positivity)
  refine ⟨(Real.log 4+1)*C*D,?_⟩
  have top : Tendsto (fun n : ℕ => ((C*n:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun z : ℕ =>
      (eventually_ge_atTop z).mono fun n hn => hn.trans
        (Nat.le_mul_of_pos_left n (by omega)))
  filter_upwards [top.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one),
    eventually_ge_atTop S,eventually_ge_atTop 2] with n hpi hSn hn
  let N := C*n
  have hnN : n ≤ N := Nat.le_mul_of_pos_left n (by omega)
  have npos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have spos : (0:ℝ) < S := by exact_mod_cast hS
  have logN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have piN : (N.primeCounting:ℝ)*Real.log N ≤ (Real.log 4+1)*N := by
    apply (le_div_iff₀ logN).mp
    change (⌊(N:ℝ)⌋₊.primeCounting:ℝ) ≤ (Real.log 4+1)*N/Real.log N at hpi
    simpa only [Nat.floor_natCast] using hpi
  let H := S*n^f.natDegree
  have heightN : Real.log H ≤ ((f.natDegree:ℝ)+1)*Real.log N := by
    change Real.log ((S*n^f.natDegree:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul spos.ne' (pow_ne_zero _ npos.ne'),Real.log_pow]
    have a := Real.log_le_log spos (by exact_mod_cast (hSn.trans hnN) : (S:ℝ) ≤ N)
    have b := Real.log_le_log npos (by exact_mod_cast hnN : (n:ℝ) ≤ N)
    linarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg f.natDegree)]
  let W := fun p : ℕ => ∑ k ∈ Icc 1 n, ((f.eval (k:ℤ)).natAbs.factorization p : ℝ)*Real.log p
  have localWeight (p : ℕ) (hp : p∈N.primesLE\n.primesLE) : W p ≤ D*Real.log N := by
    obtain ⟨hpN,hpn⟩ := mem_sdiff.mp hp
    obtain ⟨hpN,pp⟩ := Nat.mem_primesLE.mp hpN
    have np : n<p := lt_of_not_ge (fun h => hpn (Nat.mem_primesLE.mpr ⟨h,pp⟩))
    have one : (1:ℝ) < p := by exact_mod_cast pp.one_lt
    have num : (n:ℝ) ≤ (p:ℝ)-1 := by
      have e : (n:ℝ)+1 ≤ p := by exact_mod_cast np
      linarith
    have first : n*Real.log p/((p:ℝ)-1) ≤ Real.log N := by
      refine le_trans (b:=Real.log p) ((div_le_iff₀ (by linarith)).mpr ?_)
        (Real.log_le_log (by linarith) (by exact_mod_cast hpN))
      nlinarith only [mul_le_mul_of_nonneg_right num (Real.log_natCast_nonneg p)]
    have est := prime_weight f p n H pp (Nat.mul_pos hS (pow_pos (by omega) _))
      (fun k hk => size k n (mem_Icc.mp hk).1 (mem_Icc.mp hk).2) U hU
      (fun j _ => (le_abs_self _).trans (hu p pp j))
    dsimp only [W,D]
    rw [←sum_mul]
    refine est.trans ((mul_le_mul_of_nonneg_left (add_le_add first heightN) hU).trans ?_)
    ring_nf
    exact le_rfl
  have QP := Nat.primesLE_mono hnN
  have total (b : ℕ) : (∑ k ∈ Icc 1 n,Real.log (Split976.small b (f.eval (k:ℤ)).natAbs)) =
      ∑ p ∈ b.primesLE,W p := by simp_rw [log_small]; rw [sum_comm]
  rw [total,total,←sum_sdiff QP]
  apply add_le_of_le_sub_left
  have delta := (sum_le_sum localWeight).trans (sum_le_sum_of_subset_of_nonneg
    (sdiff_subset (s:=N.primesLE) (t:=n.primesLE)) (fun p _ _ => mul_nonneg hD logN.le))
  simp only [sum_const,nsmul_eq_mul,Nat.primesLE_card_eq_primeCounting] at delta
  have pif := mul_le_mul_of_nonneg_right piN hD
  dsimp [N] at pif
  push_cast at pif
  dsimp only [N] at delta ⊢
  push_cast at delta
  linarith

end OMA.Small976
end


/-
## Sharp Root-Weighted Mertens Lower Bound

We prove `log N - C ≤ ∑_{p ≤ N} ρ_f(p) log p / p` by averaging `log (absNorm (span {toInt θ v}))`
over the integer box `[1, t]^d` in two ways:
1. Fixing `v₁, …, v_{d-1}` and varying `v₀ ∈ [1, t]`, `Algebra.norm_eq_prod_embeddings` gives
   a product of `d` linear factors `|v₀ + σ(β)|`, yielding `≥ t^d (d log t - C₁)`.
2. Factoring `span {toInt θ v}` into prime ideals of `𝓞 K` and bounding the box occupancy of
   every prime-power ideal `P^k` uniformly via pigeonhole + companion-matrix rounding + dual
   shaved injection gives `≤ t^d (∑_{p ≤ K t^d} ρ_f(p) log p / p + C₂)`.
-/

section
namespace OMA.MertensLower976

open Finset Filter Polynomial Real NumberField Ideal
open scoped NumberField Classical

/-- For any real `r`, at most two integers satisfy `|k - r| < 1`. -/
lemma card_filter_abs_lt_one_le_two (t : ℕ) (r : ℝ) :
    ((Icc 1 (t : ℤ)).filter (fun k : ℤ => |(k : ℝ) - r| < 1)).card ≤ 2 := by
  have hsub : (Icc 1 (t : ℤ)).filter (fun k : ℤ => |(k : ℝ) - r| < 1) ⊆ ({⌊r⌋, ⌊r⌋ + 1} : Finset ℤ) := by
    intro k hk
    have hlt := (mem_filter.mp hk).2
    rw [abs_lt] at hlt
    have hfl1 : (⌊r⌋ : ℝ) ≤ r := Int.floor_le r
    have hfl2 : r < (⌊r⌋ : ℝ) + 1 := Int.lt_floor_add_one r
    have h1 : (⌊r⌋ : ℝ) - 1 < (k : ℝ) := by linarith
    have h2 : (k : ℝ) < (⌊r⌋ : ℝ) + 2 := by linarith
    have h1' : ⌊r⌋ - 1 < k := by exact_mod_cast h1
    have h2' : k < ⌊r⌋ + 2 := by exact_mod_cast h2
    simp only [mem_insert, mem_singleton]
    omega
  exact (card_le_card hsub).trans (card_le_two)

/-- Lower bound for `∑ k ∈ S, log |k - r|` when `S ⊆ ℤ` has all elements at distance `≥ 1` from `r`. -/
lemma sum_log_dist_ge_side_right (S : Finset ℤ) (r : ℝ)
    (hS : ∀ k ∈ S, r + 1 ≤ (k : ℝ)) :
    Real.log (S.card.factorial : ℝ) ≤ ∑ k ∈ S, Real.log |(k : ℝ) - r| := by
  let e := S.orderIsoOfFin rfl
  have hsum : ∑ k ∈ S, Real.log |(k : ℝ) - r| = ∑ i : Fin S.card, Real.log |(((e i : S) : ℤ) : ℝ) - r| := by
    rw [← Finset.sum_coe_sort S]
    exact (Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)).symm
  rw [hsum]
  have hfac : Real.log (S.card.factorial : ℝ) = ∑ i : Fin S.card, Real.log ((i.val + 1 : ℕ) : ℝ) := by
    rw [← Real.log_prod (fun i _ => by positivity), ← Nat.cast_prod]
    congr 1
    rw [Fin.prod_univ_eq_prod_range (fun j => j + 1)]
    have : ∏ j ∈ range S.card, (j + 1) = S.card.factorial := by
      induction S.card with
      | zero => simp
      | succ m ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]
    exact_mod_cast this.symm
  rw [hfac]
  apply Finset.sum_le_sum
  intro i _
  have hcard_pos : 0 < S.card := Nat.zero_lt_of_lt i.isLt
  have hmem0 : ((e ⟨0, hcard_pos⟩ : S) : ℤ) ∈ S := (e ⟨0, hcard_pos⟩).2
  have hstep_gen : ∀ (n : ℕ) (hn : n < S.card),
      ((e ⟨0, hcard_pos⟩ : S) : ℤ) + (n : ℤ) ≤ ((e ⟨n, hn⟩ : S) : ℤ) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ m ihm =>
      intro hn
      have hlt : ((e ⟨m, Nat.lt_of_succ_lt hn⟩ : S) : ℤ) < ((e ⟨m + 1, hn⟩ : S) : ℤ) :=
        e.strictMono (by simp [Fin.lt_def])
      have hprev := ihm (Nat.lt_of_succ_lt hn)
      push_cast
      omega
  have hstep : ((e ⟨0, hcard_pos⟩ : S) : ℤ) + (i.val : ℤ) ≤ ((e i : S) : ℤ) :=
    hstep_gen i.val i.isLt
  have hbase : r + 1 ≤ (((e ⟨0, hcard_pos⟩ : S) : ℤ) : ℝ) := hS _ hmem0
  have hdist : ((i.val + 1 : ℕ) : ℝ) ≤ (((e i : S) : ℤ) : ℝ) - r := by
    have hstepR : (((e ⟨0, hcard_pos⟩ : S) : ℤ) : ℝ) + (i.val : ℝ) ≤ (((e i : S) : ℤ) : ℝ) := by
      exact_mod_cast hstep
    push_cast
    linarith
  apply Real.log_le_log (by positivity)
  rw [abs_of_nonneg (by linarith)]
  exact hdist

lemma sum_log_dist_ge_side_left (S : Finset ℤ) (r : ℝ)
    (hS : ∀ k ∈ S, (k : ℝ) ≤ r - 1) :
    Real.log (S.card.factorial : ℝ) ≤ ∑ k ∈ S, Real.log |(k : ℝ) - r| := by
  let S' := S.image Neg.neg
  have hcard : S'.card = S.card := card_image_of_injective S neg_injective
  have h1 := sum_log_dist_ge_side_right S' (-r) (by
    intro k hk
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
    have := hS m hm
    push_cast; linarith)
  rw [hcard, Finset.sum_image (fun _ _ _ _ h => neg_injective h)] at h1
  refine h1.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  congr 1
  push_cast
  rw [← abs_neg]
  congr 1; ring

/-- Convexity inequality `a log a + b log b ≥ (a + b) log ((a + b) / 2)`. -/
lemma mul_log_add_mul_log_ge (a b : ℕ) :
    ((a + b : ℕ) : ℝ) * Real.log (((a + b : ℕ) : ℝ) / 2) ≤
      (a : ℝ) * Real.log (a : ℝ) + (b : ℝ) * Real.log (b : ℝ) := by
  by_cases ha : a = 0
  · subst ha; simp only [zero_add, Nat.cast_zero, zero_mul, Real.log_zero]
    by_cases hb : b = 0
    · subst hb; simp
    · have hb0 : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
      have hlog : Real.log ((b : ℝ) / 2) ≤ Real.log (b : ℝ) :=
        Real.log_le_log (by positivity) (by linarith)
      nlinarith
  · by_cases hb : b = 0
    · subst hb; simp only [add_zero, Nat.cast_zero, zero_mul, Real.log_zero]
      have ha0 : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
      have hlog : Real.log ((a : ℝ) / 2) ≤ Real.log (a : ℝ) :=
        Real.log_le_log (by positivity) (by linarith)
      nlinarith
    · have ha0 : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
      have hb0 : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
      set m : ℝ := ((a + b : ℕ) : ℝ) / 2
      have hm0 : 0 < m := by dsimp [m]; push_cast; linarith
      have hineq (x : ℝ) (hx : 0 < x) : x - m ≤ x * (Real.log x - Real.log m) := by
        have h1 : 1 - m / x ≤ Real.log (x / m) := by
          have := Real.add_one_le_exp (m / x - 1)
          have h2 : m / x ≤ Real.exp (m / x - 1) := by linarith
          have h3 := Real.log_le_log (by positivity) h2
          rw [Real.log_exp, Real.log_div hm0.ne' hx.ne'] at h3
          rw [Real.log_div hx.ne' hm0.ne']
          linarith
        rw [Real.log_div hx.ne' hm0.ne'] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 hx.le
        have hxne : x ≠ 0 := hx.ne'
        field_simp at hmul
        linarith
      have hA := hineq (a : ℝ) ha0
      have hB := hineq (b : ℝ) hb0
      have hsum : (a : ℝ) + (b : ℝ) = 2 * m := by dsimp [m]; push_cast; ring
      have hcast : ((a + b : ℕ) : ℝ) = (a : ℝ) + (b : ℝ) := by push_cast; rfl
      rw [hcast]
      linarith

/-- Lower bound for `∑ k ∈ S, log |k - r|` for a large subset `S ⊆ [1, t]` avoiding `(r - 1, r + 1)`. -/
lemma sum_log_dist_ge (t d : ℕ) (hd : 1 ≤ d) (ht : 4 * d + 2 ≤ t) (r : ℝ)
    (S : Finset ℤ) (hle : S.card ≤ t) (hcard : t ≤ S.card + 2 * d)
    (hS : ∀ k ∈ S, 1 ≤ |(k : ℝ) - r|) :
    (t : ℝ) * Real.log (t : ℝ) - (2 * (d : ℝ) + Real.log 4 + 1) * (t : ℝ) ≤
      ∑ k ∈ S, Real.log |(k : ℝ) - r| := by
  let S₁ := S.filter (fun k : ℤ => (k : ℝ) < r)
  let S₂ := S.filter (fun k : ℤ => ¬ (k : ℝ) < r)
  have hsplit : ∑ k ∈ S, Real.log |(k : ℝ) - r| =
      ∑ k ∈ S₁, Real.log |(k : ℝ) - r| + ∑ k ∈ S₂, Real.log |(k : ℝ) - r| :=
    (Finset.sum_filter_add_sum_filter_not S (fun k : ℤ => (k : ℝ) < r) _).symm
  have hcard_eq : S₁.card + S₂.card = S.card :=
    S.card_filter_add_card_filter_not (fun k : ℤ => (k : ℝ) < r)
  have hL := sum_log_dist_ge_side_left S₁ r (fun k hk => by
    have hm := mem_filter.mp hk
    have h1 := hS k hm.1
    rw [abs_of_neg (by linarith [hm.2])] at h1
    linarith)
  have hR := sum_log_dist_ge_side_right S₂ r (fun k hk => by
    have hm := mem_filter.mp hk
    have h1 := hS k hm.1
    have hge : r ≤ (k : ℝ) := not_lt.mp hm.2
    rw [abs_of_nonneg (by linarith)] at h1
    linarith)
  have hf1 := OMA.Growth976.log_factorial_ge S₁.card
  have hf2 := OMA.Growth976.log_factorial_ge S₂.card
  have hconv := mul_log_add_mul_log_ge S₁.card S₂.card
  rw [hcard_eq] at hconv
  have ht4 : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (show 4 ≤ t by omega)
  have ht_pos : (0 : ℝ) < t := by linarith
  have hS_ge : (t : ℝ) / 2 ≤ (S.card : ℝ) := by
    have : t ≤ 2 * S.card := by omega
    have hR' : (t : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast this
    linarith
  have hS_pos : (0 : ℝ) < S.card := by linarith
  have hS_le : (S.card : ℝ) ≤ (t : ℝ) := by exact_mod_cast hle
  have hsub : (t : ℝ) - 2 * (d : ℝ) ≤ (S.card : ℝ) := by
    have : (t : ℝ) ≤ (S.card : ℝ) + 2 * (d : ℝ) := by exact_mod_cast hcard
    linarith
  have hlog4 : Real.log ((t : ℝ) / 4) ≤ Real.log ((S.card : ℝ) / 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog4_nn : 0 ≤ Real.log ((t : ℝ) / 4) := Real.log_nonneg (by linarith)
  have hlog_div : Real.log ((t : ℝ) / 4) = Real.log (t : ℝ) - Real.log 4 :=
    Real.log_div ht_pos.ne' (by norm_num)
  have hlogt_le_t : Real.log (t : ℝ) ≤ (t : ℝ) := (Real.log_le_sub_one_of_pos ht_pos).trans (by linarith)
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hlog4_pos : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hS1S2 : (S₁.card : ℝ) + (S₂.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hcard_eq
  have hstep1 : ((t : ℝ) - 2 * (d : ℝ)) * Real.log ((t : ℝ) / 4) ≤ (S.card : ℝ) * Real.log ((S.card : ℝ) / 2) :=
    (mul_le_mul_of_nonneg_right hsub hlog4_nn).trans (mul_le_mul_of_nonneg_left hlog4 hS_pos.le)
  rw [hlog_div] at hstep1
  nlinarith [mul_le_mul_of_nonneg_left hlogt_le_t (show (0 : ℝ) ≤ 2 * (d : ℝ) by positivity),
    mul_nonneg (show (0 : ℝ) ≤ 2 * (d : ℝ) by positivity) hlog4_pos]

/-- Integral normalization of an irreducible integer polynomial is irreducible over `ℤ`. -/
lemma irreducible_integralNormalization (f : ℤ[X]) (hf : Irreducible f) (hd : 0 < f.natDegree) :
    Irreducible f.integralNormalization :=
  (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (f.monic_integralNormalization hf.ne_zero).isPrimitive).mpr
    (OMA.Field975.irreducible_normalization f hf hd)

lemma natDegree_integralNormalization_eq (f : ℤ[X]) (hf : Irreducible f) (hd : 0 < f.natDegree) :
    f.integralNormalization.natDegree = f.natDegree := by
  have hmon := f.monic_integralNormalization hf.ne_zero
  have hdegQ : (f.integralNormalization.map (Int.castRingHom ℚ)).natDegree = f.integralNormalization.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
  let a : ℚ := f.leadingCoeff
  have ha : a ≠ 0 := by dsimp [a]; exact_mod_cast leadingCoeff_ne_zero.mpr hf.ne_zero
  let : Invertible a := invertibleOfNonzero ha
  let e := Polynomial.algEquivCMulXAddC a 0
  have he : e (f.integralNormalization.map (Int.castRingHom ℚ)) =
      C (a ^ (f.natDegree - 1)) * f.map (Int.castRingHom ℚ) := by
    simp only [e, algEquivCMulXAddC_apply, map_zero, add_zero, ← comp_eq_aeval]
    ext j
    simp only [comp_C_mul_X_coeff, coeff_map, coeff_C_mul, Int.coe_castRingHom, a]
    rw [mul_comm ((f.leadingCoeff : ℚ) ^ _) _]
    exact_mod_cast f.integralNormalization_coeff_mul_leadingCoeff_pow j hd
  have h1 : (e (f.integralNormalization.map (Int.castRingHom ℚ))).natDegree =
      (f.integralNormalization.map (Int.castRingHom ℚ)).natDegree := by
    simp only [e, algEquivCMulXAddC_apply, map_zero, add_zero, ← comp_eq_aeval]
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ ha, mul_one]
  rw [he, Polynomial.natDegree_C_mul (pow_ne_zero _ ha),
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdegQ] at h1
  exact h1.symm

/-- Integer-coefficient evaluation into `𝓞 K` for a generator `θ : 𝓞 K`. -/
def toInt {K : Type*} [Field K] [NumberField K] (d : ℕ) (θ : 𝓞 K) : (Fin d → ℤ) →+ 𝓞 K where
  toFun v := ∑ i : Fin d, (v i : 𝓞 K) * θ ^ i.val
  map_zero' := by simp
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]

@[simp] lemma toInt_apply {K : Type*} [Field K] [NumberField K] (d : ℕ) (θ : 𝓞 K) (v : Fin d → ℤ) :
    toInt d θ v = ∑ i : Fin d, (v i : 𝓞 K) * θ ^ i.val := rfl

lemma toInt_T {K : Type*} [Field K] [NumberField K] (g : ℤ[X]) (hg : g.Monic) (θ : 𝓞 K)
    (hθ : g.eval₂ (Int.castRingHom (𝓞 K)) θ = 0) (v : Fin g.natDegree → ℤ) :
    toInt g.natDegree θ (OMA.Companion975.T g v) = θ * toInt g.natDegree θ v := by
  have h := OMA.Companion975.eval_T g θ hθ v
  simpa [toInt, OMA.Companion975.vEval, hg.leadingCoeff] using h

lemma toInt_iterate {K : Type*} [Field K] [NumberField K] (g : ℤ[X]) (hg : g.Monic) (θ : 𝓞 K)
    (hθ : g.eval₂ (Int.castRingHom (𝓞 K)) θ = 0) (v : Fin g.natDegree → ℤ) (j : ℕ) :
    toInt g.natDegree θ ((OMA.Companion975.T g)^[j] v) = θ ^ j * toInt g.natDegree θ v := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', toInt_T g hg θ hθ, ih, pow_succ']
    ring

lemma norm_toInt_eq_det {f : ℤ[X]} (hf : Irreducible f) (hd : 0 < f.natDegree)
    [Fact (Irreducible (OMA.Field975.definingPolynomial f))]
    (θ : 𝓞 (OMA.Field975.canonicalField f))
    (hθval : (θ : OMA.Field975.canonicalField f) = AdjoinRoot.root (OMA.Field975.definingPolynomial f))
    (v : Fin f.integralNormalization.natDegree → ℤ) :
    Algebra.norm ℤ (toInt f.integralNormalization.natDegree θ v) =
      (OMA.Companion975.matrix f.integralNormalization v).det := by
  classical
  let g := f.integralNormalization
  let F := OMA.Field975.definingPolynomial f
  let K := OMA.Field975.canonicalField f
  have hg_mon : g.Monic := f.monic_integralNormalization hf.ne_zero
  have hirr : Irreducible F := OMA.Field975.irreducible_normalization f hf hd
  have hdegF : F.natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective g
  have hθroot : g.eval₂ (Int.castRingHom (𝓞 K)) θ = 0 := by
    apply Subtype.ext
    change (algebraMap (𝓞 K) K) (g.eval₂ (Int.castRingHom (𝓞 K)) θ) = 0
    rw [Polynomial.hom_eval₂]
    have hcomp : (algebraMap (𝓞 K) K).comp (Int.castRingHom (𝓞 K)) =
        (AdjoinRoot.of F).comp (Int.castRingHom ℚ) := Subsingleton.elim _ _
    rw [hcomp, ← Polynomial.eval₂_map]
    change Polynomial.eval₂ (AdjoinRoot.of F) (θ : K) (g.map (Int.castRingHom ℚ)) = 0
    rw [hθval]
    exact AdjoinRoot.eval₂_root F
  let pb := AdjoinRoot.powerBasis hirr.ne_zero
  let b : Module.Basis (Fin g.natDegree) ℚ K := pb.basis.reindex (finCongr hdegF)
  have hb_apply (i : Fin g.natDegree) : b i = (θ : K) ^ i.val := by
    simp [b, pb, AdjoinRoot.powerBasis_gen, hθval]
    rfl
  have hmat : Algebra.leftMulMatrix b ((toInt g.natDegree θ v : 𝓞 K) : K) =
      (OMA.Companion975.matrix g v).map (Int.castRingHom ℚ) := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.map_apply, Int.coe_castRingHom]
    have hmul : ((toInt g.natDegree θ v : 𝓞 K) : K) * b j =
        ∑ k : Fin g.natDegree, ((OMA.Companion975.matrix g v k j : ℤ) : ℚ) • b k := by
      rw [hb_apply j, mul_comm]
      have hit := congrArg (algebraMap (𝓞 K) K) (toInt_iterate g hg_mon θ hθroot v j.val)
      simp only [map_mul, map_pow] at hit
      rw [← hit]
      simp only [toInt_apply, map_sum, map_mul, map_intCast, map_pow, OMA.Companion975.matrix]
      apply Finset.sum_congr rfl
      intro k _
      rw [hb_apply k, Algebra.smul_def, map_intCast]
    rw [hmul, map_sum]
    simp [b.repr_self, Finsupp.single_apply]
  have hnormQ : ((Algebra.norm ℤ (toInt g.natDegree θ v) : ℤ) : ℚ) =
      ((OMA.Companion975.matrix g v).det : ℚ) := by
    have h1 := Algebra.coe_norm_int (toInt g.natDegree θ v)
    change ((Algebra.norm ℤ (toInt g.natDegree θ v) : ℤ) : ℚ) =
      Algebra.norm ℚ ((toInt g.natDegree θ v : 𝓞 K) : K) at h1
    rw [h1, Algebra.norm_eq_matrix_det b, hmat]
    exact (RingHom.map_det (Int.castRingHom ℚ) (OMA.Companion975.matrix g v)).symm
  exact_mod_cast hnormQ

/-- Way 1: lower bound on the sum of `log (absNorm (span {toInt θ v}))` over `[1, t]^d`. -/
lemma box_norm_lower (f : ℤ[X]) (hf : Irreducible f) (hd : 0 < f.natDegree)
    [Fact (Irreducible (OMA.Field975.definingPolynomial f))]
    (θ : 𝓞 (OMA.Field975.canonicalField f))
    (_hθval : (θ : OMA.Field975.canonicalField f) = AdjoinRoot.root (OMA.Field975.definingPolynomial f)) :
    ∃ C₁ : ℝ, ∀ t : ℕ, 4 * f.integralNormalization.natDegree + 2 ≤ t →
      (t : ℝ) ^ f.integralNormalization.natDegree *
        ((f.integralNormalization.natDegree : ℝ) * Real.log (t : ℝ) - C₁) ≤
      ∑ v ∈ OMA.Occupancy976.box f.integralNormalization.natDegree t,
        Real.log (Ideal.absNorm (Ideal.span {toInt f.integralNormalization.natDegree θ v}) : ℝ) := by
  classical
  let g := f.integralNormalization
  let d := g.natDegree
  let K := OMA.Field975.canonicalField f
  have hd_eq : d = f.natDegree := natDegree_integralNormalization_eq f hf hd
  have hd_pos : 0 < d := hd_eq ▸ hd
  have hg_irr : Irreducible g := irreducible_integralNormalization f hf hd
  have hfinrank : Module.finrank ℚ K = d := by
    have hirr := OMA.Field975.irreducible_normalization f hf hd
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank]
    exact Polynomial.natDegree_map_eq_of_injective Int.cast_injective g
  have hcard_emb : Fintype.card (K →ₐ[ℚ] ℂ) = d := by
    rw [AlgHom.card ℚ K ℂ, hfinrank]
  refine ⟨(d : ℝ) * (2 * (d : ℝ) + Real.log 4 + 1), fun t ht => ?_⟩
  let tailIdx := {i : Fin d // i ≠ ⟨0, hd_pos⟩}
  let tailBox : Finset (tailIdx → ℤ) := Fintype.piFinset (fun _ : tailIdx => Icc 1 (t : ℤ))
  let glue : ℤ × (tailIdx → ℤ) → (Fin d → ℤ) := fun p i =>
    if h : i = ⟨0, hd_pos⟩ then p.1 else p.2 ⟨i, h⟩
  have hbij : ∑ v ∈ OMA.Occupancy976.box d t,
        Real.log (Ideal.absNorm (Ideal.span {toInt d θ v}) : ℝ) =
      ∑ u ∈ tailBox, ∑ v₀ ∈ Icc 1 (t : ℤ),
        Real.log (Ideal.absNorm (Ideal.span {toInt d θ (glue (v₀, u))}) : ℝ) := by
    rw [← Finset.sum_product']
    symm
    apply Finset.sum_bij (fun p _ => glue (p.2, p.1))
    · intro p hp
      obtain ⟨hu, hv₀⟩ := mem_product.mp hp
      rw [OMA.Occupancy976.mem_box]
      intro i
      dsimp only [glue]
      split_ifs with hi
      · exact mem_Icc.mp hv₀
      · exact mem_Icc.mp (Fintype.mem_piFinset.mp hu ⟨i, hi⟩)
    · intro p₁ _ p₂ _ heq
      apply Prod.ext
      · funext j
        have h := congrFun heq j.1
        simp only [glue, dif_neg j.2] at h
        exact h
      · have h := congrFun heq ⟨0, hd_pos⟩
        simp only [glue, dif_pos rfl] at h
        exact h
    · intro v hv
      refine ⟨(fun j => v j.1, v ⟨0, hd_pos⟩), ?_, ?_⟩
      · refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun j => mem_Icc.mpr
          (OMA.Occupancy976.mem_box.mp hv j.1)), mem_Icc.mpr (OMA.Occupancy976.mem_box.mp hv _)⟩
      · funext i
        dsimp only [glue]
        split_ifs with hi
        · rw [hi]
        · rfl
    · intro _ _; rfl
  rw [hbij]
  have htail_card : (tailBox.card : ℝ) = (t : ℝ) ^ (d - 1) := by
    have hcard_idx : Fintype.card tailIdx = d - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    simp [tailBox, Fintype.card_piFinset, Int.card_Icc, hcard_idx]
  have hper_u : ∀ u ∈ tailBox,
      (t : ℝ) * ((d : ℝ) * Real.log (t : ℝ) - (d : ℝ) * (2 * (d : ℝ) + Real.log 4 + 1)) ≤
      ∑ v₀ ∈ Icc 1 (t : ℤ),
        Real.log (Ideal.absNorm (Ideal.span {toInt d θ (glue (v₀, u))}) : ℝ) := by
    intro u hu
    let β : K := ∑ i ∈ univ.erase ⟨0, hd_pos⟩,
      ((glue (0, u) i : ℤ) : K) * (θ : K) ^ i.val
    let bad : Finset ℤ := (univ : Finset (K →ₐ[ℚ] ℂ)).biUnion
      (fun σ => (Icc 1 (t : ℤ)).filter (fun v₀ : ℤ => |(v₀ : ℝ) - (-(σ β).re)| < 1))
    let good : Finset ℤ := Icc 1 (t : ℤ) \ bad
    have hbad_card : bad.card ≤ 2 * d := by
      calc bad.card ≤ ∑ σ ∈ (univ : Finset (K →ₐ[ℚ] ℂ)),
            ((Icc 1 (t : ℤ)).filter (fun v₀ : ℤ => |(v₀ : ℝ) - (-(σ β).re)| < 1)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _σ ∈ (univ : Finset (K →ₐ[ℚ] ℂ)), 2 :=
            Finset.sum_le_sum fun σ _ => card_filter_abs_lt_one_le_two t (-(σ β).re)
        _ = 2 * d := by simp [hcard_emb, mul_comm]
    have hgood_le : good.card ≤ t := by
      have : good.card ≤ (Icc 1 (t : ℤ)).card := card_le_card sdiff_subset
      simpa [Int.card_Icc] using this
    have hgood_ge : t ≤ good.card + 2 * d := by
      have h1 : (Icc 1 (t : ℤ)).card ≤ good.card + bad.card := by
        have hsd : good.card + (Icc 1 (t : ℤ) ∩ bad).card = (Icc 1 (t : ℤ)).card :=
          card_sdiff_add_card_inter (Icc 1 (t : ℤ)) bad
        have hinter : (Icc 1 (t : ℤ) ∩ bad).card ≤ bad.card := card_le_card inter_subset_right
        omega
      simp only [Int.card_Icc] at h1
      omega
    have hgood_mem : ∀ v₀ ∈ good, ∀ σ : K →ₐ[ℚ] ℂ, 1 ≤ |(v₀ : ℝ) - (-(σ β).re)| := by
      intro v₀ hv₀ σ
      obtain ⟨hv_icc, hv_nbad⟩ := mem_sdiff.mp hv₀
      by_contra! hlt
      exact hv_nbad (mem_biUnion.mpr ⟨σ, mem_univ σ, mem_filter.mpr ⟨hv_icc, hlt⟩⟩)
    have hterm_ge : ∀ v₀ ∈ good,
        ∑ σ : K →ₐ[ℚ] ℂ, Real.log |(v₀ : ℝ) - (-(σ β).re)| ≤
          Real.log (Ideal.absNorm (Ideal.span {toInt d θ (glue (v₀, u))}) : ℝ) := by
      intro v₀ hv₀
      have hglue_box : glue (v₀, u) ∈ OMA.Occupancy976.box d t := by
        rw [OMA.Occupancy976.mem_box]
        intro i; dsimp only [glue]
        split_ifs with hi
        · exact mem_Icc.mp (mem_sdiff.mp hv₀).1
        · exact mem_Icc.mp (Fintype.mem_piFinset.mp hu ⟨i, hi⟩)
      have hvalK : ((toInt d θ (glue (v₀, u)) : 𝓞 K) : K) = (v₀ : K) + β := by
        change (algebraMap (𝓞 K) K) (toInt d θ (glue (v₀, u))) = (v₀ : K) + β
        simp only [toInt_apply, map_sum, map_mul, map_intCast, map_pow]
        rw [← Finset.add_sum_erase _ _ (mem_univ (⟨0, hd_pos⟩ : Fin d))]
        simp only [glue, dif_pos rfl, pow_zero, mul_one]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i ≠ ⟨0, hd_pos⟩ := (mem_erase.mp hi).1
        simp only [glue, dif_neg hne]
        rfl
      have hprodC : (((Algebra.norm ℤ (toInt d θ (glue (v₀, u))) : ℤ) : ℂ)) =
          ∏ σ : K →ₐ[ℚ] ℂ, ((v₀ : ℂ) + σ β) := by
        have h1 : algebraMap ℚ ℂ (Algebra.norm ℚ ((toInt d θ (glue (v₀, u)) : 𝓞 K) : K)) =
            ∏ σ : K →ₐ[ℚ] ℂ, σ ((toInt d θ (glue (v₀, u)) : 𝓞 K) : K) :=
          Algebra.norm_eq_prod_embeddings ℚ ℂ _
        have h2 : Algebra.norm ℚ ((toInt d θ (glue (v₀, u)) : 𝓞 K) : K) =
            (Algebra.norm ℤ (toInt d θ (glue (v₀, u))) : ℚ) :=
          (Algebra.coe_norm_int _).symm
        rw [h2] at h1
        simp only [map_intCast] at h1
        rw [h1]
        apply Finset.prod_congr rfl
        intro σ _
        rw [hvalK, map_add, map_intCast]
      have hnormR : (Ideal.absNorm (Ideal.span {toInt d θ (glue (v₀, u))}) : ℝ) =
          ∏ σ : K →ₐ[ℚ] ℂ, ‖(v₀ : ℂ) + σ β‖ := by
        rw [Ideal.absNorm_span_singleton]
        have hnorm_eq := congrArg (fun z : ℂ => ‖z‖) hprodC
        rw [Complex.norm_intCast, norm_prod] at hnorm_eq
        simpa only [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] using hnorm_eq
      rw [hnormR, Real.log_prod (fun σ _ => by
        have hre : 1 ≤ |(v₀ : ℝ) + (σ β).re| := by
          simpa [sub_neg_eq_add] using hgood_mem v₀ hv₀ σ
        have hle' : |(v₀ : ℝ) + (σ β).re| ≤ ‖(v₀ : ℂ) + σ β‖ := by
          have := Complex.abs_re_le_norm ((v₀ : ℂ) + σ β)
          simpa using this
        linarith)]
      apply Finset.sum_le_sum
      intro σ _
      have hre : 1 ≤ |(v₀ : ℝ) + (σ β).re| := by
        simpa [sub_neg_eq_add] using hgood_mem v₀ hv₀ σ
      have hle' : |(v₀ : ℝ) + (σ β).re| ≤ ‖(v₀ : ℂ) + σ β‖ := by
        have := Complex.abs_re_le_norm ((v₀ : ℂ) + σ β)
        simpa using this
      rw [sub_neg_eq_add]
      exact Real.log_le_log (by linarith) hle'
    have hsum_ge : ∑ v₀ ∈ good, ∑ σ : K →ₐ[ℚ] ℂ, Real.log |(v₀ : ℝ) - (-(σ β).re)| ≤
        ∑ v₀ ∈ Icc 1 (t : ℤ),
          Real.log (Ideal.absNorm (Ideal.span {toInt d θ (glue (v₀, u))}) : ℝ) := by
      calc ∑ v₀ ∈ good, ∑ σ : K →ₐ[ℚ] ℂ, Real.log |(v₀ : ℝ) - (-(σ β).re)|
          ≤ ∑ v₀ ∈ good, Real.log (Ideal.absNorm (Ideal.span {toInt d θ (glue (v₀, u))}) : ℝ) :=
            Finset.sum_le_sum hterm_ge
        _ ≤ ∑ v₀ ∈ Icc 1 (t : ℤ),
              Real.log (Ideal.absNorm (Ideal.span {toInt d θ (glue (v₀, u))}) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset
              (fun _ _ _ => Real.log_natCast_nonneg _)
    rw [Finset.sum_comm] at hsum_ge
    have hper_emb : (t : ℝ) * ((d : ℝ) * Real.log (t : ℝ) - (d : ℝ) * (2 * (d : ℝ) + Real.log 4 + 1)) ≤
        ∑ σ : K →ₐ[ℚ] ℂ, ∑ v₀ ∈ good, Real.log |(v₀ : ℝ) - (-(σ β).re)| := by
      calc (t : ℝ) * ((d : ℝ) * Real.log (t : ℝ) - (d : ℝ) * (2 * (d : ℝ) + Real.log 4 + 1))
          = ∑ _σ : K →ₐ[ℚ] ℂ, ((t : ℝ) * Real.log (t : ℝ) - (2 * (d : ℝ) + Real.log 4 + 1) * (t : ℝ)) := by
            simp [hcard_emb]; ring
        _ ≤ ∑ σ : K →ₐ[ℚ] ℂ, ∑ v₀ ∈ good, Real.log |(v₀ : ℝ) - (-(σ β).re)| :=
            Finset.sum_le_sum fun σ _ => sum_log_dist_ge t d hd_pos ht (-(σ β).re) good hgood_le hgood_ge
              (fun v₀ hv₀ => hgood_mem v₀ hv₀ σ)
    exact hper_emb.trans hsum_ge
  calc (t : ℝ) ^ d * ((d : ℝ) * Real.log (t : ℝ) - (d : ℝ) * (2 * (d : ℝ) + Real.log 4 + 1))
      = (t : ℝ) ^ (d - 1) * ((t : ℝ) * ((d : ℝ) * Real.log (t : ℝ) - (d : ℝ) * (2 * (d : ℝ) + Real.log 4 + 1))) := by
        rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hd_pos]
    _ = ∑ _u ∈ tailBox, ((t : ℝ) * ((d : ℝ) * Real.log (t : ℝ) - (d : ℝ) * (2 * (d : ℝ) + Real.log 4 + 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul, htail_card]
    _ ≤ _ := Finset.sum_le_sum hper_u

/-- Universal shaved upper bound on ideal occupancy in `[1, t]^d`. -/
lemma ideal_box_upper (f : ℤ[X]) (hf : Irreducible f) (hd : 0 < f.natDegree)
    [Fact (Irreducible (OMA.Field975.definingPolynomial f))]
    (θ : 𝓞 (OMA.Field975.canonicalField f))
    (hθval : (θ : OMA.Field975.canonicalField f) = AdjoinRoot.root (OMA.Field975.definingPolynomial f)) :
    ∃ C_rep : ℕ, 0 < C_rep ∧
      ∀ (I : Ideal (𝓞 (OMA.Field975.canonicalField f))), I ≠ ⊥ →
        let g := f.integralNormalization
        let d := g.natDegree
        let φ : (Fin d → ℤ) →+ (𝓞 (OMA.Field975.canonicalField f) ⧸ I) :=
          (Ideal.Quotient.mk I).toAddMonoidHom.comp (toInt d θ)
        let Q := Nat.card φ.range
        0 < Q ∧ Q ≤ I.absNorm ∧
        (∀ t : ℕ, Q * ((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ I)).card ≤
          (t + 2 * C_rep * OMA.Box975.radius d Q) ^ d) := by
  classical
  let g := f.integralNormalization
  let d := g.natDegree
  let F := OMA.Field975.definingPolynomial f
  let K := OMA.Field975.canonicalField f
  have hd_eq : d = f.natDegree := natDegree_integralNormalization_eq f hf hd
  have hd_pos : 0 < d := hd_eq ▸ hd
  have hg_mon : g.Monic := f.monic_integralNormalization hf.ne_zero
  have hg_irr : Irreducible g := irreducible_integralNormalization f hf hd
  have hθroot : g.eval₂ (Int.castRingHom (𝓞 K)) θ = 0 := by
    apply Subtype.ext
    change (algebraMap (𝓞 K) K) (g.eval₂ (Int.castRingHom (𝓞 K)) θ) = 0
    rw [Polynomial.hom_eval₂]
    have hcomp : (algebraMap (𝓞 K) K).comp (Int.castRingHom (𝓞 K)) =
        (AdjoinRoot.of F).comp (Int.castRingHom ℚ) := Subsingleton.elim _ _
    rw [hcomp, ← Polynomial.eval₂_map]
    change Polynomial.eval₂ (AdjoinRoot.of F) (θ : K) (g.map (Int.castRingHom ℚ)) = 0
    rw [hθval]
    exact AdjoinRoot.eval₂_root F
  let Kstep := OMA.Companion975.stepSize g ^ d
  have hstep : 0 < OMA.Companion975.stepSize g := by unfold OMA.Companion975.stepSize; omega
  have hKstep : 0 < Kstep := pow_pos hstep _
  refine ⟨d * Kstep, Nat.mul_pos hd_pos hKstep, fun I hI => ?_⟩
  let φ : (Fin d → ℤ) →+ (𝓞 K ⧸ I) := (Ideal.Quotient.mk I).toAddMonoidHom.comp (toInt d θ)
  let Q := Nat.card φ.range
  have hI_pos : 0 < I.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
  have hfin_quot : Finite (𝓞 K ⧸ I) := (Ideal.absNorm_ne_zero_iff I).mp hI_pos.ne'
  have hfin_range : Finite φ.range := Subtype.finite
  have hQ_pos : 0 < Q := Nat.card_pos
  have hQ_le : Q ≤ I.absNorm := by
    have h1 : Nat.card φ.range ≤ Nat.card (𝓞 K ⧸ I) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have h2 : Nat.card (𝓞 K ⧸ I) = I.absNorm := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot]
      rfl
    exact h1.trans_eq h2
  refine ⟨hQ_pos, hQ_le, fun t => ?_⟩
  let r := OMA.Box975.radius d Q
  -- Step 1: pigeonhole to get nonzero short vector b ∈ ker φ
  have hshort : ∃ b : Fin d → ℤ, b ≠ 0 ∧ (∀ i, (b i).natAbs ≤ r) ∧ φ b = 0 := by
    let : Fintype φ.range := Fintype.ofFinite _
    let E : (Fin d → Fin (r + 1)) → φ.range := fun u => ⟨φ (fun i => (u i).val), ⟨_, rfl⟩⟩
    have hlt : Fintype.card φ.range < Fintype.card (Fin d → Fin (r + 1)) := by
      rw [← Nat.card_eq_fintype_card, Fintype.card_pi_const, Fintype.card_fin]
      exact OMA.Box975.lt_succ_radius_pow (q := Q) hd_pos
    obtain ⟨u, v, huv, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt E hlt
    let b : Fin d → ℤ := fun i => ((u i).val : ℤ) - ((v i).val : ℤ)
    refine ⟨b, ?_, ?_, ?_⟩
    · intro hb
      apply huv
      funext i; apply Fin.ext
      have := congrFun hb i
      dsimp [b] at this; omega
    · intro i
      have hu := (u i).isLt
      have hv := (v i).isLt
      dsimp [b]; omega
    · have heq' : φ (fun i => (u i).val) = φ (fun i => (v i).val) := congrArg Subtype.val heq
      have hsub : b = (fun i => ((u i).val : ℤ)) - (fun i => ((v i).val : ℤ)) := rfl
      rw [hsub, map_sub, heq', sub_self]
  obtain ⟨b, hb0, hb_bnd, hb_ker⟩ := hshort
  have hb_memI : toInt d θ b ∈ I := (Ideal.Quotient.eq_zero_iff_mem).mp hb_ker
  -- Step 2: companion matrix A = matrix g b has columns in ker φ and det ≠ 0
  let A := OMA.Companion975.matrix g b
  have hA_det : A.det ≠ 0 := OMA.Companion975.det_ne_zero g hg_irr hd_pos.ne' b hb0
  have hA_bnd (i j : Fin d) : (A i j).natAbs ≤ Kstep * r :=
    (OMA.Companion975.iterate_bound g r b hb_bnd j.val i).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hstep j.isLt.le))
  have hA_col (j : Fin d) : φ (A.col j) = 0 := by
    apply (Ideal.Quotient.eq_zero_iff_mem).mpr
    change toInt d θ ((OMA.Companion975.T g)^[j.val] b) ∈ I
    rw [toInt_iterate g hg_mon θ hθroot b j.val]
    exact I.mul_mem_left _ hb_memI
  -- Step 3: short representatives for every u ∈ φ.range
  let R := d * Kstep * r
  have hrep : ∀ u : φ.range, ∃ w : Fin d → ℤ, (∀ i, (w i).natAbs ≤ R) ∧ φ w = u.1 := by
    intro u
    obtain ⟨v₀, hv₀⟩ := u.2
    obtain ⟨c, hc⟩ := OMA.ShortRep976.round A hA_det hA_bnd v₀
    let w : Fin d → ℤ := fun i => v₀ i - ∑ j, A i j * c j
    refine ⟨w, fun i => (hc i).trans_eq (Nat.mul_assoc _ _ _).symm, ?_⟩
    have hsum_eq : (fun i => ∑ j, A i j * c j) = ∑ j : Fin d, c j • A.col j := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hsub : w = v₀ - ∑ j : Fin d, c j • A.col j := by
      rw [← hsum_eq]; rfl
    rw [hsub, map_sub, map_sum, hv₀]
    have hz : ∑ j : Fin d, φ (c j • A.col j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [map_zsmul, hA_col j, smul_zero]
    rw [hz, sub_zero]
  choose w hw_bnd hw_eq using hrep
  -- Step 4: dual shaved injection φ.range × (box d t ∩ I) ↪ box d (t + 2 * R)
  let : Fintype φ.range := Fintype.ofFinite _
  let target := (OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ I)
  let shift (u : φ.range) (v : Fin d → ℤ) (i : Fin d) : ℤ := v i + w u i + (R : ℤ)
  have hinj : ((Finset.univ : Finset φ.range) ×ˢ target).card ≤ (OMA.Occupancy976.box d (t + 2 * R)).card := by
    apply Finset.card_le_card_of_injOn (fun p => shift p.1 p.2)
    · intro p hp
      obtain ⟨-, hv⟩ := mem_product.mp hp
      have hvbox := OMA.Occupancy976.mem_box.mp (mem_filter.mp hv).1
      dsimp only
      rw [Finset.mem_coe, OMA.Occupancy976.mem_box]
      intro i
      have h1 := hvbox i
      have h2 := hw_bnd p.1 i
      dsimp only [shift]
      push_cast
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have hv₁ : φ p₁.2 = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (mem_filter.mp (mem_product.mp hp₁).2).2
      have hv₂ : φ p₂.2 = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (mem_filter.mp (mem_product.mp hp₂).2).2
      have hφeq := congrArg φ heq
      have hshift_add (p : φ.range × (Fin d → ℤ)) :
          shift p.1 p.2 = p.2 + w p.1 + (fun _ => (R : ℤ)) := rfl
      rw [hshift_add p₁, hshift_add p₂, map_add, map_add, map_add, map_add, hv₁, hv₂,
        zero_add, zero_add, hw_eq p₁.1, hw_eq p₂.1] at hφeq
      have hu : p₁.1 = p₂.1 := Subtype.ext (add_right_cancel hφeq)
      apply Prod.ext hu
      funext i
      have hi := congrFun heq i
      dsimp only [shift] at hi
      rw [hu] at hi
      omega
  have h2R : 2 * R = 2 * (d * Kstep) * r := by dsimp [R]; ring
  have hfin : Q * target.card ≤ (t + 2 * (d * Kstep) * r) ^ d := by
    simpa [card_product, Nat.card_eq_fintype_card, Q, target, OMA.Occupancy976.card_box, h2R] using hinj
  exact hfin

/-- Index comparison between `I.absNorm` and `Q = Nat.card φ.range`. -/
lemma ideal_index_bounds {K : Type*} [Field K] [NumberField K] (d : ℕ) (θ : 𝓞 K)
    (hgen : (toInt d θ).range = (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule.toAddSubgroup)
    (hfin : Finite ((𝓞 K) ⧸ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule))
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    let φ : (Fin d → ℤ) →+ (𝓞 K ⧸ I) := (Ideal.Quotient.mk I).toAddMonoidHom.comp (toInt d θ)
    let E₀ := Nat.card ((𝓞 K) ⧸ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule)
    I.absNorm ≤ E₀ * Nat.card φ.range ∧
    (Nat.Coprime (RingOfIntegers.exponent θ) I.absNorm → Nat.card φ.range = I.absNorm) := by
  classical
  let φ : (Fin d → ℤ) →+ (𝓞 K ⧸ I) := (Ideal.Quotient.mk I).toAddMonoidHom.comp (toInt d θ)
  let A := (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule.toAddSubgroup
  have hI_pos : 0 < I.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
  have hfin_quot : Finite (𝓞 K ⧸ I) := (Ideal.absNorm_ne_zero_iff I).mp hI_pos.ne'
  have hcard_quot : Nat.card (𝓞 K ⧸ I) = I.absNorm := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot]; rfl
  constructor
  · -- Surjection (𝓞 K ⧸ A) ↠ (𝓞 K ⧸ I) ⧸ φ.range
    let ψ : 𝓞 K →+ (𝓞 K ⧸ I) ⧸ φ.range :=
      (QuotientAddGroup.mk' φ.range).comp (Ideal.Quotient.mk I).toAddMonoidHom
    have hA_ker : A ≤ ψ.ker := by
      intro x hx
      rw [AddMonoidHom.mem_ker]
      change (Ideal.Quotient.mk I x : (𝓞 K ⧸ I) ⧸ φ.range) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      dsimp only [A] at hx
      rw [← hgen] at hx
      obtain ⟨v, rfl⟩ := hx
      exact ⟨v, rfl⟩
    let qmap := QuotientAddGroup.lift A ψ hA_ker
    have hsurj : Function.Surjective qmap := by
      intro z
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective φ.range z
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨QuotientAddGroup.mk' A x, rfl⟩
    have : Finite (𝓞 K ⧸ A) := hfin
    have hcard_le : Nat.card ((𝓞 K ⧸ I) ⧸ φ.range) ≤ Nat.card (𝓞 K ⧸ A) :=
      Nat.card_le_card_of_surjective qmap hsurj
    have hmul : Nat.card ((𝓞 K ⧸ I) ⧸ φ.range) * Nat.card φ.range = Nat.card (𝓞 K ⧸ I) := by
      rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.range]
    rw [← hcard_quot, ← hmul]
    exact Nat.mul_le_mul_right _ hcard_le
  · intro hcop
    rw [← hcard_quot]
    have htop : φ.range = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hE_cond : (RingOfIntegers.exponent θ : 𝓞 K) ∈ conductor ℤ θ := by
        rw [RingOfIntegers.exponent_eq_sInf]
        have hE0_pos : 0 < Nat.card (𝓞 K ⧸ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule) := Nat.card_pos
        have hE0_cond : (Nat.card (𝓞 K ⧸ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule) : 𝓞 K) ∈ conductor ℤ θ := by
          apply mem_conductor_iff.mpr
          intro b
          change (Nat.card _ : 𝓞 K) * b ∈ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule
          rw [← nsmul_eq_mul, ← Submodule.Quotient.mk_eq_zero]
          change (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule.mkQ (_ • b) = 0
          rw [map_nsmul]
          exact card_nsmul_eq_zero'
        exact (Nat.sInf_mem (s := {n : ℕ | 0 < n ∧ (n : 𝓞 K) ∈ conductor ℤ θ}) ⟨_, hE0_pos, hE0_cond⟩).2
      have hEx_mem : (RingOfIntegers.exponent θ : 𝓞 K) * x ∈ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule.toAddSubgroup := by
        exact mem_conductor_iff.mp hE_cond x
      rw [← hgen] at hEx_mem
      obtain ⟨v, hv⟩ := hEx_mem
      -- Bézout: a * E + b * I.absNorm = 1
      have hbez := Nat.gcd_eq_gcd_ab (RingOfIntegers.exponent θ) I.absNorm
      rw [hcop.gcd_eq_one] at hbez
      let a : ℤ := Nat.gcdA (RingOfIntegers.exponent θ) I.absNorm
      let b : ℤ := Nat.gcdB (RingOfIntegers.exponent θ) I.absNorm
      refine ⟨a • v, ?_⟩
      change Ideal.Quotient.mk I (toInt d θ (a • v)) = Ideal.Quotient.mk I x
      rw [map_zsmul, hv, zsmul_eq_mul, ← sub_eq_zero]
      -- Show (a * E * x - x) ∈ I
      have hdiff : (a : 𝓞 K) * ((RingOfIntegers.exponent θ : 𝓞 K) * x) - x =
          -((b : 𝓞 K) * (I.absNorm : 𝓞 K) * x) := by
        have hbez' : (1 : 𝓞 K) = (RingOfIntegers.exponent θ : 𝓞 K) * (a : 𝓞 K) +
            (I.absNorm : 𝓞 K) * (b : 𝓞 K) := by
          have := congrArg (Int.castRingHom (𝓞 K)) hbez
          simpa using this
        calc (a : 𝓞 K) * ((RingOfIntegers.exponent θ : 𝓞 K) * x) - x
            = (a : 𝓞 K) * ((RingOfIntegers.exponent θ : 𝓞 K) * x) - (1 : 𝓞 K) * x := by rw [one_mul]
          _ = (a : 𝓞 K) * ((RingOfIntegers.exponent θ : 𝓞 K) * x) -
                ((RingOfIntegers.exponent θ : 𝓞 K) * (a : 𝓞 K) + (I.absNorm : 𝓞 K) * (b : 𝓞 K)) * x := by
                rw [← hbez']
          _ = -((b : 𝓞 K) * (I.absNorm : 𝓞 K) * x) := by ring
      rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem, hdiff]
      exact I.neg_mem (I.mul_mem_right x (I.mul_mem_left (b : 𝓞 K) (Ideal.absNorm_mem I)))
    rw [htop]
    exact Nat.card_congr (AddSubgroup.topEquiv.toEquiv)

/-- Prime ideal classification: every nonzero prime ideal `P` of `𝓞 K` lies over a unique
rational prime `p`, divides `span {p}`, and has `P.absNorm = p^m` for `1 ≤ m ≤ d`. -/
lemma prime_ideal_absNorm_prime_pow {K : Type*} [Field K] [NumberField K]
    (P : Ideal (𝓞 K)) (hP : Prime P) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ P ∧
      P.absNorm ∣ p ^ Module.finrank ℤ (𝓞 K) ∧ p ∣ P.absNorm := by
  have hPne : P ≠ ⊥ := hP.ne_zero
  have hPprime : P.IsPrime := Ideal.isPrime_of_prime hP
  have hN0 : P.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hPne
  have hN1 : P.absNorm ≠ 1 := by
    intro h1
    exact hPprime.ne_top (Ideal.absNorm_eq_one_iff.mp h1)
  have hmem : (P.absNorm : 𝓞 K) ∈ P := Ideal.absNorm_mem P
  -- Find a prime factor p of P.absNorm such that (p : 𝓞 K) ∈ P
  have hex : ∀ m : ℕ, 0 < m → (m : 𝓞 K) ∈ P → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ (p : 𝓞 K) ∈ P := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm hmp
      by_cases hm1 : m = 1
      · subst hm1
        rw [Nat.cast_one] at hmp
        exfalso
        exact hPprime.ne_top (Ideal.eq_top_of_isUnit_mem P hmp isUnit_one)
      · let p := m.minFac
        have hp : p.Prime := Nat.minFac_prime hm1
        have hpm : p ∣ m := Nat.minFac_dvd m
        obtain ⟨q, hq⟩ := hpm
        have hqpos : 0 < q := Nat.pos_of_mul_pos_left (hq ▸ hm)
        have hqlt : q < m := by nlinarith [hp.two_le]
        rw [hq, Nat.cast_mul] at hmp
        rcases hPprime.mem_or_mem hmp with hpP | hqP
        · exact ⟨p, hp, hq ▸ dvd_mul_right p q, hpP⟩
        · obtain ⟨r, hr, hrq, hrP⟩ := ih q hqlt hqpos hqP
          exact ⟨r, hr, hrq.trans (hq ▸ dvd_mul_left q p), hrP⟩
  obtain ⟨p, hp, hpN, hpP⟩ := hex P.absNorm (Nat.pos_of_ne_zero hN0) hmem
  have hle : Ideal.span {(p : 𝓞 K)} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hpP
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
  rw [Ideal.absNorm_span_natCast] at hdvd
  exact ⟨p, hp, hpP, hdvd, hpN⟩

/-- At most `d` prime ideals of `𝓞 K` contain a rational prime `p`. -/
lemma card_primes_over_le {K : Type*} [Field K] [NumberField K] (p : ℕ) (hp : p.Prime) :
    ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset).card ≤
      Module.finrank ℤ (𝓞 K) := by
  classical
  let s := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset
  have hsp : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  have hprod : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).prod =
      Ideal.span {(p : 𝓞 K)} :=
    associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hsp)
  have hnorm_prod : ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).map
      Ideal.absNorm).prod = p ^ Module.finrank ℤ (𝓞 K) := by
    rw [← map_multiset_prod, hprod, Ideal.absNorm_span_natCast]
  have hle_each : ∀ P ∈ s, p ≤ P.absNorm := by
    intro P hP
    have hPmem := Multiset.mem_toFinset.mp hP
    have hPprime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hPmem
    have hPdvd : P ∣ Ideal.span {(p : 𝓞 K)} := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPmem
    have hPle : Ideal.span {(p : 𝓞 K)} ≤ P := Ideal.dvd_iff_le.mp hPdvd
    obtain ⟨q, hq, hqP, -, hqN⟩ := prime_ideal_absNorm_prime_pow P hPprime
    have hqp : q = p := by
      have hpP : (p : 𝓞 K) ∈ P := hPle (Ideal.subset_span rfl)
      by_contra hne
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (Ne.symm hne)
      have hbez := Nat.gcd_eq_gcd_ab p q
      rw [hcop.gcd_eq_one] at hbez
      have h1 : (1 : 𝓞 K) ∈ P := by
        have hbez' : (1 : 𝓞 K) = (p : 𝓞 K) * (Nat.gcdA p q : 𝓞 K) +
            (q : 𝓞 K) * (Nat.gcdB p q : 𝓞 K) := by
          have := congrArg (Int.castRingHom (𝓞 K)) hbez
          simpa using this
        rw [hbez']
        exact P.add_mem (P.mul_mem_right _ hpP) (P.mul_mem_right _ hqP)
      exact (Ideal.isPrime_of_prime hPprime).ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
    rw [hqp] at hqN
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hPprime.ne_zero)) hqN
  have hpow_le : p ^ s.card ≤ p ^ Module.finrank ℤ (𝓞 K) := by
    calc p ^ s.card = ∏ _P ∈ s, p := by simp
      _ ≤ ∏ P ∈ s, P.absNorm := Finset.prod_le_prod' hle_each
      _ ≤ ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).map
            Ideal.absNorm).prod := by
          change (s.val.map Ideal.absNorm).prod ≤ _
          have hsub : s.val ≤ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)}) :=
            Multiset.dedup_le _
          obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hsub
          rw [ht, Multiset.map_add, Multiset.prod_add]
          apply Nat.le_mul_of_pos_right
          apply Multiset.prod_pos
          intro x hx
          obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hx
          have hQmem : Q ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)}) :=
            ht ▸ Multiset.mem_add.mpr (Or.inr hQ)
          exact Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
            (UniqueFactorizationMonoid.prime_of_normalized_factor Q hQmem).ne_zero)
      _ = p ^ Module.finrank ℤ (𝓞 K) := hnorm_prod
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_le

/-- Helper: `(1 + u)^d ≤ 1 + (2^d * max 1 M^(d-1)) * u` for `0 ≤ u ≤ M`. -/
lemma one_add_pow_le_linear (d : ℕ) (M u : ℝ) (hM : 1 ≤ M) (hu0 : 0 ≤ u) (huM : u ≤ M) :
    (1 + u) ^ d ≤ 1 + (d : ℝ) * (2 * M) ^ d * u := by
  have h1 : 1 + u ≤ 2 * M := by linarith
  induction d with
  | zero => simp
  | succ k ih =>
    have hM2 : 1 ≤ 2 * M := by linarith
    have hpow_le : (2 * M) ^ k ≤ (2 * M) ^ (k + 1) :=
      pow_le_pow_right₀ hM2 (Nat.le_succ k)
    have hstep : (1 + u) ^ (k + 1) = (1 + u) ^ k * (1 + u) := pow_succ _ _
    rw [hstep]
    have hbound1 : (1 + u) ^ k ≤ (2 * M) ^ k := pow_le_pow_left₀ (by linarith) h1 k
    have hbound2 : (1 + u) ^ k * (1 + u) = (1 + u) ^ k + (1 + u) ^ k * u := by ring
    rw [hbound2]
    have h2 : (1 + u) ^ k * u ≤ (2 * M) ^ (k + 1) * u :=
      mul_le_mul_of_nonneg_right (hbound1.trans hpow_le) hu0
    have h3 : (k : ℝ) * (2 * M) ^ k * u ≤ (k : ℝ) * (2 * M) ^ (k + 1) * u := by
      have : (0 : ℝ) ≤ (k : ℝ) * u := by positivity
      nlinarith
    push_cast
    linarith

lemma multiset_map_sum_eq_sum_count {α : Type*} [DecidableEq α] (s : Multiset α) (f : α → ℝ) :
    (s.map f).sum = ∑ a ∈ s.toFinset, (Multiset.count a s : ℝ) * f a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      have hsplit := Finset.add_sum_erase s.toFinset (fun x => (Multiset.count x (a ::ₘ s) : ℝ) * f x) ha
      have hsplit' := Finset.add_sum_erase s.toFinset (fun x => (Multiset.count x s : ℝ) * f x) ha
      rw [← hsplit, ← hsplit']
      have hrest : ∑ x ∈ s.toFinset.erase a, (Multiset.count x (a ::ₘ s) : ℝ) * f x =
          ∑ x ∈ s.toFinset.erase a, (Multiset.count x s : ℝ) * f x := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hrest, Multiset.count_cons_self]
      push_cast; ring
    · rw [Finset.sum_insert ha, Multiset.count_cons_self]
      have ha0 : Multiset.count a s = 0 := Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ha)
      have hrest : ∑ x ∈ s.toFinset, (Multiset.count x (a ::ₘ s) : ℝ) * f x =
          ∑ x ∈ s.toFinset, (Multiset.count x s : ℝ) * f x := by
        apply Finset.sum_congr rfl
        intro x hx
        have hne : x ≠ a := fun h => ha (h ▸ hx)
        rw [Multiset.count_cons_of_ne hne]
      rw [ha0, hrest]; simp

lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

lemma toInt_range_eq_adjoin {K : Type*} [Field K] [NumberField K] (d : ℕ) (θ : 𝓞 K)
    (hdeg : (minpoly ℤ θ).natDegree = d) :
    (toInt d θ).range = (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule.toAddSubgroup := by
  let A : Subalgebra ℤ (𝓞 K) := Algebra.adjoin ℤ ({θ} : Set (𝓞 K))
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    change ∑ i : Fin d, (v i : 𝓞 K) * θ ^ i.val ∈ A
    apply A.sum_mem
    intro i _
    exact A.mul_mem (A.intCast_mem (v i)) (A.pow_mem (Algebra.subset_adjoin (Set.mem_singleton θ)) i.val)
  · intro hxA
    let pbA := Algebra.adjoin.powerBasis' θ.isIntegral
    have hdim : pbA.dim = d := by rw [Algebra.adjoin.powerBasis'_dim, hdeg]
    let c := pbA.basis.repr ⟨x, hxA⟩
    refine ⟨fun i => c (finCongr hdim.symm i), ?_⟩
    have hrepr := pbA.basis.sum_repr ⟨x, hxA⟩
    have hval := congrArg Subtype.val hrepr
    simp only [AddSubmonoidClass.coe_finsetSum, zsmul_eq_mul, pbA.basis_eq_pow] at hval
    rw [← hval, toInt_apply]
    refine Fintype.sum_equiv (finCongr hdim.symm) _ _ fun i => ?_
    have hgen_val : (pbA.gen : 𝓞 K) = θ :=
      congrArg Subtype.val (Algebra.adjoin.powerBasis'_gen θ.isIntegral)
    change (c (finCongr hdim.symm i) : 𝓞 K) * θ ^ i.val =
      ((c (finCongr hdim.symm i) : A) * pbA.gen ^ ((finCongr hdim.symm i).val) : 𝓞 K)
    rw [show ((c (finCongr hdim.symm i) : A) : 𝓞 K) = (c (finCongr hdim.symm i) : 𝓞 K) from
      map_intCast A.val _, hgen_val]
    rfl

lemma finite_quotient_adjoin {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K)
    (hdeg : (minpoly ℤ θ).natDegree = Module.finrank ℤ (𝓞 K)) :
    Finite ((𝓞 K) ⧸ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule) := by
  apply Submodule.finiteQuotientOfFreeOfRankEq
  change Module.finrank ℤ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))) = _
  rw [(Algebra.adjoin.powerBasis' θ.isIntegral).finrank, Algebra.adjoin.powerBasis'_dim, hdeg]

set_option maxHeartbeats 1600000 in
/-- Sharp root-weighted Mertens lower bound: `log N - C ≤ ∑_{p ≤ N} ρ_f(p) log p / p`. -/
theorem mertens_rho_lower (f : ℤ[X]) (hf : Irreducible f) (hd : 1 ≤ f.natDegree) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      Real.log (N : ℝ) - C ≤
        ∑ p ∈ N.primesLE, OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) := by
  classical
  let g := f.integralNormalization
  let d := g.natDegree
  have hd_eq : d = f.natDegree := natDegree_integralNormalization_eq f hf hd
  have hd_pos : 0 < d := hd_eq ▸ hd
  let : Fact (Irreducible (OMA.Field975.definingPolynomial f)) :=
    ⟨OMA.Field975.irreducible_normalization f hf hd⟩
  let F := OMA.Field975.definingPolynomial f
  let K := OMA.Field975.canonicalField f
  have hg_mon : g.Monic := f.monic_integralNormalization hf.ne_zero
  have hg_irr : Irreducible g := irreducible_integralNormalization f hf hd
  have hx : Polynomial.aeval (AdjoinRoot.root F) g = 0 := by
    rw [← Polynomial.aeval_map_algebraMap ℚ]
    change Polynomial.aeval (AdjoinRoot.root F) F = 0
    rw [Polynomial.aeval_def]
    exact AdjoinRoot.eval₂_root F
  let θ : 𝓞 K := ⟨AdjoinRoot.root F, ⟨g, hg_mon, hx⟩⟩
  have hθval : (θ : K) = AdjoinRoot.root F := rfl
  have hmin : minpoly ℤ θ = g := by
    rw [← RingOfIntegers.minpoly_coe]
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    change (minpoly ℤ (AdjoinRoot.root F)).map (algebraMap ℤ ℚ) = F
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ⟨g, hg_mon, hx⟩]
    exact AdjoinRoot.minpoly_powerBasis_gen_of_monic (hg_mon.map _)
      (OMA.Field975.irreducible_normalization f hf hd).ne_zero
  have hfinrankZ : Module.finrank ℤ (𝓞 K) = d := by
    rw [RingOfIntegers.rank, (AdjoinRoot.powerBasis
      (OMA.Field975.irreducible_normalization f hf hd).ne_zero).finrank]
    exact Polynomial.natDegree_map_eq_of_injective Int.cast_injective g
  have hgen : (toInt d θ).range = (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule.toAddSubgroup :=
    toInt_range_eq_adjoin d θ (by rw [hmin])
  have hfin_adjoin : Finite ((𝓞 K) ⧸ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule) :=
    finite_quotient_adjoin θ (by rw [hmin, hfinrankZ])
  let E₀ := Nat.card ((𝓞 K) ⧸ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule)
  have hE₀_pos : 0 < E₀ := Nat.card_pos
  have hE_pos : 0 < RingOfIntegers.exponent θ :=
    OMA.Field975.exponent_pos θ (by rw [hmin, ← RingOfIntegers.rank, hfinrankZ])
  -- Get canonical link M
  obtain ⟨Mlink, hMlink_pos, hlink⟩ := OMA.Field975.canonical_link f hf hd
  let Mbad := Mlink * RingOfIntegers.exponent θ
  have hMbad_pos : 0 < Mbad := Nat.mul_pos hMlink_pos hE_pos
  -- Get box_norm_lower, ideal_box_upper, determinant_bound, Weighted976.radius
  obtain ⟨C₁, hlow⟩ := box_norm_lower f hf hd θ hθval
  obtain ⟨C_rep, hCrep_pos, hbox_up⟩ := ideal_box_upper f hf hd θ hθval
  obtain ⟨Kdet, hKdet⟩ := OMA.Companion975.determinant_bound g
  let K₀ := Kdet + 1
  have hK₀_pos : 0 < K₀ := Nat.succ_pos _
  obtain ⟨A_wt, hA_wt_nn, hwt⟩ := OMA.Weighted976.radius d hd_pos (fun _ => (d : ℝ)) d
    (by positivity) (fun _ _ => le_rfl)
  -- Constants for error terms
  let Mslope : ℝ := max 1 (2 * (C_rep : ℝ) * (K₀ : ℝ) ^ (1 / (d : ℝ)))
  have hMslope1 : 1 ≤ Mslope := le_max_left _ _
  let C_lin : ℝ := (d : ℝ) * (2 * Mslope) ^ d * (2 * (C_rep : ℝ))
  let C_box : ℝ := (1 + Mslope) ^ d
  have hCbox_nn : 0 ≤ C_box := by positivity
  -- Summability of log p / p^(3/2) or log p / p^2
  have hsum_p2 : Summable (fun p : ℕ => Real.log (p : ℝ) / ((p : ℝ) ^ 2)) := by
    have h32 : Summable (fun p : ℕ => 2 / (p : ℝ) ^ (3 / 2 : ℝ)) :=
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : 1 < (3 / 2 : ℝ))).mul_left 2 |>.congr
        (fun p => by ring)
    apply Summable.of_nonneg_of_le (fun p => div_nonneg (Real.log_natCast_nonneg p) (by positivity))
      (fun p => ?_) h32
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · have hpR : (0 : ℝ) < p := by exact_mod_cast hp
      have hlog := Real.log_natCast_le_rpow_div p (by norm_num : (0 : ℝ) < 1 / 2)
      have hhalf : (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) ^ 2 := by
        rw [← Real.rpow_add hpR]; norm_num
      rw [div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hpR _)]
      have : Real.log (p : ℝ) * (p : ℝ) ^ (3 / 2 : ℝ) ≤ ((p : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) * (p : ℝ) ^ (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hpR.le _)
      linarith [show ((p : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) * (p : ℝ) ^ (3 / 2 : ℝ) = 2 * (p : ℝ) ^ 2 by
        rw [div_mul_eq_mul_div, hhalf]; ring]
  let S_p2 : ℝ := ∑' p : ℕ, Real.log (p : ℝ) / ((p : ℝ) ^ 2)
  have hS_p2_nn : 0 ≤ S_p2 := tsum_nonneg fun p => div_nonneg (Real.log_natCast_nonneg p) (by positivity)
  let C_bad : ℝ := C_box * (E₀ : ℝ) * (d : ℝ) * (d : ℝ) *
    ∑ p ∈ Mbad.primeFactors, Real.log (p : ℝ) * 2
  let C_hi : ℝ := C_box * (d : ℝ) * (d : ℝ) * 2 * S_p2
  let C_err : ℝ := C_lin * A_wt * (K₀ : ℝ) ^ (1 / (d : ℝ)) + C_bad + C_hi
  let C_tot : ℝ := C₁ + Real.log (K₀ : ℝ) + (d : ℝ) * Real.log 2 + C_err
  -- Core box estimate at scale N_t = K₀ * t^d
  have hcore (t : ℕ) (ht : 4 * d + 2 ≤ t) :
      Real.log ((K₀ * t ^ d : ℕ) : ℝ) - (C₁ + Real.log (K₀ : ℝ) + C_err) ≤
        ∑ p ∈ (K₀ * t ^ d).primesLE, OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) := by
    let N := K₀ * t ^ d
    have ht_pos : 0 < t := by omega
    have htR : (0 : ℝ) < t := by exact_mod_cast ht_pos
    have htd_pos : (0 : ℝ) < (t : ℝ) ^ d := by positivity
    have hN_pos : 0 < N := Nat.mul_pos hK₀_pos (pow_pos ht_pos d)
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN_pos
    -- Bound on absNorm (span {toInt v}) for v ∈ box d t
    have hnorm_le : ∀ v ∈ OMA.Occupancy976.box d t,
        0 < Ideal.absNorm (Ideal.span {toInt d θ v}) ∧
        Ideal.absNorm (Ideal.span {toInt d θ v}) ≤ N := by
      intro v hv
      have hv0 : v ≠ 0 := OMA.Occupancy976.nonzero hd_pos hv
      have hdet0 : (OMA.Companion975.matrix g v).det ≠ 0 :=
        OMA.Companion975.det_ne_zero g hg_irr hd_pos.ne' v hv0
      have heq : Ideal.absNorm (Ideal.span {toInt d θ v}) =
          (OMA.Companion975.matrix g v).det.natAbs := by
        rw [Ideal.absNorm_span_singleton, norm_toInt_eq_det hf hd θ hθval v]
      rw [heq]
      refine ⟨Int.natAbs_pos.mpr hdet0, ?_⟩
      have hbnd := hKdet t v (fun i => by
        have := OMA.Occupancy976.mem_box.mp hv i; omega)
      exact hbnd.trans (Nat.mul_le_mul_right _ (Nat.le_succ Kdet))
    -- Finite set of all prime ideals of norm ≤ N
    let allP : Finset (Ideal (𝓞 K)) :=
      (N.primesLE).biUnion fun p =>
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset
    have hallP_prime : ∀ P ∈ allP, Prime P := by
      intro P hP
      obtain ⟨p, hp, hPm⟩ := mem_biUnion.mp hP
      exact UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_toFinset.mp hPm)
    -- For every v ∈ box d t, expand log (absNorm (span {toInt v})) as sum over P ∈ allP, k ∈ Icc 1 (Nat.log 2 N)
    let L := Nat.log 2 N
    have hexpand : ∀ v ∈ OMA.Occupancy976.box d t,
        Real.log (Ideal.absNorm (Ideal.span {toInt d θ v}) : ℝ) =
          ∑ P ∈ allP, ∑ k ∈ Icc 1 L,
            if toInt d θ v ∈ P ^ k then Real.log (P.absNorm : ℝ) else 0 := by
      intro v hv
      obtain ⟨hpos_v, hle_v⟩ := hnorm_le v hv
      let J := Ideal.span {toInt d θ v}
      have hJ0 : J ≠ ⊥ := mt Ideal.absNorm_eq_zero_iff.mpr hpos_v.ne'
      have hJprod : (UniqueFactorizationMonoid.normalizedFactors J).prod = J :=
        associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hJ0)
      have hJnorm : J.absNorm = ((UniqueFactorizationMonoid.normalizedFactors J).map Ideal.absNorm).prod := by
        rw [← map_multiset_prod, hJprod]
      rw [hJnorm, Nat.cast_multiset_prod, Real.log_multiset_prod (by
        intro x hx
        obtain ⟨n, hn, rfl⟩ := Multiset.mem_map.mp hx
        obtain ⟨P, hP, rfl⟩ := Multiset.mem_map.mp hn
        exact Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp
          (UniqueFactorizationMonoid.prime_of_normalized_factor P hP).ne_zero))]
      rw [Multiset.map_map, Function.comp_def, Multiset.map_map, Function.comp_def,
        multiset_map_sum_eq_sum_count]
      -- Each factor P of J lies in allP and has multiplicity ≤ L
      have hsub_allP : (UniqueFactorizationMonoid.normalizedFactors J).toFinset ⊆ allP := by
        intro P hP
        have hPmem := Multiset.mem_toFinset.mp hP
        have hPprime := UniqueFactorizationMonoid.prime_of_normalized_factor P hPmem
        have hPdvd : P ∣ J := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPmem
        have hPnorm_le : P.absNorm ≤ N :=
          (Nat.le_of_dvd hpos_v (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hPdvd))).trans hle_v
        obtain ⟨p, hp, hpP, -, hpN⟩ := prime_ideal_absNorm_prime_pow P hPprime
        have hp_le : p ≤ N :=
          (Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hPprime.ne_zero)) hpN).trans hPnorm_le
        refine mem_biUnion.mpr ⟨p, Nat.mem_primesLE.mpr ⟨hp_le, hp⟩, Multiset.mem_toFinset.mpr ?_⟩
        have hsp0 : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
          rw [Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hp.ne_zero
        have hPdvd_p : P ∣ Ideal.span {(p : 𝓞 K)} := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hpP)
        obtain ⟨Q, hQmem, hQass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hsp0 hPprime.irreducible hPdvd_p
        rwa [associated_iff_eq.mp hQass]
      rw [Finset.sum_subset hsub_allP (fun P _ hPnot => by
        have : Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J) = 0 :=
          Multiset.count_eq_zero.mpr (fun h => hPnot (Multiset.mem_toFinset.mpr h))
        simp [this])]
      apply Finset.sum_congr rfl
      intro P hP
      have hPprime := hallP_prime P hP
      let m := Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J)
      have hPnorm2 : 2 ≤ P.absNorm := by
        obtain ⟨p, hp, -, -, hpN⟩ := prime_ideal_absNorm_prime_pow P hPprime
        exact hp.two_le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hPprime.ne_zero)) hpN)
      have hpow_iff : ∀ k : ℕ, toInt d θ v ∈ P ^ k ↔ k ≤ m := by
        intro k
        rw [← Ideal.span_singleton_le_iff_mem (P ^ k), ← Ideal.dvd_iff_le]
        change P ^ k ∣ J ↔ k ≤ m
        constructor
        · intro hdvd
          have hpk0 : P ^ k ≠ ⊥ := pow_ne_zero k hPprime.ne_zero
          have hfac_le := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hpk0 hJ0).mp hdvd
          have hfac_pk : UniqueFactorizationMonoid.normalizedFactors (P ^ k) = Multiset.replicate k P := by
            rw [UniqueFactorizationMonoid.normalizedFactors_pow,
              UniqueFactorizationMonoid.normalizedFactors_irreducible hPprime.irreducible]
            simp [Multiset.nsmul_singleton]
          rw [hfac_pk] at hfac_le
          simpa [m] using Multiset.le_iff_count.mp hfac_le P
        · intro hkm
          have hle_m : Multiset.replicate k P ≤ UniqueFactorizationMonoid.normalizedFactors J := by
            rw [Multiset.le_iff_count]
            intro Q
            by_cases hQP : Q = P
            · subst hQP; simpa [m] using hkm
            · rw [Multiset.count_replicate, if_neg (Ne.symm hQP)]; exact Nat.zero_le _
          have := Multiset.prod_dvd_prod_of_le hle_m
          rw [hJprod] at this
          simpa using this
      have hm_le_L : m ≤ L := by
        have hPm_dvd : P ^ m ∣ J := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (P ^ m)).mpr ((hpow_iff m).mpr le_rfl))
        have hpow_le : 2 ^ m ≤ N := calc
          2 ^ m ≤ P.absNorm ^ m := Nat.pow_le_pow_left hPnorm2 m
          _ = (P ^ m).absNorm := (map_pow Ideal.absNorm P m).symm
          _ ≤ J.absNorm := Nat.le_of_dvd hpos_v (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hPm_dvd))
          _ ≤ N := hle_v
        exact Nat.le_log_of_pow_le (by decide) hpow_le
      have hfilter_eq : (Icc 1 L).filter (fun k => toInt d θ v ∈ P ^ k) = Icc 1 m := by
        ext k
        simp only [mem_filter, mem_Icc, hpow_iff]
        omega
      rw [← Finset.sum_filter, hfilter_eq, Finset.sum_const, Nat.card_Icc, Nat.add_one_sub_one,
        nsmul_eq_mul]
    -- Sum hexpand over v ∈ box d t and swap sums
    have htotal_eq : ∑ v ∈ OMA.Occupancy976.box d t,
          Real.log (Ideal.absNorm (Ideal.span {toInt d θ v}) : ℝ) =
        ∑ P ∈ allP, ∑ k ∈ Icc 1 L,
          (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) *
            Real.log (P.absNorm : ℝ) := by
      calc ∑ v ∈ OMA.Occupancy976.box d t,
            Real.log (Ideal.absNorm (Ideal.span {toInt d θ v}) : ℝ)
          = ∑ v ∈ OMA.Occupancy976.box d t, ∑ P ∈ allP, ∑ k ∈ Icc 1 L,
              if toInt d θ v ∈ P ^ k then Real.log (P.absNorm : ℝ) else 0 :=
            Finset.sum_congr rfl hexpand
        _ = ∑ P ∈ allP, ∑ v ∈ OMA.Occupancy976.box d t, ∑ k ∈ Icc 1 L,
              if toInt d θ v ∈ P ^ k then Real.log (P.absNorm : ℝ) else 0 :=
            Finset.sum_comm
        _ = ∑ P ∈ allP, ∑ k ∈ Icc 1 L, ∑ v ∈ OMA.Occupancy976.box d t,
              if toInt d θ v ∈ P ^ k then Real.log (P.absNorm : ℝ) else 0 := by
            apply Finset.sum_congr rfl; intro P _; exact Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro P _
            apply Finset.sum_congr rfl; intro k _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    -- Helper: for any P ∈ allP and k ≥ 1 with P.absNorm^k ≤ N, bound occupancy / t^d
    have hocc_le_generic : ∀ P ∈ allP, ∀ k : ℕ, 1 ≤ k → P.absNorm ^ k ≤ N →
        (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) / (t : ℝ) ^ d ≤
          C_box * (E₀ : ℝ) / (P.absNorm : ℝ) ^ k := by
      intro P hP k hk hPN
      have hPprime := hallP_prime P hP
      have hPk0 : P ^ k ≠ ⊥ := pow_ne_zero k hPprime.ne_zero
      obtain ⟨hQpos, hQle, hup⟩ := hbox_up (P ^ k) hPk0
      obtain ⟨hEbound, -⟩ := ideal_index_bounds d θ hgen hfin_adjoin (P ^ k) hPk0
      let φ := (Ideal.Quotient.mk (P ^ k)).toAddMonoidHom.comp (toInt d θ)
      let Q := Nat.card φ.range
      have hQR : (0 : ℝ) < Q := by exact_mod_cast hQpos
      have hrad_le : (OMA.Box975.radius d Q : ℝ) ≤ (K₀ : ℝ) ^ (1 / (d : ℝ)) * (t : ℝ) := by
        have h1 : ((OMA.Box975.radius d Q : ℝ)) ^ d ≤ (K₀ : ℝ) * (t : ℝ) ^ d := by
          have : OMA.Box975.radius d Q ^ d ≤ N :=
            (OMA.Box975.radius_pow hd_pos).trans (hQle.trans (by rw [map_pow]; exact hPN))
          exact_mod_cast this
        have h2 : ((OMA.Box975.radius d Q : ℝ) / (t : ℝ)) ^ d ≤ (K₀ : ℝ) := by
          rw [div_pow, div_le_iff₀ htd_pos]; exact h1
        have hdR : (0 : ℝ) < d := by exact_mod_cast hd_pos
        have h3 : (OMA.Box975.radius d Q : ℝ) / (t : ℝ) ≤ (K₀ : ℝ) ^ (1 / (d : ℝ)) := by
          rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hdR, Real.rpow_natCast]
          exact h2
        exact (div_le_iff₀ htR).mp h3
      have hstep1 : ((t : ℝ) + 2 * (C_rep : ℝ) * (OMA.Box975.radius d Q : ℝ)) ≤ (1 + Mslope) * (t : ℝ) := by
        have h1 : 2 * (C_rep : ℝ) * (OMA.Box975.radius d Q : ℝ) ≤ Mslope * (t : ℝ) := by
          calc 2 * (C_rep : ℝ) * (OMA.Box975.radius d Q : ℝ)
              ≤ 2 * (C_rep : ℝ) * ((K₀ : ℝ) ^ (1 / (d : ℝ)) * (t : ℝ)) := by gcongr
            _ = (2 * (C_rep : ℝ) * (K₀ : ℝ) ^ (1 / (d : ℝ))) * (t : ℝ) := by ring
            _ ≤ Mslope * (t : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) htR.le
        linarith
      have hupR : (Q : ℝ) * (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) ≤
          ((t : ℝ) + 2 * (C_rep : ℝ) * (OMA.Box975.radius d Q : ℝ)) ^ d := by
        exact_mod_cast hup t
      have hup2 : (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) / (t : ℝ) ^ d ≤
          C_box / (Q : ℝ) := by
        rw [div_le_div_iff₀ htd_pos hQR]
        calc (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) * (Q : ℝ)
            = (Q : ℝ) * (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) := mul_comm _ _
          _ ≤ ((t : ℝ) + 2 * (C_rep : ℝ) * (OMA.Box975.radius d Q : ℝ)) ^ d := hupR
          _ ≤ ((1 + Mslope) * (t : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hstep1 d
          _ = C_box * (t : ℝ) ^ d := by rw [mul_pow]
      have hEboundR : ((P.absNorm : ℝ) ^ k) ≤ (E₀ : ℝ) * (Q : ℝ) := by
        have : P.absNorm ^ k ≤ E₀ * Q := by rw [← map_pow]; exact hEbound
        exact_mod_cast this
      have hPpos : (0 : ℝ) < (P.absNorm : ℝ) ^ k := by
        have : 0 < P.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hPprime.ne_zero)
        positivity
      refine hup2.trans ?_
      rw [div_le_div_iff₀ hQR hPpos]
      nlinarith [hCbox_nn]
    -- Sharper occupancy bound for good primes (¬ p ∣ Mbad) with P.absNorm = p and k = 1
    have hocc_le_good : ∀ P ∈ allP, ∀ p : ℕ, p.Prime → ¬ p ∣ Mbad → P.absNorm = p → p ≤ N →
        (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ 1)).card : ℝ) / (t : ℝ) ^ d ≤
          (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ)) / (p : ℝ) := by
      intro P hP p hp hpgood hPp hpN
      have hPprime := hallP_prime P hP
      have hP0 : P ≠ ⊥ := hPprime.ne_zero
      obtain ⟨hQpos, hQle, hup⟩ := hbox_up P hP0
      obtain ⟨-, hcop_eq⟩ := ideal_index_bounds d θ hgen hfin_adjoin P hP0
      have hcop : Nat.Coprime (RingOfIntegers.exponent θ) P.absNorm := by
        rw [hPp]
        exact (hp.coprime_iff_not_dvd.mpr fun hdvd => hpgood (dvd_mul_of_dvd_right hdvd _)).symm
      have hQ_eq : Nat.card ((Ideal.Quotient.mk P).toAddMonoidHom.comp (toInt d θ)).range = p := by
        rw [hcop_eq hcop, hPp]
      have hupR : (p : ℝ) * (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P)).card : ℝ) ≤
          ((t : ℝ) + 2 * (C_rep : ℝ) * (OMA.Box975.radius d p : ℝ)) ^ d := by
        have h1 := hup t
        rw [hQ_eq] at h1
        exact_mod_cast h1
      have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
      let u : ℝ := 2 * (C_rep : ℝ) * (OMA.Box975.radius d p : ℝ) / (t : ℝ)
      have hu0 : 0 ≤ u := by positivity
      have huM : u ≤ Mslope := by
        have hrad : (OMA.Box975.radius d p : ℝ) / (t : ℝ) ≤ (K₀ : ℝ) ^ (1 / (d : ℝ)) := by
          have h1 : ((OMA.Box975.radius d p : ℝ) / (t : ℝ)) ^ d ≤ (K₀ : ℝ) := by
            rw [div_pow, div_le_iff₀ htd_pos]
            exact_mod_cast (OMA.Box975.radius_pow hd_pos).trans hpN
          have hdR : (0 : ℝ) < d := by exact_mod_cast hd_pos
          rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hdR, Real.rpow_natCast]
          exact h1
        calc u = 2 * (C_rep : ℝ) * ((OMA.Box975.radius d p : ℝ) / (t : ℝ)) := by dsimp [u]; ring
          _ ≤ 2 * (C_rep : ℝ) * (K₀ : ℝ) ^ (1 / (d : ℝ)) := by gcongr
          _ ≤ Mslope := le_max_right _ _
      have hlin := one_add_pow_le_linear d Mslope u hMslope1 hu0 huM
      rw [pow_one]
      have hdiv : ((t : ℝ) + 2 * (C_rep : ℝ) * (OMA.Box975.radius d p : ℝ)) ^ d / (t : ℝ) ^ d =
          (1 + u) ^ d := by
        rw [← div_pow]; congr 1; dsimp [u]; field_simp
      rw [div_le_div_iff₀ htd_pos hpR]
      calc (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P)).card : ℝ) * (p : ℝ)
          = (p : ℝ) * (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P)).card : ℝ) := mul_comm _ _
        _ ≤ ((t : ℝ) + 2 * (C_rep : ℝ) * (OMA.Box975.radius d p : ℝ)) ^ d := hupR
        _ = (1 + u) ^ d * (t : ℝ) ^ d := by rw [← hdiv, div_mul_cancel₀ _ htd_pos.ne']
        _ ≤ (1 + (d : ℝ) * (2 * Mslope) ^ d * u) * (t : ℝ) ^ d :=
            mul_le_mul_of_nonneg_right hlin htd_pos.le
        _ = (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ)) * (t : ℝ) ^ d := by
            dsimp [C_lin, u]; ring
    -- Also for good primes with P.absNorm^k ≤ N, Q = P.absNorm^k (so no E₀ factor!)
    have hocc_le_good_pow : ∀ P ∈ allP, ∀ p : ℕ, p.Prime → ¬ p ∣ Mbad → (p : 𝓞 K) ∈ P →
        ∀ k : ℕ, 1 ≤ k → P.absNorm ^ k ≤ N →
        (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) / (t : ℝ) ^ d ≤
          C_box / (P.absNorm : ℝ) ^ k := by
      intro P hP p hp hpgood hpP k hk hPN
      have hPprime := hallP_prime P hP
      have hPk0 : P ^ k ≠ ⊥ := pow_ne_zero k hPprime.ne_zero
      obtain ⟨hQpos, hQle, hup⟩ := hbox_up (P ^ k) hPk0
      obtain ⟨-, hcop_eq⟩ := ideal_index_bounds d θ hgen hfin_adjoin (P ^ k) hPk0
      have hPdvd : P.absNorm ∣ p ^ d := by
        have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr hpP)
        rwa [Ideal.absNorm_span_natCast, hfinrankZ] at this
      have hcop : Nat.Coprime (RingOfIntegers.exponent θ) (P ^ k).absNorm := by
        rw [map_pow]
        have hcop_p : Nat.Coprime (RingOfIntegers.exponent θ) p :=
          (hp.coprime_iff_not_dvd.mpr fun hdvd => hpgood (dvd_mul_of_dvd_right hdvd _)).symm
        exact ((hcop_p.pow_right d).coprime_dvd_right hPdvd).pow_right k
      have hQ_eq : Nat.card ((Ideal.Quotient.mk (P ^ k)).toAddMonoidHom.comp (toInt d θ)).range = P.absNorm ^ k := by
        rw [hcop_eq hcop, map_pow]
      have hQR : (0 : ℝ) < (P.absNorm : ℝ) ^ k := by
        have : 0 < P.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hPprime.ne_zero)
        positivity
      have hrad_le : (OMA.Box975.radius d (P.absNorm ^ k) : ℝ) ≤ (K₀ : ℝ) ^ (1 / (d : ℝ)) * (t : ℝ) := by
        have h1 : ((OMA.Box975.radius d (P.absNorm ^ k) : ℝ) / (t : ℝ)) ^ d ≤ (K₀ : ℝ) := by
          rw [div_pow, div_le_iff₀ htd_pos]
          exact_mod_cast (OMA.Box975.radius_pow hd_pos).trans hPN
        have hdR : (0 : ℝ) < d := by exact_mod_cast hd_pos
        have h2 : (OMA.Box975.radius d (P.absNorm ^ k) : ℝ) / (t : ℝ) ≤ (K₀ : ℝ) ^ (1 / (d : ℝ)) := by
          rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) hdR, Real.rpow_natCast]
          exact h1
        exact (div_le_iff₀ htR).mp h2
      have hstep1 : ((t : ℝ) + 2 * (C_rep : ℝ) * (OMA.Box975.radius d (P.absNorm ^ k) : ℝ)) ≤ (1 + Mslope) * (t : ℝ) := by
        have h1 : 2 * (C_rep : ℝ) * (OMA.Box975.radius d (P.absNorm ^ k) : ℝ) ≤ Mslope * (t : ℝ) := by
          calc 2 * (C_rep : ℝ) * (OMA.Box975.radius d (P.absNorm ^ k) : ℝ)
              ≤ 2 * (C_rep : ℝ) * ((K₀ : ℝ) ^ (1 / (d : ℝ)) * (t : ℝ)) := by gcongr
            _ = (2 * (C_rep : ℝ) * (K₀ : ℝ) ^ (1 / (d : ℝ))) * (t : ℝ) := by ring
            _ ≤ Mslope * (t : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) htR.le
        linarith
      have hupR : ((P.absNorm : ℝ) ^ k) * (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) ≤
          ((t : ℝ) + 2 * (C_rep : ℝ) * (OMA.Box975.radius d (P.absNorm ^ k) : ℝ)) ^ d := by
        have h1 := hup t
        rw [hQ_eq] at h1
        exact_mod_cast h1
      rw [div_le_div_iff₀ htd_pos hQR]
      calc (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) * (P.absNorm : ℝ) ^ k
          = (P.absNorm : ℝ) ^ k * (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) := mul_comm _ _
        _ ≤ ((t : ℝ) + 2 * (C_rep : ℝ) * (OMA.Box975.radius d (P.absNorm ^ k) : ℝ)) ^ d := hupR
        _ ≤ ((1 + Mslope) * (t : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hstep1 d
        _ = C_box * (t : ℝ) ^ d := by rw [mul_pow]
    -- Now bound ∑ P ∈ allP, ∑ k ∈ Icc 1 L, (occ(P^k) / t^d) * log P.absNorm by grouping by rational prime p ∈ N.primesLE!
    let term (P : Ideal (𝓞 K)) : ℝ :=
      ∑ k ∈ Icc 1 L,
        (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) / (t : ℝ) ^ d *
          Real.log (P.absNorm : ℝ)
    have hterm_nn : ∀ P, 0 ≤ term P := fun P =>
      Finset.sum_nonneg fun k _ => by have := Real.log_natCast_nonneg P.absNorm; positivity
    have hgroup : ∑ P ∈ allP, term P ≤
        ∑ p ∈ N.primesLE,
          ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset, term P :=
      sum_biUnion_le_of_nonneg _ _ term hterm_nn
    -- Note: if P.absNorm ^ k > N, then filter (toInt v ∈ P^k) is empty!
    have hempty_of_gt : ∀ P ∈ allP, ∀ k : ℕ, N < P.absNorm ^ k →
        ((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card = 0 := by
      intro P _ k hgt
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv hmem
      obtain ⟨hpos_v, hle_v⟩ := hnorm_le v hv
      have hdvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem (P ^ k)).mpr hmem)
      rw [map_pow] at hdvd
      have := (Nat.le_of_dvd hpos_v hdvd).trans hle_v
      omega
    -- Bound for each prime p ∈ N.primesLE
    have hper_prime (p : ℕ) (hpN : p ∈ N.primesLE) :
        let sP := (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset
        ∑ P ∈ sP, term P ≤
          if p ∣ Mbad then
            C_box * (E₀ : ℝ) * (d : ℝ) * (d : ℝ) * (Real.log (p : ℝ) * 2)
          else
            OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) *
              (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ)) +
            C_box * (d : ℝ) * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2)) := by
      intro sP
      have hp : p.Prime := Nat.prime_of_mem_primesLE hpN
      have hp_le : p ≤ N := (Nat.mem_primesLE.mp hpN).1
      have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hsP_card : (sP.card : ℝ) ≤ d := by
        have := card_primes_over_le (K := K) p hp
        rw [hfinrankZ] at this
        exact_mod_cast this
      have hP_in_allP : ∀ P ∈ sP, P ∈ allP := fun P hP => mem_biUnion.mpr ⟨p, hpN, hP⟩
      have hP_info : ∀ P ∈ sP, Prime P ∧ (p : 𝓞 K) ∈ P ∧ P.absNorm ∣ p ^ d ∧ p ≤ P.absNorm ∧
          Real.log (P.absNorm : ℝ) ≤ (d : ℝ) * Real.log (p : ℝ) := by
        intro P hP
        have hPm := Multiset.mem_toFinset.mp hP
        have hPp := UniqueFactorizationMonoid.prime_of_normalized_factor P hPm
        have hPdvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPm
        have hpP : (p : 𝓞 K) ∈ P := Ideal.dvd_iff_le.mp hPdvd (Ideal.subset_span rfl)
        have hPNdvd : P.absNorm ∣ p ^ d := by
          have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem P).mpr hpP)
          rwa [Ideal.absNorm_span_natCast, hfinrankZ] at this
        have hPpos : 0 < P.absNorm := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hPp.ne_zero)
        obtain ⟨q, hq, hqP, -, hqN⟩ := prime_ideal_absNorm_prime_pow P hPp
        have hqp : q = p := by
          by_contra hne
          have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (Ne.symm hne)
          have hbez := Nat.gcd_eq_gcd_ab p q
          rw [hcop.gcd_eq_one] at hbez
          have h1 : (1 : 𝓞 K) ∈ P := by
            have hbez' : (1 : 𝓞 K) = (p : 𝓞 K) * (Nat.gcdA p q : 𝓞 K) +
                (q : 𝓞 K) * (Nat.gcdB p q : 𝓞 K) := by
              have := congrArg (Int.castRingHom (𝓞 K)) hbez; simpa using this
            rw [hbez']
            exact P.add_mem (P.mul_mem_right _ hpP) (P.mul_mem_right _ hqP)
          exact (Ideal.isPrime_of_prime hPp).ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
        rw [hqp] at hqN
        have hp_le_P : p ≤ P.absNorm := Nat.le_of_dvd hPpos hqN
        have hlogP : Real.log (P.absNorm : ℝ) ≤ (d : ℝ) * Real.log (p : ℝ) := by
          have hle_pd : (P.absNorm : ℝ) ≤ (p : ℝ) ^ d := by
            exact_mod_cast Nat.le_of_dvd (pow_pos hp.pos d) hPNdvd
          calc Real.log (P.absNorm : ℝ) ≤ Real.log ((p : ℝ) ^ d) := Real.log_le_log (by exact_mod_cast hPpos) hle_pd
            _ = (d : ℝ) * Real.log (p : ℝ) := Real.log_pow _ _
        exact ⟨hPp, hpP, hPNdvd, hp_le_P, hlogP⟩
      -- Helper geometric sum ∑_{k ∈ Icc a b} (1 / r^k) ≤ 2 / r^a for r ≥ 2
      have hgeom (r : ℝ) (hr : 2 ≤ r) (a b : ℕ) :
          ∑ k ∈ Icc a b, (1 : ℝ) / r ^ k ≤ 2 / r ^ a := by
        have hr0 : 0 < r := by linarith
        have h1 : ∑ k ∈ Icc a b, (1 : ℝ) / r ^ k ≤ ∑ k ∈ range (b + 1), (1 / r ^ a) * (1 / r) ^ k := by
          -- Reindex k = a + j
          by_cases hab : b < a
          · rw [Icc_eq_empty (by omega)]; simp; positivity
          · push Not at hab
            have hsub : ∑ k ∈ Icc a b, (1 : ℝ) / r ^ k = ∑ j ∈ range (b - a + 1), (1 / r ^ a) * (1 / r) ^ j := by
              apply Finset.sum_bij (fun k _ => k - a)
              · intro k hk; simp only [mem_Icc] at hk; simp only [mem_range]; omega
              · intro k₁ hk₁ k₂ hk₂ heq; simp only [mem_Icc] at hk₁ hk₂; omega
              · intro j hj; simp only [mem_range] at hj
                exact ⟨j + a, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro k hk
                have hka : a ≤ k := (mem_Icc.mp hk).1
                rw [one_div_pow, one_div_mul_one_div, ← pow_add, Nat.add_sub_of_le hka]
            rw [hsub]
            exact Finset.sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by positivity)
        have h2 : ∑ k ∈ range (b + 1), (1 / r ^ a) * (1 / r) ^ k ≤ 2 / r ^ a := by
          rw [← Finset.mul_sum, geom_sum_eq (by intro h; rw [one_div, inv_eq_one] at h; linarith)]
          have hnum : (1 / r) ^ (b + 1) - 1 ≤ 0 := by
            have : (1 / r) ^ (b + 1) ≤ 1 := pow_le_one₀ (by positivity) (by rw [div_le_one hr0]; linarith)
            linarith
          have hden : 1 / r - 1 ≤ -(1 / 2 : ℝ) := by
            have : 1 / r ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr
            linarith
          have hq : ((1 / r) ^ (b + 1) - 1) / (1 / r - 1) ≤ 2 := by
            rw [div_le_iff_of_neg (by linarith)]
            have : 0 ≤ (1 / r) ^ (b + 1) := by positivity
            linarith
          calc (1 / r ^ a) * (((1 / r) ^ (b + 1) - 1) / (1 / r - 1))
              ≤ (1 / r ^ a) * 2 := mul_le_mul_of_nonneg_left hq (by positivity)
            _ = 2 / r ^ a := by ring
        exact h1.trans h2
      split_ifs with hbad
      · -- Bad prime p ∣ Mbad
        calc ∑ P ∈ sP, term P
            ≤ ∑ P ∈ sP, C_box * (E₀ : ℝ) * ((d : ℝ) * Real.log (p : ℝ)) * 2 := by
              apply Finset.sum_le_sum
              intro P hP
              obtain ⟨-, -, -, hp_le_P, hlogP⟩ := hP_info P hP
              have hP2 : (2 : ℝ) ≤ P.absNorm := by
                have := hp.two_le.trans hp_le_P; exact_mod_cast this
              calc term P ≤ ∑ k ∈ Icc 1 L, (C_box * (E₀ : ℝ) / (P.absNorm : ℝ) ^ k) * ((d : ℝ) * Real.log (p : ℝ)) := by
                    apply Finset.sum_le_sum
                    intro k hk
                    by_cases hPN : P.absNorm ^ k ≤ N
                    · exact mul_le_mul (hocc_le_generic P (hP_in_allP P hP) k (mem_Icc.mp hk).1 hPN)
                        hlogP (Real.log_natCast_nonneg _) (by positivity)
                    · rw [hempty_of_gt P (hP_in_allP P hP) k (Nat.lt_of_not_ge hPN)]
                      simp only [Nat.cast_zero, zero_div, zero_mul]
                      have := Real.log_natCast_nonneg p; positivity
                _ = C_box * (E₀ : ℝ) * ((d : ℝ) * Real.log (p : ℝ)) * ∑ k ∈ Icc 1 L, (1 : ℝ) / (P.absNorm : ℝ) ^ k := by
                    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
                _ ≤ C_box * (E₀ : ℝ) * ((d : ℝ) * Real.log (p : ℝ)) * (2 / (P.absNorm : ℝ) ^ 1) := by
                    apply mul_le_mul_of_nonneg_left (hgeom (P.absNorm : ℝ) hP2 1 L)
                    have := Real.log_natCast_nonneg p; positivity
                _ ≤ C_box * (E₀ : ℝ) * ((d : ℝ) * Real.log (p : ℝ)) * 2 := by
                    apply mul_le_mul_of_nonneg_left _ (by have := Real.log_natCast_nonneg p; positivity)
                    rw [pow_one, div_le_iff₀ (by linarith)]
                    linarith
          _ = (sP.card : ℝ) * (C_box * (E₀ : ℝ) * ((d : ℝ) * Real.log (p : ℝ)) * 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (d : ℝ) * (C_box * (E₀ : ℝ) * ((d : ℝ) * Real.log (p : ℝ)) * 2) := by
              apply mul_le_mul_of_nonneg_right hsP_card
              have := Real.log_natCast_nonneg p; positivity
          _ = C_box * (E₀ : ℝ) * (d : ℝ) * (d : ℝ) * (Real.log (p : ℝ) * 2) := by ring
      · -- Good prime ¬ p ∣ Mbad
        -- Split sP into deg1 (P.absNorm = p) and degGe2 (P.absNorm ≠ p, hence p^2 ≤ P.absNorm)
        let deg1 := sP.filter (fun P => P.absNorm = p)
        let degGe2 := sP.filter (fun P => P.absNorm ≠ p)
        have hdeg1_card : (deg1.card : ℝ) = OMA.RootsEuler975.rho f p := by
          have hnotM : ¬ p ∣ Mlink := fun h => hbad (dvd_mul_of_dvd_left h _)
          have hlinkp := hlink p hp hnotM
          rw [OMA.RootsEuler975.rho_apply, hlinkp]
          have hcard_eq : deg1.card = Nat.card {I : Ideal (𝓞 K) // I.absNorm = p} := by
            have hfinI : Finite {I : Ideal (𝓞 K) // I.absNorm = p} :=
              Ideal.finite_setOfPred_absNorm_eq p
            let : Fintype {I : Ideal (𝓞 K) // I.absNorm = p} := Fintype.ofFinite _
            rw [Nat.card_eq_fintype_card, ← Fintype.card_coe deg1]
            symm
            apply Fintype.card_of_bijective (f := fun I : {I : Ideal (𝓞 K) // I.absNorm = p} =>
              (⟨I.1, mem_filter.mpr ⟨by
                have hPprime : I.1.IsPrime := Ideal.isPrime_of_irreducible_absNorm (I.2.symm ▸ hp)
                have hPpr : Prime I.1 := Ideal.prime_of_isPrime (mt Ideal.absNorm_eq_zero_iff.mpr (I.2.symm ▸ hp.ne_zero)) hPprime
                have hpI : (p : 𝓞 K) ∈ I.1 := by have h := Ideal.absNorm_mem I.1; rwa [I.2] at h
                have hsp0 : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
                  rw [Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hp.ne_zero
                obtain ⟨Q, hQmem, hQass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hsp0
                  hPpr.irreducible (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I.1).mpr hpI))
                exact Multiset.mem_toFinset.mpr (associated_iff_eq.mp hQass ▸ hQmem), I.2⟩⟩ : deg1))
            constructor
            · intro a b h; exact Subtype.ext (congrArg (Subtype.val : deg1 → Ideal (𝓞 K)) h)
            · intro ⟨P, hP⟩; exact ⟨⟨P, (mem_filter.mp hP).2⟩, rfl⟩
          exact_mod_cast hcard_eq
        -- For P ∈ deg1: split k = 1 and k ≥ 2
        -- For P ∈ degGe2: p^2 ≤ P.absNorm so k ≥ 1 already gives 1 / p^(2*k) ≤ 1 / p^2
        have hP_bound (P : Ideal (𝓞 K)) (hP : P ∈ sP) :
            term P ≤
              (if P.absNorm = p then
                (Real.log (p : ℝ) / (p : ℝ)) * (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ))
              else 0) +
              C_box * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2)) := by
          obtain ⟨-, hpP, hPNdvd, hp_le_P, hlogP⟩ := hP_info P hP
          have hP2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          by_cases hPp : P.absNorm = p
          · rw [if_pos hPp]
            -- Split Icc 1 L into k = 1 and Icc 2 L
            by_cases hL0 : L = 0
            · simp [term, hL0]
              have := Real.log_natCast_nonneg p; positivity
            · have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL0
              have hsplitIcc : Icc 1 L = insert 1 (Icc 2 L) := by
                ext k; simp only [mem_Icc, mem_insert]; omega
              dsimp only [term]
              rw [hsplitIcc, Finset.sum_insert (by simp)]
              have hk1 : (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ 1)).card : ℝ) /
                    (t : ℝ) ^ d * Real.log (P.absNorm : ℝ) ≤
                  (Real.log (p : ℝ) / (p : ℝ)) * (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ)) := by
                rw [hPp]
                have h := hocc_le_good P (hP_in_allP P hP) p hp hbad hPp hp_le
                have := mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg p)
                linarith [show (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ)) / (p : ℝ) * Real.log (p : ℝ) =
                  (Real.log (p : ℝ) / (p : ℝ)) * (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ)) by ring]
              have hk2 : ∑ k ∈ Icc 2 L,
                    (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) /
                      (t : ℝ) ^ d * Real.log (P.absNorm : ℝ) ≤
                  C_box * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2)) := by
                calc _ ≤ ∑ k ∈ Icc 2 L, (C_box / (p : ℝ) ^ k) * ((d : ℝ) * Real.log (p : ℝ)) := by
                      apply Finset.sum_le_sum
                      intro k hk
                      by_cases hPN : P.absNorm ^ k ≤ N
                      · have := hocc_le_good_pow P (hP_in_allP P hP) p hp hbad hpP k (by have := (mem_Icc.mp hk).1; omega) hPN
                        rw [hPp] at this
                        exact mul_le_mul this hlogP (Real.log_natCast_nonneg _) (by positivity)
                      · rw [hempty_of_gt P (hP_in_allP P hP) k (Nat.lt_of_not_ge hPN)]
                        simp only [Nat.cast_zero, zero_div, zero_mul]
                        have := Real.log_natCast_nonneg p; positivity
                  _ = C_box * (d : ℝ) * Real.log (p : ℝ) * ∑ k ∈ Icc 2 L, (1 : ℝ) / (p : ℝ) ^ k := by
                      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
                  _ ≤ C_box * (d : ℝ) * Real.log (p : ℝ) * (2 / (p : ℝ) ^ 2) := by
                      apply mul_le_mul_of_nonneg_left (hgeom (p : ℝ) hP2 2 L)
                      have := Real.log_natCast_nonneg p; positivity
                  _ = C_box * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2)) := by ring
              linarith
          · rw [if_neg hPp, zero_add]
            -- Here P.absNorm ∣ p^d and P.absNorm ≥ p and P.absNorm ≠ p, so p^2 ≤ P.absNorm!
            have hp2_le : (p : ℝ) ^ 2 ≤ (P.absNorm : ℝ) := by
              obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp hPNdvd
              have hm2 : 2 ≤ m := by
                rcases m with _ | _ | m
                · rw [hm, pow_zero] at hp_le_P; have := hp.two_le; omega
                · rw [hm, pow_one] at hPp; exact absurd rfl hPp
                · omega
              have : p ^ 2 ≤ P.absNorm := hm ▸ Nat.pow_le_pow_right hp.pos hm2
              exact_mod_cast this
            have hP2' : (2 : ℝ) ≤ (P.absNorm : ℝ) := by
              have : 2 ≤ P.absNorm := hp.two_le.trans hp_le_P
              exact_mod_cast this
            calc term P ≤ ∑ k ∈ Icc 1 L, (C_box / (P.absNorm : ℝ) ^ k) * ((d : ℝ) * Real.log (p : ℝ)) := by
                  apply Finset.sum_le_sum
                  intro k hk
                  by_cases hPN : P.absNorm ^ k ≤ N
                  · exact mul_le_mul (hocc_le_good_pow P (hP_in_allP P hP) p hp hbad hpP k (mem_Icc.mp hk).1 hPN)
                      hlogP (Real.log_natCast_nonneg _) (by positivity)
                  · rw [hempty_of_gt P (hP_in_allP P hP) k (Nat.lt_of_not_ge hPN)]
                    simp only [Nat.cast_zero, zero_div, zero_mul]
                    have := Real.log_natCast_nonneg p; positivity
              _ = C_box * (d : ℝ) * Real.log (p : ℝ) * ∑ k ∈ Icc 1 L, (1 : ℝ) / (P.absNorm : ℝ) ^ k := by
                  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
              _ ≤ C_box * (d : ℝ) * Real.log (p : ℝ) * (2 / (P.absNorm : ℝ) ^ 1) := by
                  apply mul_le_mul_of_nonneg_left (hgeom (P.absNorm : ℝ) hP2' 1 L)
                  have := Real.log_natCast_nonneg p; positivity
              _ ≤ C_box * (d : ℝ) * Real.log (p : ℝ) * (2 / (p : ℝ) ^ 2) := by
                  apply mul_le_mul_of_nonneg_left _ (by have := Real.log_natCast_nonneg p; positivity)
                  rw [pow_one]
                  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hp2_le
              _ = C_box * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2)) := by ring
        calc ∑ P ∈ sP, term P
            ≤ ∑ P ∈ sP, ((if P.absNorm = p then
                  (Real.log (p : ℝ) / (p : ℝ)) * (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ))
                else 0) + C_box * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2))) :=
              Finset.sum_le_sum hP_bound
          _ = (deg1.card : ℝ) * ((Real.log (p : ℝ) / (p : ℝ)) * (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ))) +
              (sP.card : ℝ) * (C_box * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2))) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
                nsmul_eq_mul, nsmul_eq_mul]
          _ ≤ OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) *
                (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ)) +
              C_box * (d : ℝ) * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2)) := by
              rw [hdeg1_card]
              have h1 : (sP.card : ℝ) * (C_box * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2))) ≤
                  (d : ℝ) * (C_box * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2))) :=
                mul_le_mul_of_nonneg_right hsP_card (by have := Real.log_natCast_nonneg p; positivity)
              linarith
    -- Now sum hper_prime over p ∈ N.primesLE
    have hsum_upper : (∑ v ∈ OMA.Occupancy976.box d t,
          Real.log (Ideal.absNorm (Ideal.span {toInt d θ v}) : ℝ)) / (t : ℝ) ^ d ≤
        (∑ p ∈ N.primesLE, OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ))) + C_err := by
      rw [htotal_eq, Finset.sum_div]
      have hrewrite : ∑ P ∈ allP, (∑ k ∈ Icc 1 L,
            (((OMA.Occupancy976.box d t).filter (fun v => toInt d θ v ∈ P ^ k)).card : ℝ) *
              Real.log (P.absNorm : ℝ)) / (t : ℝ) ^ d = ∑ P ∈ allP, term P := by
        apply Finset.sum_congr rfl
        intro P _
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [hrewrite]
      refine hgroup.trans ?_
      refine (Finset.sum_le_sum hper_prime).trans ?_
      -- Split N.primesLE into p ∣ Mbad and ¬ p ∣ Mbad
      rw [← Finset.sum_filter_add_sum_filter_not N.primesLE (fun p => p ∣ Mbad)]
      have hbad_sum : ∑ p ∈ N.primesLE.filter (fun p => p ∣ Mbad),
            (if p ∣ Mbad then C_box * (E₀ : ℝ) * (d : ℝ) * (d : ℝ) * (Real.log (p : ℝ) * 2)
             else OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) *
                (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ)) +
              C_box * (d : ℝ) * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2))) ≤ C_bad := by
        have hsub : N.primesLE.filter (fun p => p ∣ Mbad) ⊆ Mbad.primeFactors := by
          intro p hp
          obtain ⟨hpN, hpd⟩ := mem_filter.mp hp
          exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hpN, hpd, hMbad_pos.ne'⟩
        calc ∑ p ∈ N.primesLE.filter (fun p => p ∣ Mbad),
              (if p ∣ Mbad then C_box * (E₀ : ℝ) * (d : ℝ) * (d : ℝ) * (Real.log (p : ℝ) * 2)
               else OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) *
                  (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ)) +
                C_box * (d : ℝ) * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2)))
            = ∑ p ∈ N.primesLE.filter (fun p => p ∣ Mbad),
                C_box * (E₀ : ℝ) * (d : ℝ) * (d : ℝ) * (Real.log (p : ℝ) * 2) :=
              Finset.sum_congr rfl (fun p hp => if_pos (mem_filter.mp hp).2)
          _ ≤ ∑ p ∈ Mbad.primeFactors,
                C_box * (E₀ : ℝ) * (d : ℝ) * (d : ℝ) * (Real.log (p : ℝ) * 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by
                have := Real.log_natCast_nonneg p; positivity)
          _ = C_bad := by dsimp [C_bad]; rw [Finset.mul_sum]
      have hgood_sum : ∑ p ∈ N.primesLE.filter (fun p => ¬ p ∣ Mbad),
            (if p ∣ Mbad then C_box * (E₀ : ℝ) * (d : ℝ) * (d : ℝ) * (Real.log (p : ℝ) * 2) else
              OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) *
                (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ)) +
              C_box * (d : ℝ) * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2))) ≤
          (∑ p ∈ N.primesLE, OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ))) +
            C_lin * A_wt * (K₀ : ℝ) ^ (1 / (d : ℝ)) + C_hi := by
        have heq_good : ∑ p ∈ N.primesLE.filter (fun p => ¬ p ∣ Mbad),
              (if p ∣ Mbad then C_box * (E₀ : ℝ) * (d : ℝ) * (d : ℝ) * (Real.log (p : ℝ) * 2) else
                OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) *
                  (1 + C_lin * (OMA.Box975.radius d p : ℝ) / (t : ℝ)) +
                C_box * (d : ℝ) * (d : ℝ) * 2 * (Real.log (p : ℝ) / ((p : ℝ) ^ 2))) =
            (∑ p ∈ N.primesLE.filter (fun p => ¬ p ∣ Mbad),
              OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ))) +
            (C_lin / (t : ℝ)) * (∑ p ∈ N.primesLE.filter (fun p => ¬ p ∣ Mbad),
              OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) * (OMA.Box975.radius d p : ℝ)) +
            (C_box * (d : ℝ) * (d : ℝ) * 2) * (∑ p ∈ N.primesLE.filter (fun p => ¬ p ∣ Mbad),
              Real.log (p : ℝ) / ((p : ℝ) ^ 2)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro p hp
          rw [if_neg (mem_filter.mp hp).2]
          ring
        rw [heq_good]
        have h1 : ∑ p ∈ N.primesLE.filter (fun p => ¬ p ∣ Mbad),
              OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) ≤
            ∑ p ∈ N.primesLE, OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun p _ _ => by simp only [OMA.RootsEuler975.rho_apply]; have := Real.log_natCast_nonneg p; positivity)
        have h2 : (C_lin / (t : ℝ)) * (∑ p ∈ N.primesLE.filter (fun p => ¬ p ∣ Mbad),
              OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) * (OMA.Box975.radius d p : ℝ)) ≤
            C_lin * A_wt * (K₀ : ℝ) ^ (1 / (d : ℝ)) := by
          have hrho_le : ∀ p ∈ N.primesLE.filter (fun p => ¬ p ∣ Mbad),
              OMA.RootsEuler975.rho f p ≤ (d : ℝ) := by
            intro p hp
            obtain ⟨hpN, hnd⟩ := mem_filter.mp hp
            have hpp := Nat.prime_of_mem_primesLE hpN
            have hnotM : ¬ p ∣ Mlink := fun h => hnd (dvd_mul_of_dvd_left h _)
            have hlinkp := hlink p hpp hnotM
            rw [OMA.RootsEuler975.rho_apply, hlinkp]
            -- Count of norm-p ideals ≤ card of normalizedFactors (span {p}) ≤ d
            have hcard_le : Nat.card {I : Ideal (𝓞 K) // I.absNorm = p} ≤ d := by
              have hfinI : Finite {I : Ideal (𝓞 K) // I.absNorm = p} :=
                Ideal.finite_setOfPred_absNorm_eq p
              let : Fintype {I : Ideal (𝓞 K) // I.absNorm = p} := Fintype.ofFinite _
              rw [Nat.card_eq_fintype_card]
              have hle_c := card_primes_over_le (K := K) p hpp
              rw [hfinrankZ] at hle_c
              refine le_trans ?_ hle_c
              rw [← Fintype.card_coe]
              apply Fintype.card_le_of_injective (fun I : {I : Ideal (𝓞 K) // I.absNorm = p} =>
                (⟨I.1, by
                  have hPprime : I.1.IsPrime := Ideal.isPrime_of_irreducible_absNorm (I.2.symm ▸ hpp)
                  have hPpr : Prime I.1 := Ideal.prime_of_isPrime (mt Ideal.absNorm_eq_zero_iff.mpr (I.2.symm ▸ hpp.ne_zero)) hPprime
                  have hpI : (p : 𝓞 K) ∈ I.1 := by have h := Ideal.absNorm_mem I.1; rwa [I.2] at h
                  have hsp0 : Ideal.span {(p : 𝓞 K)} ≠ ⊥ := by
                    rw [Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hpp.ne_zero
                  obtain ⟨Q, hQmem, hQass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hsp0
                    hPpr.irreducible (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I.1).mpr hpI))
                  exact Multiset.mem_toFinset.mpr (associated_iff_eq.mp hQass ▸ hQmem)⟩ :
                    (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset))
              intro a b h
              exact Subtype.ext (congrArg (Subtype.val :
                ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 K)})).toFinset) → Ideal (𝓞 K)) h)
            exact_mod_cast hcard_le
          have hsum_wt : ∑ p ∈ N.primesLE.filter (fun p => ¬ p ∣ Mbad),
                OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) * (OMA.Box975.radius d p : ℝ) ≤
              A_wt * (N : ℝ) ^ (1 / (d : ℝ)) := by
            calc _ ≤ ∑ p ∈ N.primesLE.filter (fun p => ¬ p ∣ Mbad),
                  (d : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) * (OMA.Box975.radius d p : ℝ) :=
                  Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (hrho_le p hp) (div_nonneg (Real.log_natCast_nonneg p) (by positivity)))
                    (Nat.cast_nonneg _)
              _ ≤ ∑ p ∈ N.primesLE, (d : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) * (OMA.Box975.radius d p : ℝ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                    (fun p _ _ => by have := Real.log_natCast_nonneg p; positivity)
              _ ≤ A_wt * (N : ℝ) ^ (1 / (d : ℝ)) := hwt N
          have hNrpow : (N : ℝ) ^ (1 / (d : ℝ)) = (K₀ : ℝ) ^ (1 / (d : ℝ)) * (t : ℝ) := by
            have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
            dsimp [N]
            rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast (t : ℝ) d, ← Real.rpow_mul htR.le, mul_one_div_cancel hdR, Real.rpow_one]
          calc (C_lin / (t : ℝ)) * (∑ p ∈ N.primesLE.filter (fun p => ¬ p ∣ Mbad),
                OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) * (OMA.Box975.radius d p : ℝ))
              ≤ (C_lin / (t : ℝ)) * (A_wt * (N : ℝ) ^ (1 / (d : ℝ))) :=
                mul_le_mul_of_nonneg_left hsum_wt (by positivity)
            _ = C_lin * A_wt * (K₀ : ℝ) ^ (1 / (d : ℝ)) := by rw [hNrpow]; field_simp
        have h3 : (C_box * (d : ℝ) * (d : ℝ) * 2) *
              (∑ p ∈ N.primesLE.filter (fun p => ¬ p ∣ Mbad), Real.log (p : ℝ) / ((p : ℝ) ^ 2)) ≤ C_hi := by
          dsimp [C_hi, S_p2]
          exact mul_le_mul_of_nonneg_left
            (hsum_p2.sum_le_tsum _ fun p _ => div_nonneg (Real.log_natCast_nonneg p) (by positivity))
            (by positivity)
        linarith
      exact (add_le_add hbad_sum hgood_sum).trans_eq (by dsimp [C_err]; ring)
    -- Combine Way 1 (hlow) and Way 2 (hsum_upper)
    have hlow_div : (d : ℝ) * Real.log (t : ℝ) - C₁ ≤
        (∑ v ∈ OMA.Occupancy976.box d t,
          Real.log (Ideal.absNorm (Ideal.span {toInt d θ v}) : ℝ)) / (t : ℝ) ^ d := by
      rw [le_div_iff₀ htd_pos, mul_comm]
      exact hlow t ht
    have hlogN : Real.log (N : ℝ) = Real.log (K₀ : ℝ) + (d : ℝ) * Real.log (t : ℝ) := by
      dsimp [N]
      rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    linarith
  -- Transfer from K₀ * t^d to arbitrary large N
  refine ⟨C_tot, ?_⟩
  filter_upwards [eventually_ge_atTop (K₀ * (4 * d + 2) ^ d)] with N hN
  -- Choose t := radius d (N / K₀), so K₀ * t^d ≤ N < K₀ * (t + 1)^d ≤ 2^d * K₀ * t^d
  let t := OMA.Box975.radius d (N / K₀)
  have ht_ge : 4 * d + 2 ≤ t := by
    apply Nat.le_findGreatest
    · exact (le_self_pow₀ (by omega : 1 ≤ 4 * d + 2) hd_pos.ne').trans
        ((Nat.le_div_iff_mul_le hK₀_pos).mpr (by simpa [mul_comm] using hN))
    · exact (Nat.le_div_iff_mul_le hK₀_pos).mpr (by simpa [mul_comm] using hN)
  have ht_pos : 0 < t := by omega
  have hle_N : K₀ * t ^ d ≤ N := by
    have := OMA.Box975.radius_pow (d := d) (q := N / K₀) hd_pos
    have h1 := Nat.mul_le_mul_left K₀ this
    exact h1.trans (Nat.mul_div_le N K₀)
  have hlt_succ : N < K₀ * (t + 1) ^ d := by
    have h1 : N / K₀ < (t + 1) ^ d := OMA.Box975.lt_succ_radius_pow (q := N / K₀) hd_pos
    have h2 : N / K₀ + 1 ≤ (t + 1) ^ d := h1
    have h3 : N < K₀ * (N / K₀ + 1) := by
      have := Nat.lt_mul_div_succ N hK₀_pos
      linarith
    exact h3.trans_le (Nat.mul_le_mul_left K₀ h2)
  have hle_2d : (N : ℝ) ≤ (2 : ℝ) ^ d * ((K₀ * t ^ d : ℕ) : ℝ) := by
    have h1 : (t + 1) ^ d ≤ (2 * t) ^ d := Nat.pow_le_pow_left (by omega) d
    have h2 : N ≤ 2 ^ d * (K₀ * t ^ d) := by
      calc N ≤ K₀ * (t + 1) ^ d := hlt_succ.le
        _ ≤ K₀ * (2 * t) ^ d := Nat.mul_le_mul_left K₀ h1
        _ = 2 ^ d * (K₀ * t ^ d) := by rw [mul_pow]; ring
    exact_mod_cast h2
  have hlog_cmp : Real.log (N : ℝ) ≤ Real.log ((K₀ * t ^ d : ℕ) : ℝ) + (d : ℝ) * Real.log 2 := by
    have hpos1 : (0 : ℝ) < ((K₀ * t ^ d : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hK₀_pos (pow_pos ht_pos d)
    have hposN : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hpos1 (by exact_mod_cast hle_N)
    calc Real.log (N : ℝ) ≤ Real.log ((2 : ℝ) ^ d * ((K₀ * t ^ d : ℕ) : ℝ)) :=
          Real.log_le_log hposN hle_2d
      _ = Real.log ((K₀ * t ^ d : ℕ) : ℝ) + (d : ℝ) * Real.log 2 := by
          rw [Real.log_mul (by positivity) hpos1.ne', Real.log_pow, add_comm]
  have hmono : ∑ p ∈ (K₀ * t ^ d).primesLE, OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) ≤
      ∑ p ∈ N.primesLE, OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono hle_N)
      (fun p _ _ => by simp only [OMA.RootsEuler975.rho_apply]; have := Real.log_natCast_nonneg p; positivity)
  have hc := hcore t ht_ge
  calc Real.log (N : ℝ) - C_tot
      ≤ Real.log ((K₀ * t ^ d : ℕ) : ℝ) - (C₁ + Real.log (K₀ : ℝ) + C_err) := by
        dsimp [C_tot]; linarith
    _ ≤ ∑ p ∈ (K₀ * t ^ d).primesLE, OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) := hc
    _ ≤ ∑ p ∈ N.primesLE, OMA.RootsEuler975.rho f p * (Real.log (p : ℝ) / (p : ℝ)) := hmono

end OMA.MertensLower976
end


/-
## Erdős (1952) Main Proof: Lemmas 1–5 and Contradiction with Lemma 6

We combine the sharp upper and lower root-weighted Mertens bounds (`Sharp976.close` and
`MertensLower976.mertens_rho_lower`) to obtain the interval prime reciprocal estimates `Σ₁, Σ₂, Σ₃`
without invoking the Prime Ideal Theorem, then prove Erdős (1952) Lemmas 1–5 and derive the
contradiction against Lemma 6 (`Small976.of_mertens`).
-/

section
namespace OMA.Erdos976Main

open Finset Filter Polynomial Real Asymptotics
open OMA.RootsEuler975

/-- Lower bound on the number of `k ∈ [1, n]` with `q ∣ f(k)`. -/
lemma count_mod_ge (f : ℤ[X]) (n q : ℕ) (hq : 0 < q) :
    ((n / q : ℕ) : ℝ) * rho f q ≤
      (((Icc 1 n).filter (fun k : ℕ => (q : ℤ) ∣ f.eval (k : ℤ))).card : ℝ) := by
  classical
  let R := (range q).filter (fun r : ℕ => (q : ℤ) ∣ f.eval (r : ℤ))
  let T := (Icc 1 n).filter (fun k : ℕ => (q : ℤ) ∣ f.eval (k : ℤ))
  have hsub : ((range (n / q)) ×ˢ R).card ≤ T.card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 * q + if p.2 = 0 then q else p.2)
    · intro p hp
      obtain ⟨hj, hr⟩ := mem_product.mp hp
      have hjlt : p.1 < n / q := mem_range.mp hj
      obtain ⟨hrlt, hrdvd⟩ := mem_filter.mp hr
      have hrlt' : p.2 < q := mem_range.mp hrlt
      have h1 : 1 ≤ p.1 * q + if p.2 = 0 then q else p.2 := by
        split_ifs with h0 <;> omega
      have h2 : p.1 * q + (if p.2 = 0 then q else p.2) ≤ n := by
        have hstep : p.1 * q + (if p.2 = 0 then q else p.2) ≤ (p.1 + 1) * q := by
          split_ifs with h0
          · ring_nf; omega
          · rw [add_mul, one_mul]; omega
        have hmul : (p.1 + 1) * q ≤ (n / q) * q := Nat.mul_le_mul_right q hjlt
        exact hstep.trans (hmul.trans (Nat.div_mul_le_self n q))
      rw [Finset.mem_coe]
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, h2⟩, ?_⟩
      have hmod : (p.1 * q + if p.2 = 0 then q else p.2) ≡ p.2 [MOD q] := by
        change (p.1 * q + if p.2 = 0 then q else p.2) % q = p.2 % q
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
        split_ifs with h0
        · simp [h0]
        · rfl
      have hdiff := dvd_trans (Int.natCast_modEq_iff.mpr hmod.symm).dvd
        (sub_dvd_eval_sub ((p.1 * q + if p.2 = 0 then q else p.2 : ℕ) : ℤ) (p.2 : ℤ) f)
      simpa using dvd_add hdiff hrdvd
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have hr₁ : p₁.2 < q := mem_range.mp (mem_filter.mp (mem_product.mp hp₁).2).1
      have hr₂ : p₂.2 < q := mem_range.mp (mem_filter.mp (mem_product.mp hp₂).2).1
      have hmod1 : (p₁.1 * q + if p₁.2 = 0 then q else p₁.2) % q = p₁.2 := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
        split_ifs with h0
        · simp [h0]
        · exact Nat.mod_eq_of_lt hr₁
      have hmod2 : (p₂.1 * q + if p₂.2 = 0 then q else p₂.2) % q = p₂.2 := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
        split_ifs with h0
        · simp [h0]
        · exact Nat.mod_eq_of_lt hr₂
      have hr_eq : p₁.2 = p₂.2 := by rw [← hmod1, heq, hmod2]
      apply Prod.ext _ hr_eq
      rw [hr_eq] at heq
      have hmul_eq : p₁.1 * q = p₂.1 * q := Nat.add_right_cancel heq
      exact Nat.eq_of_mul_eq_mul_right hq hmul_eq
  rw [card_product, card_range] at hsub
  rw [rho_apply, Nat.count_eq_card_filter_range]
  exact_mod_cast hsub

/-- Multiplicativity of `rho f` over a finset of distinct primes. -/
lemma rho_prod_of_primes (f : ℤ[X]) (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) :
    rho f (T.prod id) = ∏ q ∈ T, rho f q := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_pr : a.Prime := hT a (mem_insert_self a s)
    have hs_pr : ∀ q ∈ s, q.Prime := fun q hq => hT q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime a (s.prod id) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      have hne : a ≠ q := fun h => ha (h ▸ hq)
      exact (Nat.coprime_primes ha_pr (hs_pr q hq)).mpr hne
    change rho f (a * s.prod id) = rho f a * ∏ q ∈ s, rho f q
    rw [(RootsEuler975.multiplicative f).2 hcop, ih hs_pr]

/-- `rho f n ≥ 1` whenever `0 < rho f n` (since `rho f n` is a natural number cast). -/
lemma one_le_rho_of_pos (f : ℤ[X]) (n : ℕ) (h : 0 < rho f n) : (1 : ℝ) ≤ rho f n := by
  rw [rho_apply] at h ⊢
  have hnat : 0 < Nat.count (fun r : ℕ => (n : ℤ) ∣ f.eval (r : ℤ)) n := by exact_mod_cast h
  exact_mod_cast hnat

/-- Harmonic sum lower bound: `log (b / a) ≤ ∑_{k ∈ [a, b)} 1 / k` for `1 ≤ a ≤ b`. -/
lemma harmonic_Ico_ge_log (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log ((b : ℝ) / (a : ℝ)) ≤ ∑ k ∈ Ico a b, (1 : ℝ) / (k : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    simp [div_self haR.ne']
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm]
    have hm1 : 1 ≤ m := ha.trans hm
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
    have haR : (0 : ℝ) < a := by exact_mod_cast ha
    have hstep : Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≤ (1 : ℝ) / (m : ℝ) := by
      have h1 : ((m + 1 : ℕ) : ℝ) / (m : ℝ) = 1 + 1 / (m : ℝ) := by push_cast; field_simp
      rw [h1]
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hsplit : Real.log (((m + 1 : ℕ) : ℝ) / (a : ℝ)) =
        Real.log ((m : ℝ) / (a : ℝ)) + Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    linarith

/-- Interval prime reciprocal lower bound directly from the sharp upper and lower Mertens bounds. -/
lemma sum_inv_primes_interval_lower (f : ℤ[X]) (A_up A_lo U : ℝ) (N₀ : ℕ)
    (hU : 1 ≤ U) (_hAup_nn : 0 ≤ A_up) (_hAlo_nn : 0 ≤ A_lo) (hN₀ : 2 ≤ N₀)
    (hm_up : ∀ N : ℕ, N₀ ≤ N → ∑ p ∈ N.primesLE, rho f p * (Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log (N : ℝ) + A_up)
    (hm_lo : ∀ N : ℕ, N₀ ≤ N → Real.log (N : ℝ) - A_lo ≤ ∑ p ∈ N.primesLE, rho f p * (Real.log (p : ℝ) / (p : ℝ)))
    (hrho : ∀ p : ℕ, p.Prime → rho f p ≤ U)
    (A B : ℕ) (hA : N₀ ≤ A) (hAB : A < B)
    (hgap : 2 * (A_up + A_lo + 1) ≤ Real.log ((B : ℝ) / (A : ℝ))) :
    Real.log ((B : ℝ) / (A : ℝ)) / (2 * U * Real.log (B : ℝ)) ≤
      ∑ p ∈ (B.primesLE \ A.primesLE).filter (fun p => 0 < rho f p), (1 : ℝ) / (p : ℝ) := by
  have hApos : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast (show 2 ≤ B by omega)
  have hlogB : 0 < Real.log (B : ℝ) := Real.log_pos (by linarith)
  have hsub : A.primesLE ⊆ B.primesLE := Nat.primesLE_mono hAB.le
  have hdiff_lo : Real.log ((B : ℝ) / (A : ℝ)) / 2 ≤
      ∑ p ∈ B.primesLE \ A.primesLE, rho f p * (Real.log (p : ℝ) / (p : ℝ)) := by
    have h1 := hm_lo B (hA.trans hAB.le)
    have h2 := hm_up A hA
    have hsum := Finset.sum_sdiff (s₁ := A.primesLE) (s₂ := B.primesLE)
      (f := fun p => rho f p * (Real.log (p : ℝ) / (p : ℝ))) hsub
    rw [Real.log_div hBpos.ne' hApos.ne'] at hgap ⊢
    linarith
  have hdiff_up : ∑ p ∈ B.primesLE \ A.primesLE, rho f p * (Real.log (p : ℝ) / (p : ℝ)) ≤
      (U * Real.log (B : ℝ)) *
        ∑ p ∈ (B.primesLE \ A.primesLE).filter (fun p => 0 < rho f p), (1 : ℝ) / (p : ℝ) := by
    have hfilt : ∑ p ∈ B.primesLE \ A.primesLE, rho f p * (Real.log (p : ℝ) / (p : ℝ)) =
        ∑ p ∈ (B.primesLE \ A.primesLE).filter (fun p => 0 < rho f p),
          rho f p * (Real.log (p : ℝ) / (p : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not (B.primesLE \ A.primesLE) (fun p => 0 < rho f p)]
      have hz : ∑ p ∈ (B.primesLE \ A.primesLE).filter (fun p => ¬ 0 < rho f p),
          rho f p * (Real.log (p : ℝ) / (p : ℝ)) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        have hle0 : rho f p ≤ 0 := not_lt.mp (mem_filter.mp hp).2
        have hge0 : 0 ≤ rho f p := by rw [rho_apply]; positivity
        have h0 : rho f p = 0 := le_antisymm hle0 hge0
        rw [h0, zero_mul]
      rw [hz, add_zero]
    rw [hfilt, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpB := (mem_sdiff.mp (mem_filter.mp hp).1).1
    have hpp := Nat.prime_of_mem_primesLE hpB
    have hp_le_B : (p : ℝ) ≤ (B : ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hpB).1
    have hlogp : Real.log (p : ℝ) ≤ Real.log (B : ℝ) :=
      Real.log_le_log (by exact_mod_cast hpp.pos) hp_le_B
    have hrhop : rho f p ≤ U := hrho p hpp
    have hppos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    calc rho f p * (Real.log (p : ℝ) / (p : ℝ))
        = (rho f p * Real.log (p : ℝ)) * (1 / (p : ℝ)) := by ring
      _ ≤ (U * Real.log (B : ℝ)) * (1 / (p : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul hrhop hlogp (Real.log_natCast_nonneg p) (by linarith)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * U * Real.log (B : ℝ))]
  have hcomb := hdiff_lo.trans hdiff_up
  linarith [show (∑ p ∈ (B.primesLE \ A.primesLE).filter (fun p => 0 < rho f p), (1 : ℝ) / (p : ℝ)) *
      (2 * U * Real.log (B : ℝ)) =
      2 * ((U * Real.log (B : ℝ)) *
        ∑ p ∈ (B.primesLE \ A.primesLE).filter (fun p => 0 < rho f p), (1 : ℝ) / (p : ℝ)) by ring]

/-- Dyadic prime reciprocal upper bound using only `Chebyshev.theta_le_log4_mul_x`. -/
lemma sum_inv_primes_dyadic_blocks (m k : ℕ) (hm : 1 ≤ m) :
    ∑ q ∈ ((2 ^ (m + k) : ℕ).primesLE \ (2 ^ m : ℕ).primesLE), (1 : ℝ) / (q : ℝ) ≤
      (2 * Real.log 4 / Real.log 2) * (k : ℝ) / (m : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsub1 : (2 ^ m : ℕ).primesLE ⊆ (2 ^ (m + k) : ℕ).primesLE :=
      Nat.primesLE_mono (Nat.pow_le_pow_right (by omega) (by omega))
    have hsub2 : (2 ^ (m + k) : ℕ).primesLE ⊆ (2 ^ (m + (k + 1)) : ℕ).primesLE :=
      Nat.primesLE_mono (Nat.pow_le_pow_right (by omega) (by omega))
    have hsplit : (2 ^ (m + (k + 1)) : ℕ).primesLE \ (2 ^ m : ℕ).primesLE =
        ((2 ^ (m + (k + 1)) : ℕ).primesLE \ (2 ^ (m + k) : ℕ).primesLE) ∪
          ((2 ^ (m + k) : ℕ).primesLE \ (2 ^ m : ℕ).primesLE) := by
      ext q; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro ⟨h1, h2⟩
        by_cases h3 : q ∈ (2 ^ (m + k) : ℕ).primesLE
        · exact Or.inr ⟨h3, h2⟩
        · exact Or.inl ⟨h1, h3⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, fun h => h2 (hsub1 h)⟩
        · exact ⟨hsub2 h1, h2⟩
    have hdisj : Disjoint ((2 ^ (m + (k + 1)) : ℕ).primesLE \ (2 ^ (m + k) : ℕ).primesLE)
        ((2 ^ (m + k) : ℕ).primesLE \ (2 ^ m : ℕ).primesLE) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    rw [hsplit, Finset.sum_union hdisj]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + k) := by positivity
    have hblock : ∑ q ∈ (2 ^ (m + (k + 1)) : ℕ).primesLE \ (2 ^ (m + k) : ℕ).primesLE, (1 : ℝ) / (q : ℝ) ≤
        (2 * Real.log 4 / Real.log 2) / (m : ℝ) := by
      have h1 : ∀ q ∈ (2 ^ (m + (k + 1)) : ℕ).primesLE \ (2 ^ (m + k) : ℕ).primesLE,
          (1 : ℝ) / (q : ℝ) ≤ Real.log (q : ℝ) / ((2 : ℝ) ^ (m + k) * ((m : ℝ) * Real.log 2)) := by
        intro q hq
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hq
        have hqp := Nat.prime_of_mem_primesLE h1
        have hqgt : 2 ^ (m + k) < q := by
          by_contra! hle
          exact h2 (Nat.mem_primesLE.mpr ⟨hle, hqp⟩)
        have hqR : (2 : ℝ) ^ (m + k) ≤ (q : ℝ) := by exact_mod_cast hqgt.le
        have hlogq : (m : ℝ) * Real.log 2 ≤ Real.log (q : ℝ) := by
          have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + k) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          calc (m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ m) := (Real.log_pow 2 m).symm
            _ ≤ Real.log (q : ℝ) := Real.log_le_log (by positivity) (hpow.trans hqR)
        rw [div_le_div_iff₀ (by exact_mod_cast hqp.pos) (by positivity)]
        nlinarith [mul_le_mul hqR hlogq (by positivity) (by positivity)]
      have htheta : ∑ q ∈ (2 ^ (m + (k + 1)) : ℕ).primesLE \ (2 ^ (m + k) : ℕ).primesLE, Real.log (q : ℝ) ≤
          Real.log 4 * ((2 ^ (m + (k + 1)) : ℕ) : ℝ) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset
          (fun p _ _ => Real.log_natCast_nonneg p)).trans ?_
        rw [← Chebyshev.theta_eq_sum_primesLE_log]
        exact Chebyshev.theta_le_log4_mul_x (by positivity)
      calc ∑ q ∈ (2 ^ (m + (k + 1)) : ℕ).primesLE \ (2 ^ (m + k) : ℕ).primesLE, (1 : ℝ) / (q : ℝ)
          ≤ ∑ q ∈ (2 ^ (m + (k + 1)) : ℕ).primesLE \ (2 ^ (m + k) : ℕ).primesLE,
              Real.log (q : ℝ) / ((2 : ℝ) ^ (m + k) * ((m : ℝ) * Real.log 2)) :=
            Finset.sum_le_sum h1
        _ = (∑ q ∈ (2 ^ (m + (k + 1)) : ℕ).primesLE \ (2 ^ (m + k) : ℕ).primesLE, Real.log (q : ℝ)) /
              ((2 : ℝ) ^ (m + k) * ((m : ℝ) * Real.log 2)) := (Finset.sum_div _ _ _).symm
        _ ≤ (Real.log 4 * ((2 ^ (m + (k + 1)) : ℕ) : ℝ)) /
              ((2 : ℝ) ^ (m + k) * ((m : ℝ) * Real.log 2)) :=
            div_le_div_of_nonneg_right htheta (by positivity)
        _ = (2 * Real.log 4 / Real.log 2) / (m : ℝ) := by
            push_cast
            rw [← add_assoc, pow_succ]
            field_simp
    calc _ ≤ (2 * Real.log 4 / Real.log 2) / (m : ℝ) + (2 * Real.log 4 / Real.log 2) * (k : ℝ) / (m : ℝ) :=
          add_le_add hblock ih
      _ = (2 * Real.log 4 / Real.log 2) * ((k + 1 : ℕ) : ℝ) / (m : ℝ) := by push_cast; ring

/-- Sum of `1 / T.prod` over `r`-element subsets of `D` is bounded by `(∑_{q ∈ D} 1 / q)^r`. -/
lemma sum_powersetCard_inv_prod_le_pow (D : Finset ℕ) (r : ℕ) :
    ∑ T ∈ D.powersetCard r, (1 : ℝ) / ((T.prod id : ℕ) : ℝ) ≤ (∑ q ∈ D, (1 : ℝ) / (q : ℝ)) ^ r := by
  classical
  have hpow : (∑ q ∈ D, (1 : ℝ) / (q : ℝ)) ^ r =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin r => D), ∏ i : Fin r, (1 : ℝ) / (v i : ℝ) := by
    have h1 := Finset.prod_univ_sum (t := fun _ : Fin r => D) (f := fun (_ : Fin r) (q : ℕ) => (1 : ℝ) / (q : ℝ))
    simpa [Finset.prod_const] using h1
  rw [hpow]
  let emb : Finset ℕ → (Fin r → ℕ) := fun T =>
    if h : T.card = r then fun i => (T.orderIsoOfFin h i : ℕ) else fun _ => 0
  let img := (D.powersetCard r).image emb
  have hinj : Set.InjOn emb (D.powersetCard r) := by
    intro T₁ hT₁ T₂ hT₂ heq
    have hc₁ : T₁.card = r := (mem_powersetCard.mp hT₁).2
    have hc₂ : T₂.card = r := (mem_powersetCard.mp hT₂).2
    ext x
    constructor
    · intro hx
      let i := (T₁.orderIsoOfFin hc₁).symm ⟨x, hx⟩
      have h1 : emb T₁ i = x := by
        simp only [emb, dif_pos hc₁, i, OrderIso.apply_symm_apply]
      have h2 : emb T₂ i = x := by rw [← heq, h1]
      simp only [emb, dif_pos hc₂] at h2
      rw [← h2]
      exact (T₂.orderIsoOfFin hc₂ i).2
    · intro hx
      let i := (T₂.orderIsoOfFin hc₂).symm ⟨x, hx⟩
      have h2 : emb T₂ i = x := by
        simp only [emb, dif_pos hc₂, i, OrderIso.apply_symm_apply]
      have h1 : emb T₁ i = x := by rw [heq, h2]
      simp only [emb, dif_pos hc₁] at h1
      rw [← h1]
      exact (T₁.orderIsoOfFin hc₁ i).2
  have hsub : img ⊆ Fintype.piFinset (fun _ : Fin r => D) := by
    intro v hv
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hv
    obtain ⟨hTD, hTc⟩ := mem_powersetCard.mp hT
    rw [Fintype.mem_piFinset]
    intro i
    simp only [emb, dif_pos hTc]
    exact hTD (T.orderIsoOfFin hTc i).2
  have hval : ∀ T ∈ D.powersetCard r,
      (1 : ℝ) / ((T.prod id : ℕ) : ℝ) = ∏ i : Fin r, (1 : ℝ) / (emb T i : ℝ) := by
    intro T hT
    have hTc : T.card = r := (mem_powersetCard.mp hT).2
    simp only [emb, dif_pos hTc, one_div, Finset.prod_inv_distrib]
    congr 1
    rw [Nat.cast_prod, ← Finset.prod_coe_sort T]
    exact (Fintype.prod_equiv (T.orderIsoOfFin hTc).toEquiv _ _ (fun _ => rfl)).symm
  calc ∑ T ∈ D.powersetCard r, (1 : ℝ) / ((T.prod id : ℕ) : ℝ)
      = ∑ T ∈ D.powersetCard r, ∏ i : Fin r, (1 : ℝ) / (emb T i : ℝ) :=
        Finset.sum_congr rfl hval
    _ = ∑ v ∈ img, ∏ i : Fin r, (1 : ℝ) / (v i : ℝ) :=
        (Finset.sum_image (f := fun v : Fin r → ℕ => ∏ i : Fin r, (1 : ℝ) / (v i : ℝ))
          (fun a ha b hb h => hinj ha hb h)).symm
    _ ≤ ∑ v ∈ Fintype.piFinset (fun _ : Fin r => D), ∏ i : Fin r, (1 : ℝ) / (v i : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)

/-- Semiprime divisor sets `QSet`, `PSet`, `ASet`, and divisor count `dPlus` from Erdős (1952). -/
noncomputable def QSet (f : ℤ[X]) (x : ℕ) : Finset ℕ :=
  (⌊(x : ℝ) ^ (1 / 100 : ℝ)⌋₊.primesLE).filter
    (fun q => Real.exp ((Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) < (q : ℝ) ∧ 0 < rho f q)

noncomputable def PSet (f : ℤ[X]) (x q : ℕ) : Finset ℕ :=
  ((x / q).primesLE).filter
    (fun p => (x : ℝ) / ((q : ℝ) * Real.log (Real.log (x : ℝ))) < (p : ℝ) ∧
      (x : ℝ) ^ (1 / 2 : ℝ) < (p : ℝ) ∧ 0 < rho f p)

noncomputable def ASet (f : ℤ[X]) (x : ℕ) : Finset ℕ :=
  (QSet f x).biUnion (fun q => (PSet f x q).image (fun p => p * q))

noncomputable def dPlus (f : ℤ[X]) (x k : ℕ) : ℕ :=
  ((ASet f x).filter (fun a : ℕ => (a : ℤ) ∣ f.eval (k : ℤ))).card

/-- Unique recovery of `(p, q)` from `a = p * q` when `q < p` are primes. -/
lemma prime_mul_eq_iff {p₁ q₁ p₂ q₂ : ℕ} (hp₁ : p₁.Prime) (_hq₁ : q₁.Prime)
    (hp₂ : p₂.Prime) (hq₂ : q₂.Prime) (h₁ : q₁ < p₁) (h₂ : q₂ < p₂)
    (heq : p₁ * q₁ = p₂ * q₂) : p₁ = p₂ ∧ q₁ = q₂ := by
  have hdvd : p₁ ∣ p₂ * q₂ := ⟨q₁, heq.symm⟩
  rcases hp₁.dvd_mul.mp hdvd with h | h
  · have hp : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp h
    subst hp
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp₁.pos heq⟩
  · have hpq : p₁ = q₂ := (Nat.prime_dvd_prime_iff_eq hp₁ hq₂).mp h
    subst hpq
    have hqp : q₁ = p₂ := Nat.eq_of_mul_eq_mul_left hp₁.pos (by linarith)
    omega

/-- Basic asymptotic helper: `log n`, `log log n`, `log log log n → ∞`. -/
lemma tendsto_log_nat : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma tendsto_log_log_nat : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_nat

lemma tendsto_log_log_log_nat :
    Tendsto (fun n : ℕ => Real.log (Real.log (Real.log (n : ℝ)))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_log_nat

/-- `Σ₁`: lower bound on `∑_{q ∈ QSet f x} 1 / q`. -/
lemma sum_inv_primes_QSet_lower (f : ℤ[X]) (A_up A_lo U : ℝ) (N₀ : ℕ)
    (hU : 1 ≤ U) (hAup_nn : 0 ≤ A_up) (hAlo_nn : 0 ≤ A_lo) (hN₀ : 2 ≤ N₀)
    (hm_up : ∀ N : ℕ, N₀ ≤ N → ∑ p ∈ N.primesLE, rho f p * (Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log (N : ℝ) + A_up)
    (hm_lo : ∀ N : ℕ, N₀ ≤ N → Real.log (N : ℝ) - A_lo ≤ ∑ p ∈ N.primesLE, rho f p * (Real.log (p : ℝ) / (p : ℝ)))
    (hrho : ∀ p : ℕ, p.Prime → rho f p ≤ U) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ x : ℕ in atTop,
      c₁ * Real.log (Real.log (x : ℝ)) ≤ ∑ q ∈ QSet f x, (1 : ℝ) / (q : ℝ) := by
  let M : ℕ := max 2 ⌈Real.exp (2 * (A_up + A_lo + 1))⌉₊
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
  have hlogM_ge : 2 * (A_up + A_lo + 1) ≤ Real.log (M : ℝ) := by
    have h1 : Real.exp (2 * (A_up + A_lo + 1)) ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 ⌈Real.exp (2 * (A_up + A_lo + 1))⌉₊)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  let j₀ : ℕ := N₀ + 1
  have hMj₀ : ∀ j : ℕ, j₀ ≤ j → N₀ ≤ M ^ j := fun j hj =>
    (Nat.lt_pow_self (show 1 < M by omega) (n := j₀)).le.trans
      (Nat.pow_le_pow_right (by omega) hj) |> fun h => (show N₀ ≤ j₀ by omega).trans h
  refine ⟨1 / (4 * U), by positivity, ?_⟩
  have hev_L1 : ∀ᶠ x : ℕ in atTop,
      max (400 * Real.log (M : ℝ)) (max ((200 * (j₀ + 3 : ℝ) * Real.log (M : ℝ)) ^ 3) (1000 ^ 3 : ℝ)) ≤
        Real.log (x : ℝ) :=
    tendsto_log_nat.eventually_ge_atTop _
  have hev_L2 : ∀ᶠ x : ℕ in atTop, 6 * Real.log 1000 ≤ Real.log (Real.log (x : ℝ)) :=
    tendsto_log_log_nat.eventually_ge_atTop _
  filter_upwards [hev_L1, hev_L2, eventually_ge_atTop 16] with x hx1 hx2 hx16
  have hxR : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hL1_pos : 0 < Real.log (x : ℝ) := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans hx1)
  have hL1_big1 : (200 * (j₀ + 3 : ℝ) * Real.log (M : ℝ)) ^ 3 ≤ Real.log (x : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hx1
  have hL1_big2 : (1000 : ℝ) ^ 3 ≤ Real.log (x : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hx1
  have hL1_cubert_ge : 200 * (j₀ + 3 : ℝ) * Real.log (M : ℝ) ≤ (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) hL1_pos.le (by norm_num : (0 : ℝ) < 3)]
    exact_mod_cast hL1_big1
  have hL1_cubert_1000 : (1000 : ℝ) ≤ (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) hL1_pos.le (by norm_num : (0 : ℝ) < 3)]
    exact_mod_cast hL1_big2
  let j₁ : ℕ := ⌊(Real.log (x : ℝ)) ^ (1 / 3 : ℝ) / Real.log (M : ℝ)⌋₊ + 1
  let j₂ : ℕ := ⌊Real.log (x : ℝ) / (100 * Real.log (M : ℝ))⌋₊
  have hj₁_ge_j₀ : j₀ ≤ j₁ := by
    have h1 : (j₀ : ℝ) ≤ (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) / Real.log (M : ℝ) := by
      rw [le_div_iff₀ hlogM_pos]
      have : (j₀ : ℝ) ≤ 200 * (j₀ + 3 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j₀]
      nlinarith
    have h2 : j₀ ≤ ⌊(Real.log (x : ℝ)) ^ (1 / 3 : ℝ) / Real.log (M : ℝ)⌋₊ := Nat.le_floor h1
    omega
  have hj₁_lt_j₂ : j₁ < j₂ := by
    have h1 : ((j₁ : ℝ)) < (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) / Real.log (M : ℝ) + 2 := by
      dsimp [j₁]; push_cast
      linarith [Nat.floor_le (by positivity : 0 ≤ (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) / Real.log (M : ℝ))]
    have h2 : Real.log (x : ℝ) / (100 * Real.log (M : ℝ)) - 1 < (j₂ : ℝ) := by
      dsimp [j₂]; linarith [Nat.lt_floor_add_one (Real.log (x : ℝ) / (100 * Real.log (M : ℝ)))]
    have hcub : ((Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) ^ 3 = Real.log (x : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL1_pos.le]; norm_num
    have hL1_gt : 1000 * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) ≤ Real.log (x : ℝ) := by
      have hsq : (1000 : ℝ) ≤ ((Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) ^ 2 := by nlinarith [hL1_cubert_1000]
      have h3 : 1000 * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) ≤ ((Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) ^ 3 := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right hsq (by positivity)
      linarith [hcub]
    have h3 : (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) / Real.log (M : ℝ) + 3 ≤
        Real.log (x : ℝ) / (100 * Real.log (M : ℝ)) := by
      rw [div_add', le_div_iff₀ (by positivity)]
      · have : 3 * Real.log (M : ℝ) ≤ (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) := by nlinarith
        have hLHS : ((Real.log (x : ℝ)) ^ (1 / 3 : ℝ) + 3 * Real.log (M : ℝ)) / Real.log (M : ℝ) *
            (100 * Real.log (M : ℝ)) = 100 * ((Real.log (x : ℝ)) ^ (1 / 3 : ℝ) + 3 * Real.log (M : ℝ)) := by
          field_simp
        rw [hLHS]; linarith
      · exact hlogM_pos.ne'
    have hltR : (j₁ : ℝ) < (j₂ : ℝ) := by linarith
    exact_mod_cast hltR
  let block (j : ℕ) : Finset ℕ :=
    ((M ^ (j + 1)).primesLE \ (M ^ j).primesLE).filter (fun q => 0 < rho f q)
  have hdisj : Set.PairwiseDisjoint (Ico j₁ j₂ : Set ℕ) block := by
    intro a _ b _ hab
    change Disjoint (block a) (block b)
    rw [Finset.disjoint_left]
    intro q ha hb
    have ha1 := (mem_sdiff.mp (mem_filter.mp ha).1)
    have hb1 := (mem_sdiff.mp (mem_filter.mp hb).1)
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hb1.2 (Nat.primesLE_mono (Nat.pow_le_pow_right (by omega) hlt) ha1.1)
    · exact ha1.2 (Nat.primesLE_mono (Nat.pow_le_pow_right (by omega) hgt) hb1.1)
  have hsubQ : (Ico j₁ j₂).biUnion block ⊆ QSet f x := by
    intro q hq
    obtain ⟨j, hj, hqb⟩ := mem_biUnion.mp hq
    obtain ⟨hj1, hj2⟩ := mem_Ico.mp hj
    obtain ⟨hqdiff, hqrho⟩ := mem_filter.mp hqb
    obtain ⟨hqhi, hqlo⟩ := mem_sdiff.mp hqdiff
    have hqp := Nat.prime_of_mem_primesLE hqhi
    have hq_gt_Mj : M ^ j < q := by
      by_contra! hle
      exact hqlo (Nat.mem_primesLE.mpr ⟨hle, hqp⟩)
    have hMj_gt : Real.exp ((Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) < (M ^ j : ℝ) := by
      have hjR : (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) / Real.log (M : ℝ) < (j : ℝ) := by
        have hfl := Nat.lt_floor_add_one ((Real.log (x : ℝ)) ^ (1 / 3 : ℝ) / Real.log (M : ℝ))
        have : (j₁ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        dsimp [j₁] at this; push_cast at this; linarith
      have hmul : (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) < (j : ℝ) * Real.log (M : ℝ) :=
        (div_lt_iff₀ hlogM_pos).mp hjR
      calc Real.exp ((Real.log (x : ℝ)) ^ (1 / 3 : ℝ))
          < Real.exp ((j : ℝ) * Real.log (M : ℝ)) := Real.exp_lt_exp.mpr hmul
        _ = (M : ℝ) ^ j := by rw [← Real.log_pow, Real.exp_log (by positivity)]
    have hMj1_le : M ^ (j + 1) ≤ ⌊(x : ℝ) ^ (1 / 100 : ℝ)⌋₊ := by
      apply Nat.le_floor
      have hj1R : ((j + 1 : ℕ) : ℝ) ≤ Real.log (x : ℝ) / (100 * Real.log (M : ℝ)) := by
        have : j + 1 ≤ j₂ := hj2
        have hR : ((j + 1 : ℕ) : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast this
        exact hR.trans (Nat.floor_le (by positivity))
      have hmul : ((j + 1 : ℕ) : ℝ) * Real.log (M : ℝ) ≤ (1 / 100 : ℝ) * Real.log (x : ℝ) := by
        have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 100 * Real.log (M : ℝ))).mp hj1R
        linarith
      calc ((M ^ (j + 1) : ℕ) : ℝ) = Real.exp (((j + 1 : ℕ) : ℝ) * Real.log (M : ℝ)) := by
            rw [← Real.log_pow, Real.exp_log (by positivity), Nat.cast_pow]
        _ ≤ Real.exp ((1 / 100 : ℝ) * Real.log (x : ℝ)) := Real.exp_le_exp.mpr hmul
        _ = (x : ℝ) ^ (1 / 100 : ℝ) := by rw [Real.rpow_def_of_pos hxR, mul_comm]
    refine mem_filter.mpr ⟨Nat.primesLE_mono hMj1_le hqhi, ?_, hqrho⟩
    exact hMj_gt.trans (by exact_mod_cast hq_gt_Mj)
  have hper_j : ∀ j ∈ Ico j₁ j₂,
      (1 : ℝ) / (2 * U * ((j + 1 : ℕ) : ℝ)) ≤ ∑ q ∈ block j, (1 : ℝ) / (q : ℝ) := by
    intro j hj
    have hj1 : j₁ ≤ j := (mem_Ico.mp hj).1
    have hA : N₀ ≤ M ^ j := hMj₀ j (hj₁_ge_j₀.trans hj1)
    have hAB : M ^ j < M ^ (j + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self j)
    have hrat : ((M ^ (j + 1) : ℕ) : ℝ) / ((M ^ j : ℕ) : ℝ) = (M : ℝ) := by
      push_cast; rw [pow_succ]; field_simp
    have hgap : 2 * (A_up + A_lo + 1) ≤ Real.log (((M ^ (j + 1) : ℕ) : ℝ) / ((M ^ j : ℕ) : ℝ)) := by
      rw [hrat]; exact hlogM_ge
    have h := sum_inv_primes_interval_lower f A_up A_lo U N₀ hU hAup_nn hAlo_nn hN₀
      hm_up hm_lo hrho (M ^ j) (M ^ (j + 1)) hA hAB hgap
    refine le_trans (le_of_eq ?_) h
    rw [hrat, Nat.cast_pow, Real.log_pow]
    field_simp
  have hsum_bi : ∑ q ∈ (Ico j₁ j₂).biUnion block, (1 : ℝ) / (q : ℝ) ≤
      ∑ q ∈ QSet f x, (1 : ℝ) / (q : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubQ (fun _ _ _ => by positivity)
  rw [Finset.sum_biUnion hdisj] at hsum_bi
  have hharm : (1 / (2 * U)) * Real.log (((j₂ + 1 : ℕ) : ℝ) / ((j₁ + 1 : ℕ) : ℝ)) ≤
      ∑ j ∈ Ico j₁ j₂, ∑ q ∈ block j, (1 : ℝ) / (q : ℝ) := by
    have h1 : ∑ j ∈ Ico j₁ j₂, (1 : ℝ) / (2 * U * ((j + 1 : ℕ) : ℝ)) =
        (1 / (2 * U)) * ∑ k ∈ Ico (j₁ + 1) (j₂ + 1), (1 : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_bij (fun j _ => j + 1)
      · intro j hj; simp only [mem_Ico] at hj ⊢; omega
      · intro a _ b _ h; omega
      · intro k hk; simp only [mem_Ico] at hk; exact ⟨k - 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _; ring
    calc (1 / (2 * U)) * Real.log (((j₂ + 1 : ℕ) : ℝ) / ((j₁ + 1 : ℕ) : ℝ))
        ≤ (1 / (2 * U)) * ∑ k ∈ Ico (j₁ + 1) (j₂ + 1), (1 : ℝ) / (k : ℝ) :=
          mul_le_mul_of_nonneg_left (harmonic_Ico_ge_log (j₁ + 1) (j₂ + 1) (by omega) (by omega)) (by positivity)
      _ = ∑ j ∈ Ico j₁ j₂, (1 : ℝ) / (2 * U * ((j + 1 : ℕ) : ℝ)) := h1.symm
      _ ≤ ∑ j ∈ Ico j₁ j₂, ∑ q ∈ block j, (1 : ℝ) / (q : ℝ) := Finset.sum_le_sum hper_j
  -- Ratio (j₂ + 1) / (j₁ + 1) ≥ (log x)^(2/3) / 1000
  have hratio : (Real.log (x : ℝ)) ^ (2 / 3 : ℝ) / 1000 ≤ ((j₂ + 1 : ℕ) : ℝ) / ((j₁ + 1 : ℕ) : ℝ) := by
    have hj₂_ge : Real.log (x : ℝ) / (100 * Real.log (M : ℝ)) ≤ ((j₂ + 1 : ℕ) : ℝ) := by
      dsimp [j₂]; push_cast; exact (Nat.lt_floor_add_one _).le
    have hj₁_le : ((j₁ + 1 : ℕ) : ℝ) ≤ 2 * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) / Real.log (M : ℝ) := by
      dsimp [j₁]; push_cast
      have hfl := Nat.floor_le (by positivity : 0 ≤ (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) / Real.log (M : ℝ))
      have h2le : (2 : ℝ) ≤ (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) / Real.log (M : ℝ) := by
        rw [le_div_iff₀ hlogM_pos]; nlinarith
      linarith [show 2 * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) / Real.log (M : ℝ) =
        2 * ((Real.log (x : ℝ)) ^ (1 / 3 : ℝ) / Real.log (M : ℝ)) by ring]
    have hj₁_pos : (0 : ℝ) < ((j₁ + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ (by norm_num) hj₁_pos]
    have hsplit_pow : (Real.log (x : ℝ)) ^ (2 / 3 : ℝ) * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) = Real.log (x : ℝ) := by
      rw [← Real.rpow_add hL1_pos]; norm_num
    have hprod : (Real.log (x : ℝ)) ^ (2 / 3 : ℝ) * ((j₁ + 1 : ℕ) : ℝ) ≤
        2 * Real.log (x : ℝ) / Real.log (M : ℝ) := by
      calc (Real.log (x : ℝ)) ^ (2 / 3 : ℝ) * ((j₁ + 1 : ℕ) : ℝ)
          ≤ (Real.log (x : ℝ)) ^ (2 / 3 : ℝ) * (2 * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) / Real.log (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hj₁_le (by positivity)
        _ = 2 * ((Real.log (x : ℝ)) ^ (2 / 3 : ℝ) * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) / Real.log (M : ℝ) := by ring
        _ = 2 * Real.log (x : ℝ) / Real.log (M : ℝ) := by rw [hsplit_pow]
    have hrhs : 10 * (Real.log (x : ℝ) / Real.log (M : ℝ)) ≤ 1000 * ((j₂ + 1 : ℕ) : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hj₂_ge (by norm_num : (0 : ℝ) ≤ 1000)
      linarith [show 1000 * (Real.log (x : ℝ) / (100 * Real.log (M : ℝ))) = 10 * (Real.log (x : ℝ) / Real.log (M : ℝ)) by ring]
    have : 0 ≤ Real.log (x : ℝ) / Real.log (M : ℝ) := by positivity
    linarith [show 2 * Real.log (x : ℝ) / Real.log (M : ℝ) = 2 * (Real.log (x : ℝ) / Real.log (M : ℝ)) by ring]
  have hlog_ratio : (1 / 2 : ℝ) * Real.log (Real.log (x : ℝ)) ≤
      Real.log (((j₂ + 1 : ℕ) : ℝ) / ((j₁ + 1 : ℕ) : ℝ)) := by
    have h1 := Real.log_le_log (by positivity) hratio
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hL1_pos] at h1
    linarith
  calc (1 / (4 * U)) * Real.log (Real.log (x : ℝ))
      = (1 / (2 * U)) * ((1 / 2 : ℝ) * Real.log (Real.log (x : ℝ))) := by ring
    _ ≤ (1 / (2 * U)) * Real.log (((j₂ + 1 : ℕ) : ℝ) / ((j₁ + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_ratio (by positivity)
    _ ≤ _ := hharm.trans hsum_bi

set_option maxHeartbeats 800000 in
/-- Erdős (1952) Lemma 1: number of `k ∈ [1, x]` having a divisor in `ASet f x`. -/
lemma lemma1_hits_lower (f : ℤ[X]) (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    ∃ c₆ : ℝ, 0 < c₆ ∧ ∀ᶠ x : ℕ in atTop,
      c₆ * (x : ℝ) * Real.log (Real.log (x : ℝ)) * Real.log (Real.log (Real.log (x : ℝ))) / Real.log (x : ℝ) ≤
        (((Icc 1 x).filter (fun k => 0 < dPlus f x k)).card : ℝ) := by
  classical
  let d := f.natDegree
  obtain ⟨S, hS1, hS⟩ := OMA.Growth976.natAbs_eval_le f
  obtain ⟨U₀, hU₀_nn, hU₀⟩ := OMA.CoeffBound975.roots_uniform f hf (by omega)
  let U : ℝ := max 1 U₀
  have hU1 : 1 ≤ U := le_max_left _ _
  have hrhoU : ∀ p : ℕ, p.Prime → rho f p ≤ U := fun p hp =>
    ((le_abs_self _).trans (by simpa using hU₀ p hp 1)).trans (le_max_right _ _)
  obtain ⟨A_up0, hM_up⟩ := OMA.Sharp976.close f hf (by omega) (OMA.Average976.averaged f hf (by omega))
  obtain ⟨A_lo0, hM_lo⟩ := OMA.MertensLower976.mertens_rho_lower f hf (by omega)
  let A_up : ℝ := max 0 A_up0
  let A_lo : ℝ := max 0 A_lo0
  obtain ⟨N₀', hN₀'⟩ := eventually_atTop.mp (hM_up.and hM_lo)
  let N₀ : ℕ := max 2 N₀'
  have hN₀ : 2 ≤ N₀ := le_max_left _ _
  have hm_up : ∀ N : ℕ, N₀ ≤ N →
      ∑ p ∈ N.primesLE, rho f p * (Real.log (p : ℝ) / (p : ℝ)) ≤ Real.log (N : ℝ) + A_up := fun N hN =>
    (hN₀' N ((le_max_right _ _).trans hN)).1.trans (by linarith [le_max_right 0 A_up0])
  have hm_lo : ∀ N : ℕ, N₀ ≤ N →
      Real.log (N : ℝ) - A_lo ≤ ∑ p ∈ N.primesLE, rho f p * (Real.log (p : ℝ) / (p : ℝ)) := fun N hN =>
    (by linarith [le_max_right 0 A_lo0] : Real.log (N : ℝ) - A_lo ≤ Real.log (N : ℝ) - A_lo0).trans
      (hN₀' N ((le_max_right _ _).trans hN)).2
  obtain ⟨c₁, hc₁, hQsum⟩ := sum_inv_primes_QSet_lower f A_up A_lo U N₀ hU1 (le_max_left _ _)
    (le_max_left _ _) hN₀ hm_up hm_lo hrhoU
  let c_sum : ℝ := c₁ / (16 * U)
  have hc_sum : 0 < c_sum := by positivity
  let C_dy : ℝ := 16 * Real.log 4 / (Real.log 2) ^ 2
  have hCdy_pos : 0 < C_dy := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  let C_det : ℝ := ((d + 2 : ℝ) / Real.log 2) ^ 2
  let C_bad_const : ℝ := 2 * U ^ 15 * C_dy ^ 15 * (2 / Real.log 2) * (2 : ℝ) ^ 15 * C_det
  refine ⟨c_sum / (60 * (d : ℝ)), by positivity, ?_⟩
  have hev_L1 : ∀ᶠ x : ℕ in atTop,
      max (max ((2 * Real.log (N₀ + 2 : ℝ)) ^ 2) ((4 * Real.log (S + 2 : ℝ)) ^ 2))
        (max (32 ^ 3 : ℝ) ((4 * C_bad_const * (30 : ℝ) ^ 15 / c_sum + 10) ^ 2)) ≤ Real.log (x : ℝ) :=
    tendsto_log_nat.eventually_ge_atTop _
  have hev_L2 : ∀ᶠ x : ℕ in atTop,
      max (Real.exp (4 * (A_up + A_lo + 2))) (max 16 (Real.log (N₀ + 2 : ℝ) ^ 2)) ≤
        Real.log (Real.log (x : ℝ)) :=
    tendsto_log_log_nat.eventually_ge_atTop _
  have hev_L3 : ∀ᶠ x : ℕ in atTop, max (4 * (A_up + A_lo + 1)) (4 * Real.log 2 + 4) ≤
      Real.log (Real.log (Real.log (x : ℝ))) :=
    tendsto_log_log_log_nat.eventually_ge_atTop _
  filter_upwards [hQsum, hev_L1, hev_L2, hev_L3, eventually_ge_atTop (max (N₀ + 10) (S ^ 2 + 10))]
    with x hQx hL1 hL2 hL3 hxbig
  have hxR : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hL1_1000 : (32 ^ 3 : ℝ) ≤ Real.log (x : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL1
  have hL2_16 : (16 : ℝ) ≤ Real.log (Real.log (x : ℝ)) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL2
  have hL3_4 : (4 : ℝ) ≤ Real.log (Real.log (Real.log (x : ℝ))) := by
    have := ((le_max_right _ _).trans hL3)
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Useful growth comparisons from Real.log_le_rpow_div
  have hL2_le_L1_16 : Real.log (Real.log (x : ℝ)) ≤ 6 * (Real.log (x : ℝ)) ^ (1 / 6 : ℝ) := by
    have h := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ Real.log (x : ℝ)) (by norm_num : (0 : ℝ) < 1 / 6)
    linarith [show (Real.log (x : ℝ)) ^ (1 / 6 : ℝ) / (1 / 6 : ℝ) = 6 * (Real.log (x : ℝ)) ^ (1 / 6 : ℝ) by ring]
  have hL2_le_x_14 : Real.log (Real.log (x : ℝ)) ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have h2 : Real.log (x : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_rpow_div hxR.le (by norm_num : (0 : ℝ) < 1 / 8)
      have h8 : (8 : ℝ) ≤ (x : ℝ) ^ (1 / 8 : ℝ) := by
        have h1000 : (8 : ℝ) ^ 8 ≤ (x : ℝ) := by
          have : (8 : ℝ) ^ 8 ≤ Real.exp 1000 := by
            calc (8 : ℝ) ^ 8 = (2 : ℝ) ^ 24 := by norm_num
              _ ≤ (Real.exp 1) ^ 24 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 24
              _ = Real.exp 24 := by rw [← Real.exp_nat_mul]; norm_num
              _ ≤ Real.exp 1000 := Real.exp_le_exp.mpr (by norm_num)
          exact this.trans (by rw [← Real.exp_log hxR]; exact Real.exp_le_exp.mpr (by linarith))
        rw [one_div, Real.le_rpow_inv_iff_of_pos (by norm_num) hxR.le (by norm_num : (0 : ℝ) < 8)]
        exact_mod_cast h1000
      have hmul : (x : ℝ) ^ (1 / 8 : ℝ) * (x : ℝ) ^ (1 / 8 : ℝ) = (x : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hxR]; norm_num
      have h8' : (x : ℝ) ^ (1 / 8 : ℝ) / (1 / 8 : ℝ) = 8 * (x : ℝ) ^ (1 / 8 : ℝ) := by ring
      rw [h8'] at h
      nlinarith [Real.rpow_pos_of_pos hxR (1 / 8 : ℝ)]
    exact h1.trans h2
  -- Disjointness of ASet = biUnion over q ∈ QSet of (PSet q).image (· * q)
  have hASet_disj : Set.PairwiseDisjoint (QSet f x : Set ℕ) (fun q => (PSet f x q).image (fun p => p * q)) := by
    intro q₁ hq₁ q₂ hq₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    obtain ⟨p₁, hp₁, rfl⟩ := mem_image.mp ha₁
    obtain ⟨p₂, hp₂, heq⟩ := mem_image.mp ha₂
    have hq₁p := Nat.prime_of_mem_primesLE (mem_filter.mp hq₁).1
    have hq₂p := Nat.prime_of_mem_primesLE (mem_filter.mp hq₂).1
    have hp₁p := Nat.prime_of_mem_primesLE (mem_filter.mp hp₁).1
    have hp₂p := Nat.prime_of_mem_primesLE (mem_filter.mp hp₂).1
    have hx100_lt_50 : (x : ℝ) ^ (1 / 100 : ℝ) < (x : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (show 1 < x by omega)) (by norm_num)
    have hlt1 : q₁ < p₁ := by
      have h1 : (q₁ : ℝ) ≤ (x : ℝ) ^ (1 / 100 : ℝ) :=
        (by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hq₁).1).1 : (q₁ : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
      have h2 : (x : ℝ) ^ (1 / 2 : ℝ) < (p₁ : ℝ) := (mem_filter.mp hp₁).2.2.1
      exact_mod_cast h1.trans_lt (hx100_lt_50.trans h2)
    have hlt2 : q₂ < p₂ := by
      have h1 : (q₂ : ℝ) ≤ (x : ℝ) ^ (1 / 100 : ℝ) :=
        (by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hq₂).1).1 : (q₂ : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
      have h2 : (x : ℝ) ^ (1 / 2 : ℝ) < (p₂ : ℝ) := (mem_filter.mp hp₂).2.2.1
      exact_mod_cast h1.trans_lt (hx100_lt_50.trans h2)
    exact hne (prime_mul_eq_iff hp₁p hq₁p hp₂p hq₂p hlt1 hlt2 heq.symm).2
  -- Step 1: Lower bound ∑ k ∈ Icc 1 x, dPlus f x k
  have hsum_dPlus_eq : ∑ k ∈ Icc 1 x, (dPlus f x k : ℝ) =
      ∑ a ∈ ASet f x, (((Icc 1 x).filter (fun k : ℕ => (a : ℤ) ∣ f.eval (k : ℤ))).card : ℝ) := by
    simp only [dPlus, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
  have hsum_P_lower : ∀ q ∈ QSet f x,
      Real.log (Real.log (Real.log (x : ℝ))) / (8 * U * Real.log (x : ℝ)) ≤
        ∑ p ∈ PSet f x q, (1 : ℝ) / (p : ℝ) := by
    intro q hq
    have hqp := Nat.prime_of_mem_primesLE (mem_filter.mp hq).1
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hqp.pos
    have hq_le : (q : ℝ) ≤ (x : ℝ) ^ (1 / 100 : ℝ) :=
      (by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hq).1).1 : (q : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    let Aq : ℕ := ⌊(x : ℝ) / ((q : ℝ) * Real.log (Real.log (x : ℝ)))⌋₊ + 1
    let Bq : ℕ := x / q
    have hx_over_q : (x : ℝ) ^ (99 / 100 : ℝ) ≤ (x : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hqpos]
      calc (x : ℝ) ^ (99 / 100 : ℝ) * (q : ℝ)
          ≤ (x : ℝ) ^ (99 / 100 : ℝ) * (x : ℝ) ^ (1 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left hq_le (by positivity)
        _ = (x : ℝ) := by rw [← Real.rpow_add hxR]; norm_num
    have hAq_gt_sqrt : (x : ℝ) ^ (1 / 2 : ℝ) < (Aq : ℝ) := by
      have h1 : (x : ℝ) / ((q : ℝ) * Real.log (Real.log (x : ℝ))) < (Aq : ℝ) := by
        dsimp [Aq]; push_cast; exact Nat.lt_floor_add_one _
      have h2 : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) / ((q : ℝ) * Real.log (Real.log (x : ℝ))) := by
        rw [div_mul_eq_div_div, le_div_iff₀ (by linarith)]
        calc (x : ℝ) ^ (1 / 2 : ℝ) * Real.log (Real.log (x : ℝ))
            ≤ (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left hL2_le_x_14 (by positivity)
          _ = (x : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hxR]; norm_num
          _ ≤ (x : ℝ) ^ (99 / 100 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num)
          _ ≤ (x : ℝ) / (q : ℝ) := hx_over_q
      exact h2.trans_lt h1
    have hAq_ge_N₀ : N₀ ≤ Aq := by
      have h1 : (N₀ : ℝ) < (x : ℝ) ^ (1 / 2 : ℝ) := by
        have hN : Real.log (N₀ + 2 : ℝ) ≤ (Real.log (x : ℝ)) ^ (1 / 2 : ℝ) / 2 := by
          have := ((le_max_left _ _).trans (le_max_left _ _)).trans hL1
          have hsq : (2 * Real.log (N₀ + 2 : ℝ)) ^ 2 ≤ Real.log (x : ℝ) := this
          have hposN : 0 ≤ 2 * Real.log (N₀ + 2 : ℝ) := by
            have : 0 ≤ Real.log (N₀ + 2 : ℝ) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N₀])
            positivity
          have hr : 2 * Real.log (N₀ + 2 : ℝ) ≤ (Real.log (x : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [one_div, Real.le_rpow_inv_iff_of_pos hposN (by linarith) (by norm_num : (0 : ℝ) < 2)]
            exact_mod_cast hsq
          linarith
        have hN2 : Real.log (N₀ + 2 : ℝ) < (1 / 2 : ℝ) * Real.log (x : ℝ) := by
          have : (Real.log (x : ℝ)) ^ (1 / 2 : ℝ) < Real.log (x : ℝ) := by
            conv_rhs => rw [← Real.rpow_one (Real.log (x : ℝ))]
            exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by norm_num)
          linarith
        calc (N₀ : ℝ) < (N₀ + 2 : ℝ) := by linarith
          _ = Real.exp (Real.log (N₀ + 2 : ℝ)) := (Real.exp_log (by positivity)).symm
          _ < Real.exp ((1 / 2 : ℝ) * Real.log (x : ℝ)) := Real.exp_lt_exp.mpr hN2
          _ = (x : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_def_of_pos hxR, mul_comm]
      have hlt : (N₀ : ℝ) < (Aq : ℝ) := h1.trans hAq_gt_sqrt
      exact_mod_cast hlt.le
    have hBq_ge : (x : ℝ) / (q : ℝ) - 1 ≤ (Bq : ℝ) := by
      dsimp [Bq]
      have h1 : x < q * (x / q + 1) := Nat.lt_mul_div_succ x hqp.pos
      have h1R : (x : ℝ) < (q : ℝ) * ((x / q : ℕ) + 1) := by exact_mod_cast h1
      rw [sub_le_iff_le_add, div_le_iff₀ hqpos]; linarith
    have hAq_le : (Aq : ℝ) ≤ 2 * ((x : ℝ) / ((q : ℝ) * Real.log (Real.log (x : ℝ)))) := by
      dsimp [Aq]; push_cast
      have h1 := Nat.floor_le (by positivity : 0 ≤ (x : ℝ) / ((q : ℝ) * Real.log (Real.log (x : ℝ))))
      have h2 : (1 : ℝ) ≤ (x : ℝ) / ((q : ℝ) * Real.log (Real.log (x : ℝ))) := by
        have : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num)
        have h3 : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) / ((q : ℝ) * Real.log (Real.log (x : ℝ))) := by
          rw [div_mul_eq_div_div, le_div_iff₀ (by linarith)]
          calc (x : ℝ) ^ (1 / 2 : ℝ) * Real.log (Real.log (x : ℝ))
              ≤ (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) :=
                mul_le_mul_of_nonneg_left hL2_le_x_14 (by positivity)
            _ = (x : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hxR]; norm_num
            _ ≤ (x : ℝ) ^ (99 / 100 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num)
            _ ≤ (x : ℝ) / (q : ℝ) := hx_over_q
        linarith
      linarith
    have hrat_ge : Real.log (Real.log (x : ℝ)) / 4 ≤ (Bq : ℝ) / (Aq : ℝ) := by
      have hAq_pos : (0 : ℝ) < Aq := by exact_mod_cast (show 0 < Aq by omega)
      have hxq_ge2 : (2 : ℝ) ≤ (x : ℝ) / (q : ℝ) := by
        have h1 : (2 : ℝ) ≤ (x : ℝ) ^ (99 / 100 : ℝ) := by
          calc (2 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by
                rw [one_div]
                refine (Real.le_rpow_inv_iff_of_pos (by norm_num) hxR.le (by norm_num : (0 : ℝ) < 2)).mpr ?_
                rw [Real.rpow_two]
                norm_num
                exact_mod_cast (show 4 ≤ x by omega)
            _ ≤ (x : ℝ) ^ (99 / 100 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num)
        linarith
      have hBq_half : (x : ℝ) / (2 * (q : ℝ)) ≤ (Bq : ℝ) := by
        linarith [show (x : ℝ) / (2 * (q : ℝ)) = ((x : ℝ) / (q : ℝ)) / 2 by ring]
      rw [div_le_div_iff₀ (by norm_num) hAq_pos]
      have hmul : Real.log (Real.log (x : ℝ)) * (2 * ((x : ℝ) / ((q : ℝ) * Real.log (Real.log (x : ℝ))))) =
          2 * ((x : ℝ) / (q : ℝ)) := by field_simp
      calc Real.log (Real.log (x : ℝ)) * (Aq : ℝ)
          ≤ Real.log (Real.log (x : ℝ)) * (2 * ((x : ℝ) / ((q : ℝ) * Real.log (Real.log (x : ℝ))))) :=
            mul_le_mul_of_nonneg_left hAq_le (by linarith)
        _ = 2 * ((x : ℝ) / (q : ℝ)) := hmul
        _ = 4 * ((x : ℝ) / (2 * (q : ℝ))) := by ring
        _ ≤ (Bq : ℝ) * 4 := by linarith
    have hAq_lt_Bq : Aq < Bq := by
      have hAq_pos : (0 : ℝ) < Aq := by exact_mod_cast (show 0 < Aq by omega)
      have h4 : (4 : ℝ) ≤ (Bq : ℝ) / (Aq : ℝ) := (by linarith : (4 : ℝ) ≤ Real.log (Real.log (x : ℝ)) / 4).trans hrat_ge
      have : (Aq : ℝ) < (Bq : ℝ) := by
        have := (le_div_iff₀ hAq_pos).mp h4; linarith
      exact_mod_cast this
    have hlog_rat : Real.log (Real.log (Real.log (x : ℝ))) / 2 ≤ Real.log ((Bq : ℝ) / (Aq : ℝ)) := by
      have h1 := Real.log_le_log (by positivity) hrat_ge
      rw [Real.log_div (by linarith) (by norm_num)] at h1
      have h4log : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have hL3_big := (le_max_right _ _).trans hL3
      linarith
    have hgap : 2 * (A_up + A_lo + 1) ≤ Real.log ((Bq : ℝ) / (Aq : ℝ)) := by
      have := (le_max_left _ _).trans hL3
      linarith
    have hint := sum_inv_primes_interval_lower f A_up A_lo U N₀ hU1 (le_max_left _ _)
      (le_max_left _ _) hN₀ hm_up hm_lo hrhoU Aq Bq hAq_ge_N₀ hAq_lt_Bq hgap
    have hsubP : (Bq.primesLE \ Aq.primesLE).filter (fun p => 0 < rho f p) ⊆ PSet f x q := by
      intro p hp
      obtain ⟨hpdiff, hprho⟩ := mem_filter.mp hp
      obtain ⟨hpBq, hpnotAq⟩ := mem_sdiff.mp hpdiff
      have hpp := Nat.prime_of_mem_primesLE hpBq
      have hp_gt_Aq : Aq < p := by
        by_contra! hle
        exact hpnotAq (Nat.mem_primesLE.mpr ⟨hle, hpp⟩)
      have hpR : (Aq : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt_Aq
      have hlow1 : (x : ℝ) / ((q : ℝ) * Real.log (Real.log (x : ℝ))) < (p : ℝ) := by
        have : (x : ℝ) / ((q : ℝ) * Real.log (Real.log (x : ℝ))) < (Aq : ℝ) := by
          dsimp [Aq]; push_cast; exact Nat.lt_floor_add_one _
        exact this.trans hpR
      exact mem_filter.mpr ⟨hpBq, hlow1, hAq_gt_sqrt.trans hpR, hprho⟩
    have hBq_le_x : (Bq : ℝ) ≤ (x : ℝ) := by exact_mod_cast Nat.div_le_self x q
    have hlogBq : Real.log (Bq : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < Bq by omega)) hBq_le_x
    have hlogBq_pos : 0 < Real.log (Bq : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < Bq by omega))
    calc Real.log (Real.log (Real.log (x : ℝ))) / (8 * U * Real.log (x : ℝ))
        ≤ Real.log (Real.log (Real.log (x : ℝ))) / (8 * U * Real.log (Bq : ℝ)) := by
          apply div_le_div_of_nonneg_left (by linarith) (by positivity)
          exact mul_le_mul_of_nonneg_left hlogBq (by positivity)
      _ = (Real.log (Real.log (Real.log (x : ℝ))) / 2) / (4 * U * Real.log (Bq : ℝ)) := by ring
      _ ≤ Real.log ((Bq : ℝ) / (Aq : ℝ)) / (2 * U * Real.log (Bq : ℝ)) := by
          have h1 : (Real.log (Real.log (Real.log (x : ℝ))) / 2) / (4 * U * Real.log (Bq : ℝ)) ≤
              (Real.log (Real.log (Real.log (x : ℝ))) / 2) / (2 * U * Real.log (Bq : ℝ)) := by
            apply div_le_div_of_nonneg_left (by linarith) (by positivity)
            nlinarith
          exact h1.trans (div_le_div_of_nonneg_right hlog_rat (by positivity))
      _ ≤ ∑ p ∈ (Bq.primesLE \ Aq.primesLE).filter (fun p => 0 < rho f p), (1 : ℝ) / (p : ℝ) := hint
      _ ≤ ∑ p ∈ PSet f x q, (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubP (fun _ _ _ => by positivity)
  have hsum_dPlus_lo : c_sum * (x : ℝ) * Real.log (Real.log (x : ℝ)) *
        Real.log (Real.log (Real.log (x : ℝ))) / Real.log (x : ℝ) ≤
      ∑ k ∈ Icc 1 x, (dPlus f x k : ℝ) := by
    rw [hsum_dPlus_eq, ASet, Finset.sum_biUnion hASet_disj]
    have hper_q : ∀ q ∈ QSet f x,
        ((x : ℝ) / 2) * ((1 : ℝ) / (q : ℝ)) * (∑ p ∈ PSet f x q, (1 : ℝ) / (p : ℝ)) ≤
        ∑ a ∈ (PSet f x q).image (fun p => p * q),
          (((Icc 1 x).filter (fun k : ℕ => (a : ℤ) ∣ f.eval (k : ℤ))).card : ℝ) := by
      intro q hq
      have hqp := Nat.prime_of_mem_primesLE (mem_filter.mp hq).1
      have hqrho : 0 < rho f q := (mem_filter.mp hq).2.2
      rw [Finset.sum_image (fun p₁ _ p₂ _ h => Nat.eq_of_mul_eq_mul_right hqp.pos h),
        Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      have hpp := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
      have hprho : 0 < rho f p := (mem_filter.mp hp).2.2.2
      have hple : p ≤ x / q := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1
      have hpq_le : p * q ≤ x := (Nat.mul_le_mul_right q hple).trans (Nat.div_mul_le_self x q)
      have hpq_pos : 0 < p * q := Nat.mul_pos hpp.pos hqp.pos
      have hne : p ≠ q := by
        have h1 : (q : ℝ) ≤ (x : ℝ) ^ (1 / 100 : ℝ) :=
          (by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hq).1).1 : (q : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
        have h2 : (x : ℝ) ^ (1 / 2 : ℝ) < (p : ℝ) := (mem_filter.mp hp).2.2.1
        have h3 : (x : ℝ) ^ (1 / 100 : ℝ) < (x : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (show 1 < x by omega)) (by norm_num)
        intro heq; subst heq; linarith
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hpp hqp).mpr hne
      have hrho1 : (1 : ℝ) ≤ rho f (p * q) := by
        rw [(RootsEuler975.multiplicative f).2 hcop]
        exact one_le_mul_of_one_le_of_one_le (one_le_rho_of_pos f p hprho) (one_le_rho_of_pos f q hqrho)
      have hdiv_ge : (x : ℝ) / (2 * ((p * q : ℕ) : ℝ)) ≤ ((x / (p * q) : ℕ) : ℝ) := by
        have h1 : x < (p * q) * (x / (p * q) + 1) := Nat.lt_mul_div_succ x hpq_pos
        have h2 : 1 ≤ x / (p * q) := Nat.div_pos hpq_le hpq_pos
        have h3 : x ≤ 2 * (p * q) * (x / (p * q)) := by nlinarith
        have h3R : (x : ℝ) ≤ 2 * ((p * q : ℕ) : ℝ) * ((x / (p * q) : ℕ) : ℝ) := by exact_mod_cast h3
        rw [div_le_iff₀ (by positivity)]; linarith
      have hcnt := count_mod_ge f x (p * q) hpq_pos
      calc ((x : ℝ) / 2) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (p : ℝ))
          = (x : ℝ) / (2 * ((p * q : ℕ) : ℝ)) * 1 := by push_cast; ring
        _ ≤ ((x / (p * q) : ℕ) : ℝ) * rho f (p * q) :=
            mul_le_mul hdiv_ge hrho1 (by norm_num) (by positivity)
        _ ≤ _ := hcnt
    have hstep1 := Finset.sum_le_sum hper_q
    have hstep2 : ((x : ℝ) / 2) * (Real.log (Real.log (Real.log (x : ℝ))) / (8 * U * Real.log (x : ℝ))) *
          (∑ q ∈ QSet f x, (1 : ℝ) / (q : ℝ)) ≤
        ∑ q ∈ QSet f x, ((x : ℝ) / 2) * ((1 : ℝ) / (q : ℝ)) * (∑ p ∈ PSet f x q, (1 : ℝ) / (p : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro q hq
      have h1 := mul_le_mul_of_nonneg_left (hsum_P_lower q hq)
        (show 0 ≤ ((x : ℝ) / 2) * ((1 : ℝ) / (q : ℝ)) by positivity)
      linarith [show ((x : ℝ) / 2) * (Real.log (Real.log (Real.log (x : ℝ))) / (8 * U * Real.log (x : ℝ))) *
          ((1 : ℝ) / (q : ℝ)) = ((x : ℝ) / 2) * ((1 : ℝ) / (q : ℝ)) *
          (Real.log (Real.log (Real.log (x : ℝ))) / (8 * U * Real.log (x : ℝ))) by ring]
    have hstep3 : c_sum * (x : ℝ) * Real.log (Real.log (x : ℝ)) *
          Real.log (Real.log (Real.log (x : ℝ))) / Real.log (x : ℝ) ≤
        ((x : ℝ) / 2) * (Real.log (Real.log (Real.log (x : ℝ))) / (8 * U * Real.log (x : ℝ))) *
          (∑ q ∈ QSet f x, (1 : ℝ) / (q : ℝ)) := by
      have h := mul_le_mul_of_nonneg_left hQx
        (show 0 ≤ ((x : ℝ) / 2) * (Real.log (Real.log (Real.log (x : ℝ))) / (8 * U * Real.log (x : ℝ))) by positivity)
      refine le_trans (le_of_eq ?_) h
      dsimp [c_sum]; ring
    exact hstep3.trans (hstep2.trans hstep1)
  -- Step 2: Deterministic upper bound on dPlus f x k ≤ C_det * (log x)^2
  have hdPlus_det : ∀ k ∈ Icc 1 x, (dPlus f x k : ℝ) ≤ C_det * (Real.log (x : ℝ)) ^ 2 := by
    intro k hk
    have hk1 := (mem_Icc.mp hk).1
    have hkx := (mem_Icc.mp hk).2
    have hfk_pos : 0 < (f.eval (k : ℤ)).natAbs :=
      Int.natAbs_pos.mpr (OMA.Growth976.eval_ne_zero hf hd (k : ℤ))
    have hfk_le : (f.eval (k : ℤ)).natAbs ≤ S * x ^ d :=
      (hS k hk1).trans (Nat.mul_le_mul_left S (Nat.pow_le_pow_left hkx d))
    let pf := (f.eval (k : ℤ)).natAbs.primeFactors
    have hdPlus_le_pf2 : dPlus f x k ≤ (pf ×ˢ pf).card := by
      apply card_le_card_of_injOn (fun a => (a.minFac, a / a.minFac))
      · intro a ha
        obtain ⟨haA, hadvd⟩ := mem_filter.mp ha
        obtain ⟨q, hqQ, haI⟩ := mem_biUnion.mp haA
        obtain ⟨p, hpP, rfl⟩ := mem_image.mp haI
        have hqp := Nat.prime_of_mem_primesLE (mem_filter.mp hqQ).1
        have hpp := Nat.prime_of_mem_primesLE (mem_filter.mp hpP).1
        have hq_lt_p : q < p := by
          have h1 : (q : ℝ) ≤ (x : ℝ) ^ (1 / 100 : ℝ) :=
            (by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hqQ).1).1 : (q : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
          have h2 : (x : ℝ) ^ (1 / 2 : ℝ) < (p : ℝ) := (mem_filter.mp hpP).2.2.1
          have h3 : (x : ℝ) ^ (1 / 100 : ℝ) < (x : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (show 1 < x by omega)) (by norm_num)
          exact_mod_cast h1.trans_lt (h3.trans h2)
        have hmin : (p * q).minFac = q := by
          have hmin_pr := Nat.minFac_prime (by nlinarith [hpp.two_le, hqp.two_le] : p * q ≠ 1)
          have hmin_dvd : (p * q).minFac ∣ p * q := Nat.minFac_dvd _
          have hmin_le : (p * q).minFac ≤ q := Nat.minFac_le_of_dvd hqp.two_le (dvd_mul_left q p)
          rcases hmin_pr.dvd_mul.mp hmin_dvd with h | h
          · have heq := (Nat.prime_dvd_prime_iff_eq hmin_pr hpp).mp h
            omega
          · exact (Nat.prime_dvd_prime_iff_eq hmin_pr hqp).mp h
        have hdiv : p * q / (p * q).minFac = p := by rw [hmin, Nat.mul_div_cancel _ hqp.pos]
        have hadvdN : p * q ∣ (f.eval (k : ℤ)).natAbs := by
          rw [← Int.natAbs_natCast (p * q)]
          exact Int.natAbs_dvd_natAbs.mpr hadvd
        dsimp only
        rw [Finset.mem_coe, mem_product, hdiv, hmin]
        exact ⟨Nat.mem_primeFactors.mpr ⟨hqp, dvd_trans (dvd_mul_left q p) hadvdN, hfk_pos.ne'⟩,
          Nat.mem_primeFactors.mpr ⟨hpp, dvd_trans (dvd_mul_right p q) hadvdN, hfk_pos.ne'⟩⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        dsimp only at heq
        have h1 : a₁.minFac = a₂.minFac := congrArg Prod.fst heq
        have h2 : a₁ / a₁.minFac = a₂ / a₂.minFac := congrArg Prod.snd heq
        calc a₁ = a₁.minFac * (a₁ / a₁.minFac) := (Nat.mul_div_cancel' (Nat.minFac_dvd a₁)).symm
          _ = a₂.minFac * (a₂ / a₂.minFac) := by rw [h2, h1]
          _ = a₂ := Nat.mul_div_cancel' (Nat.minFac_dvd a₂)
    have hpf_card : (pf.card : ℝ) ≤ ((d + 2 : ℝ) / Real.log 2) * Real.log (x : ℝ) := by
      have h2pow : 2 ^ pf.card ≤ (f.eval (k : ℤ)).natAbs := by
        calc 2 ^ pf.card = ∏ _p ∈ pf, 2 := by simp
          _ ≤ ∏ p ∈ pf, p := Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
          _ ≤ (f.eval (k : ℤ)).natAbs :=
              Nat.le_of_dvd hfk_pos (Nat.prod_primeFactors_dvd _)
      have hlog_le : (pf.card : ℝ) * Real.log 2 ≤ Real.log ((S * x ^ d : ℕ) : ℝ) := by
        have hR : (2 : ℝ) ^ pf.card ≤ ((S * x ^ d : ℕ) : ℝ) := by exact_mod_cast h2pow.trans hfk_le
        simpa [Real.log_pow] using Real.log_le_log (by positivity) hR
      have hlogS : Real.log (S : ℝ) ≤ Real.log (x : ℝ) := by
        have hSx : S ≤ x := by
          have hS2 : S ^ 2 + 10 ≤ x := (le_max_right _ _).trans hxbig
          nlinarith
        exact Real.log_le_log (by exact_mod_cast (show 0 < S by omega)) (by exact_mod_cast hSx)
      have hlogSx : Real.log ((S * x ^ d : ℕ) : ℝ) ≤ (d + 2 : ℝ) * Real.log (x : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by exact_mod_cast (show S ≠ 0 by omega)) (by positivity),
          Real.log_pow]
        linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      linarith
    have hcard_sq : (dPlus f x k : ℝ) ≤ (pf.card : ℝ) ^ 2 := by
      rw [card_product, ← sq] at hdPlus_le_pf2
      exact_mod_cast hdPlus_le_pf2
    calc (dPlus f x k : ℝ) ≤ (pf.card : ℝ) ^ 2 := hcard_sq
      _ ≤ (((d + 2 : ℝ) / Real.log 2) * Real.log (x : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hpf_card 2
      _ = C_det * (Real.log (x : ℝ)) ^ 2 := by dsimp [C_det]; ring
  -- Step 3: Upper bound on Bad := {k ∈ Icc 1 x | 30 * d < dPlus f x k}
  let Bad := (Icc 1 x).filter (fun k => 30 * d < dPlus f x k)
  let S_lo : ℕ := ⌈(Real.log (x : ℝ)) ^ (1 / 3 : ℝ) / 2⌉₊
  let S_hi : ℕ := Nat.log 2 x + 1
  let Dyad (s : ℕ) : Finset ℕ :=
    (⌊(2 : ℝ) ^ s * Real.log (Real.log (x : ℝ))⌋₊.primesLE).filter
      (fun q => (2 : ℝ) ^ (s - 1) < (q : ℝ) ∧ q ≤ ⌊(x : ℝ) ^ (1 / 100 : ℝ)⌋₊)
  have hBad_cover : Bad ⊆ (Icc S_lo S_hi).biUnion (fun s =>
      ((Dyad s).powersetCard 15).biUnion (fun T =>
        (Icc 1 x).filter (fun k => ((T.prod id : ℕ) : ℤ) ∣ f.eval (k : ℤ)))) := by
    intro k hk
    obtain ⟨hkIcc, hkbig⟩ := mem_filter.mp hk
    have hk1 := (mem_Icc.mp hkIcc).1
    have hkx := (mem_Icc.mp hkIcc).2
    have hfk_pos : 0 < (f.eval (k : ℤ)).natAbs :=
      Int.natAbs_pos.mpr (OMA.Growth976.eval_ne_zero hf hd (k : ℤ))
    have hfk_le : (f.eval (k : ℤ)).natAbs ≤ S * x ^ d :=
      (hS k hk1).trans (Nat.mul_le_mul_left S (Nat.pow_le_pow_left hkx d))
    let LargeP : Finset ℕ :=
      (f.eval (k : ℤ)).natAbs.primeFactors.filter (fun p : ℕ => (x : ℝ) ^ (1 / 2 : ℝ) < (p : ℝ))
    have hLargeP_card : LargeP.card ≤ 2 * d := by
      by_contra! hgt
      have hge : 2 * d + 1 ≤ LargeP.card := hgt
      have hprod_le : ((∏ p ∈ LargeP, p : ℕ) : ℝ) ≤ (S : ℝ) * (x : ℝ) ^ d := by
        have h1 : ∏ p ∈ LargeP, p ≤ (f.eval (k : ℤ)).natAbs :=
          Nat.le_of_dvd hfk_pos (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (filter_subset _ _))
            (Nat.prod_primeFactors_dvd _))
        exact_mod_cast h1.trans hfk_le
      have hprod_ge : ((x : ℝ) ^ (1 / 2 : ℝ)) ^ (2 * d + 1) ≤ (∏ p ∈ LargeP, (p : ℝ)) := by
        have h1 : ((x : ℝ) ^ (1 / 2 : ℝ)) ^ LargeP.card ≤ ∏ p ∈ LargeP, (p : ℝ) := by
          rw [← Finset.prod_const]
          exact Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp => (mem_filter.mp hp).2.le)
        have hx12 : 1 ≤ (x : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num)
        exact (pow_le_pow_right₀ hx12 hge).trans h1
      have hpow_eq : ((x : ℝ) ^ (1 / 2 : ℝ)) ^ (2 * d + 1) = (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ d := by
        rw [pow_succ, pow_mul, ← Real.rpow_natCast ((x : ℝ) ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul hxR.le]; norm_num; ring
      have hS_lt_sqrt : (S : ℝ) < (x : ℝ) ^ (1 / 2 : ℝ) := by
        have hS2 : (S : ℝ) ^ 2 < (x : ℝ) := by exact_mod_cast (show S ^ 2 < x by omega)
        rw [one_div, Real.lt_rpow_inv_iff_of_pos (by positivity) hxR.le (by norm_num : (0 : ℝ) < 2)]
        exact_mod_cast hS2
      rw [Nat.cast_prod] at hprod_le
      have hlt_S : (S : ℝ) * (x : ℝ) ^ d < (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ d :=
        mul_lt_mul_of_pos_right hS_lt_sqrt (pow_pos hxR d)
      linarith
    -- Every a ∈ (ASet f x).filter (a ∣ f(k)) maps to (p, q) with p ∈ LargeP, q ∈ QSet
    let QOf (p : ℕ) : Finset ℕ := (QSet f x).filter (fun q : ℕ => p ∈ PSet f x q ∧ (q : ℤ) ∣ f.eval (k : ℤ))
    have hdPlus_le_sum : dPlus f x k ≤ ∑ p ∈ LargeP, (QOf p).card := by
      have hsub : (ASet f x).filter (fun a : ℕ => (a : ℤ) ∣ f.eval (k : ℤ)) ⊆
          LargeP.biUnion (fun p => (QOf p).image (fun q => p * q)) := by
        intro a ha
        obtain ⟨haA, hadvd⟩ := mem_filter.mp ha
        obtain ⟨q, hqQ, haI⟩ := mem_biUnion.mp haA
        obtain ⟨p, hpP, rfl⟩ := mem_image.mp haI
        have hpp := Nat.prime_of_mem_primesLE (mem_filter.mp hpP).1
        have hadvdN : p * q ∣ (f.eval (k : ℤ)).natAbs := by
          rw [← Int.natAbs_natCast (p * q)]
          exact Int.natAbs_dvd_natAbs.mpr hadvd
        have hpLarge : p ∈ LargeP := mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hpp, dvd_trans (dvd_mul_right p q) hadvdN, hfk_pos.ne'⟩,
            (mem_filter.mp hpP).2.2.1⟩
        have hqdvd : (q : ℤ) ∣ f.eval (k : ℤ) :=
          dvd_trans (by exact_mod_cast dvd_mul_left q p) hadvd
        exact mem_biUnion.mpr ⟨p, hpLarge, mem_image.mpr ⟨q, mem_filter.mpr ⟨hqQ, hpP, hqdvd⟩, rfl⟩⟩
      calc dPlus f x k ≤ (LargeP.biUnion (fun p => (QOf p).image (fun q => p * q))).card :=
            card_le_card hsub
        _ ≤ ∑ p ∈ LargeP, ((QOf p).image (fun q => p * q)).card := Finset.card_biUnion_le
        _ ≤ ∑ p ∈ LargeP, (QOf p).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    -- Pigeonhole: some p ∈ LargeP has (QOf p).card ≥ 15
    have hex_p : ∃ p ∈ LargeP, 15 ≤ (QOf p).card := by
      by_contra! hlt
      have h1 : ∑ p ∈ LargeP, (QOf p).card ≤ ∑ _p ∈ LargeP, 14 :=
        Finset.sum_le_sum fun p hp => Nat.le_of_lt_succ (hlt p hp)
      simp only [Finset.sum_const, smul_eq_mul] at h1
      have : dPlus f x k ≤ 28 * d := by nlinarith
      omega
    obtain ⟨p, hpLarge, hp15⟩ := hex_p
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hp15
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q₀, hq₀T⟩ := hTne
    have hq₀ := mem_filter.mp (hTsub hq₀T)
    have hpp := Nat.prime_of_mem_primeFactors (mem_filter.mp hpLarge).1
    have hpR : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    let u : ℝ := (x : ℝ) / ((p : ℝ) * Real.log (Real.log (x : ℝ)))
    have hu_pos : 0 < u := by positivity
    let s : ℕ := Nat.log 2 ⌊u⌋₊ + 1
    -- Check u ≥ exp((log x)^(1/3)) / log log x
    have hu_ge : Real.exp ((Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) / Real.log (Real.log (x : ℝ)) ≤ u := by
      have hq₀_gt : Real.exp ((Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) < (q₀ : ℝ) := (mem_filter.mp hq₀.1).2.1
      have hp_le_xq : (p : ℝ) ≤ (x : ℝ) / (q₀ : ℝ) := by
        have h1 : p ≤ x / q₀ := (Nat.mem_primesLE.mp (mem_filter.mp hq₀.2.1).1).1
        exact (by exact_mod_cast h1 : (p : ℝ) ≤ (x / q₀ : ℕ)).trans (Nat.cast_div_le)
      have hq₀_le : (q₀ : ℝ) ≤ (x : ℝ) / (p : ℝ) := by
        have hq₀pos : (0 : ℝ) < q₀ := by
          exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp hq₀.1).1).pos
        rw [le_div_iff₀ hpR]; rw [le_div_iff₀ hq₀pos] at hp_le_xq; linarith
      dsimp [u]; rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right (hq₀_gt.le.trans hq₀_le) (by linarith)
    have hu_big : Real.exp ((1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) + 2 ≤ u := by
      let w : ℝ := (Real.log (x : ℝ)) ^ (1 / 3 : ℝ)
      have hw32 : (32 : ℝ) ≤ w := by
        dsimp [w]
        rw [one_div, Real.le_rpow_inv_iff_of_pos (by norm_num) (by linarith) (by norm_num : (0 : ℝ) < 3)]
        exact_mod_cast hL1_1000
      have hL2_exp : Real.log (Real.log (x : ℝ)) ≤ Real.exp ((1 / 4 : ℝ) * w) := by
        have hlog32 : Real.log 32 ≤ 5 := by
          have h1 : (32 : ℝ) ≤ Real.exp 5 := by
            calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
              _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 5
              _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
          simpa [Real.log_exp] using Real.log_le_log (by norm_num) h1
        have hlogw : Real.log w ≤ w / 32 + 4 := by
          have h1 : Real.log (w / 32) ≤ w / 32 - 1 := Real.log_le_sub_one_of_pos (by linarith)
          rw [Real.log_div (by linarith) (by norm_num)] at h1
          linarith
        have hL2_le_w : Real.log (Real.log (x : ℝ)) ≤ w := by
          have hpow : w ^ 3 = Real.log (x : ℝ) := by
            dsimp [w]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
          have h1 : Real.log (Real.log (x : ℝ)) = 3 * Real.log w := by
            rw [← hpow, Real.log_pow]; norm_num
          linarith
        have hL3_le : Real.log (Real.log (Real.log (x : ℝ))) ≤ (1 / 4 : ℝ) * w := by
          have h1 : Real.log (Real.log (Real.log (x : ℝ))) ≤ Real.log w :=
            Real.log_le_log (by linarith) hL2_le_w
          linarith
        calc Real.log (Real.log (x : ℝ)) = Real.exp (Real.log (Real.log (Real.log (x : ℝ)))) :=
              (Real.exp_log (by linarith)).symm
          _ ≤ Real.exp ((1 / 4 : ℝ) * w) := Real.exp_le_exp.mpr hL3_le
      have hhalf : Real.exp ((1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) + 2 ≤
          Real.exp ((Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) / Real.log (Real.log (x : ℝ)) := by
        have hposL2 : 0 < Real.log (Real.log (x : ℝ)) := by linarith
        have h1 : Real.exp ((3 / 4 : ℝ) * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) ≤
            Real.exp ((Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) / Real.log (Real.log (x : ℝ)) := by
          rw [le_div_iff₀ hposL2]
          calc Real.exp ((3 / 4 : ℝ) * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) * Real.log (Real.log (x : ℝ))
              ≤ Real.exp ((3 / 4 : ℝ) * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) *
                  Real.exp ((1 / 4 : ℝ) * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) :=
                mul_le_mul_of_nonneg_left hL2_exp (Real.exp_pos _).le
            _ = Real.exp ((Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp ((1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) + 2 ≤
            Real.exp ((3 / 4 : ℝ) * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) := by
          have hexp_ge : 2 ≤ Real.exp ((1 / 4 : ℝ) * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) := by
            have := Real.add_one_le_exp ((1 / 4 : ℝ) * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ))
            linarith
          have hexp_ge2 : 2 ≤ Real.exp ((1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) := by
            have := Real.add_one_le_exp ((1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ))
            linarith
          have hmul : Real.exp ((3 / 4 : ℝ) * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) =
              Real.exp ((1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) *
                Real.exp ((1 / 4 : ℝ) * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
          nlinarith
        exact h2.trans h1
      exact hhalf.trans hu_ge
    have hs_mem : s ∈ Icc S_lo S_hi := by
      rw [mem_Icc]
      constructor
      · -- S_lo ≤ s
        have h2s : Real.exp ((1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) ≤ (2 : ℝ) ^ s := by
          have hfl : u - 1 < (⌊u⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one u]
          have hlt : ⌊u⌋₊ < 2 ^ s := Nat.lt_pow_succ_log_self (by norm_num) ⌊u⌋₊
          have hltR : (⌊u⌋₊ : ℝ) < (2 : ℝ) ^ s := by exact_mod_cast hlt
          linarith
        have hlog := Real.log_le_log (Real.exp_pos _) h2s
        rw [Real.log_exp, Real.log_pow] at hlog
        have hlog2_lt1 : Real.log 2 < 1 := by
          have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
          linarith
        have hsR : (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) / 2 ≤ (s : ℝ) := by nlinarith
        exact Nat.ceil_le.mpr hsR
      · -- s ≤ S_hi
        have hu_le_x : ⌊u⌋₊ ≤ x := by
          apply Nat.floor_le_of_le
          dsimp [u]
          have h1 : (1 : ℝ) ≤ (p : ℝ) * Real.log (Real.log (x : ℝ)) := by
            have : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
            nlinarith
          exact div_le_self hxR.le h1
        exact Nat.add_le_add_right (Nat.log_mono_right hu_le_x) 1
    have hT_dyad : T ∈ (Dyad s).powersetCard 15 := by
      rw [mem_powersetCard]
      refine ⟨fun q hqT => ?_, hTcard⟩
      have hq := mem_filter.mp (hTsub hqT)
      have hqQ := mem_filter.mp hq.1
      have hqp := Nat.prime_of_mem_primesLE hqQ.1
      have hq_le_x100 : q ≤ ⌊(x : ℝ) ^ (1 / 100 : ℝ)⌋₊ := (Nat.mem_primesLE.mp hqQ.1).1
      have hpP := mem_filter.mp hq.2.1
      have hq_gt_u : u < (q : ℝ) := by
        have h1 : (x : ℝ) / ((q : ℝ) * Real.log (Real.log (x : ℝ))) < (p : ℝ) := hpP.2.1
        have hqpos : (0 : ℝ) < q := by exact_mod_cast hqp.pos
        dsimp [u]
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at h1
        linarith
      have hq_le_uL2 : (q : ℝ) ≤ u * Real.log (Real.log (x : ℝ)) := by
        have h1 : p ≤ x / q := (Nat.mem_primesLE.mp hpP.1).1
        have h1R : (p : ℝ) ≤ (x : ℝ) / (q : ℝ) :=
          (by exact_mod_cast h1 : (p : ℝ) ≤ (x / q : ℕ)).trans Nat.cast_div_le
        have hqpos : (0 : ℝ) < q := by exact_mod_cast hqp.pos
        have h2 : (q : ℝ) ≤ (x : ℝ) / (p : ℝ) := by
          rw [le_div_iff₀ hpR]; rw [le_div_iff₀ hqpos] at h1R; linarith
        dsimp [u]; rwa [div_mul_eq_div_div, div_mul_cancel₀ _ (by linarith)]
      have h2s_le_u : (2 : ℝ) ^ (s - 1) ≤ u := by
        have hu_ge1 : 1 ≤ ⌊u⌋₊ := Nat.le_floor (by
          push_cast; linarith [hu_big, Real.exp_pos ((1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ))])
        have hpow : 2 ^ (s - 1) ≤ ⌊u⌋₊ := by
          simpa [s] using Nat.pow_log_le_self 2 (by omega : ⌊u⌋₊ ≠ 0)
        exact (by exact_mod_cast hpow : (2 : ℝ) ^ (s - 1) ≤ (⌊u⌋₊ : ℝ)).trans (Nat.floor_le hu_pos.le)
      have hu_lt_2s : u < (2 : ℝ) ^ s := by
        have h1 : (u : ℝ) < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
        have h2 : ⌊u⌋₊ + 1 ≤ 2 ^ s := Nat.lt_pow_succ_log_self (by norm_num) ⌊u⌋₊
        exact h1.trans_le (by exact_mod_cast h2)
      have hq_le_hi : q ≤ ⌊(2 : ℝ) ^ s * Real.log (Real.log (x : ℝ))⌋₊ := by
        apply Nat.le_floor
        exact hq_le_uL2.trans (mul_le_mul_of_nonneg_right hu_lt_2s.le (by linarith))
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hq_le_hi, hqp⟩, h2s_le_u.trans_lt hq_gt_u, hq_le_x100⟩
    have hT_dvd : ((T.prod id : ℕ) : ℤ) ∣ f.eval (k : ℤ) := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
      have hpr : ∀ q ∈ T, q.Prime := fun q hq =>
        Nat.prime_of_mem_primesLE (mem_filter.mp (mem_filter.mp (hTsub hq)).1).1
      have hdvd_each : ∀ q ∈ T, q ∣ (f.eval (k : ℤ)).natAbs := fun q hq => by
        have := (mem_filter.mp (hTsub hq)).2.2
        simpa [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr this
      clear * - hpr hdvd_each
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hap := hpr a (mem_insert_self a s)
        have hsp : ∀ q ∈ s, q.Prime := fun q hq => hpr q (mem_insert_of_mem hq)
        have hcop : Nat.Coprime a (s.prod id) := by
          rw [Nat.coprime_prod_right_iff]
          intro q hq
          exact (Nat.coprime_primes hap (hsp q hq)).mpr (fun h => ha (h ▸ hq))
        exact hcop.mul_dvd_of_dvd_of_dvd (hdvd_each a (mem_insert_self a s))
          (ih hsp (fun q hq => hdvd_each q (mem_insert_of_mem hq)))
    exact mem_biUnion.mpr ⟨s, hs_mem, mem_biUnion.mpr ⟨T, hT_dyad, mem_filter.mpr ⟨hkIcc, hT_dvd⟩⟩⟩
  -- Wait: we still need to fill in the 10-line hL2_exp above without sorry! Let's check below.
  -- Now bound Bad.card via hBad_cover
  have hSlo_ge : (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) / 2 ≤ (S_lo : ℝ) := Nat.le_ceil _
  have hSlo_ge2 : 2 ≤ S_lo := by
    have hcub : (10 : ℝ) ≤ (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) := by
      rw [one_div, Real.le_rpow_inv_iff_of_pos (by norm_num) (by linarith) (by norm_num : (0 : ℝ) < 3)]
      norm_num; linarith
    have : (2 : ℝ) ≤ (S_lo : ℝ) := by linarith
    exact_mod_cast this
  have hBad_card : (Bad.card : ℝ) ≤
      2 * U ^ 15 * C_dy ^ 15 * (2 / Real.log 2) * (2 : ℝ) ^ 15 *
        (x : ℝ) * (Real.log (Real.log (Real.log (x : ℝ)))) ^ 15 / (Real.log (x : ℝ)) ^ 4 := by
    have h1 : (Bad.card : ℝ) ≤ ∑ s ∈ Icc S_lo S_hi,
        ∑ T ∈ (Dyad s).powersetCard 15,
          (((Icc 1 x).filter (fun k : ℕ => ((T.prod id : ℕ) : ℤ) ∣ f.eval (k : ℤ))).card : ℝ) := by
      have hcard_le : Bad.card ≤ ∑ s ∈ Icc S_lo S_hi,
          ∑ T ∈ (Dyad s).powersetCard 15,
            ((Icc 1 x).filter (fun k : ℕ => ((T.prod id : ℕ) : ℤ) ∣ f.eval (k : ℤ))).card := by
        calc Bad.card ≤ ((Icc S_lo S_hi).biUnion fun s => ((Dyad s).powersetCard 15).biUnion fun T =>
              (Icc 1 x).filter fun k : ℕ => ((T.prod id : ℕ) : ℤ) ∣ f.eval (k : ℤ)).card :=
              card_le_card hBad_cover
          _ ≤ ∑ s ∈ Icc S_lo S_hi, (((Dyad s).powersetCard 15).biUnion fun T =>
              (Icc 1 x).filter fun k : ℕ => ((T.prod id : ℕ) : ℤ) ∣ f.eval (k : ℤ)).card :=
              Finset.card_biUnion_le
          _ ≤ _ := Finset.sum_le_sum fun s _ => Finset.card_biUnion_le
      exact_mod_cast hcard_le
    have hper_s : ∀ s ∈ Icc S_lo S_hi,
        ∑ T ∈ (Dyad s).powersetCard 15,
          (((Icc 1 x).filter (fun k : ℕ => ((T.prod id : ℕ) : ℤ) ∣ f.eval (k : ℤ))).card : ℝ) ≤
        2 * U ^ 15 * C_dy ^ 15 * (x : ℝ) * (Real.log (Real.log (Real.log (x : ℝ)))) ^ 15 / (s : ℝ) ^ 15 := by
      intro s hs
      have hs2 : 2 ≤ s := hSlo_ge2.trans (mem_Icc.mp hs).1
      have hsR : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
      have hper_T : ∀ T ∈ (Dyad s).powersetCard 15,
          (((Icc 1 x).filter (fun k : ℕ => ((T.prod id : ℕ) : ℤ) ∣ f.eval (k : ℤ))).card : ℝ) ≤
          2 * U ^ 15 * (x : ℝ) * ((1 : ℝ) / ((T.prod id : ℕ) : ℝ)) := by
        intro T hT
        obtain ⟨hTD, hTc⟩ := mem_powersetCard.mp hT
        have hTpr : ∀ q ∈ T, q.Prime := fun q hq =>
          Nat.prime_of_mem_primesLE (mem_filter.mp (hTD hq)).1
        have hTpos : 0 < T.prod id := Finset.prod_pos fun q hq => (hTpr q hq).pos
        have hTle : ((T.prod id : ℕ) : ℝ) ≤ (x : ℝ) := by
          have h1 : ((T.prod id : ℕ) : ℝ) ≤ ((x : ℝ) ^ (1 / 100 : ℝ)) ^ 15 := by
            rw [Nat.cast_prod, ← hTc, ← Finset.prod_const]
            exact Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun q hq =>
              (by exact_mod_cast (mem_filter.mp (hTD hq)).2.2 : (q : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
          have h2 : ((x : ℝ) ^ (1 / 100 : ℝ)) ^ 15 ≤ (x : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hxR.le]
            conv_rhs => rw [← Real.rpow_one (x : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num)
          exact h1.trans h2
        have hrhoT : rho f (T.prod id) ≤ U ^ 15 := by
          rw [rho_prod_of_primes f T hTpr, ← hTc, ← Finset.prod_const]
          exact Finset.prod_le_prod (fun q _ => by rw [rho_apply]; positivity) fun q hq => hrhoU q (hTpr q hq)
        have hcnt := OMA.Small976.count_mod f x (T.prod id) hTpos
        have h1le : (1 : ℝ) ≤ (x : ℝ) / ((T.prod id : ℕ) : ℝ) :=
          (le_div_iff₀ (by exact_mod_cast hTpos)).mpr (by linarith)
        calc (((Icc 1 x).filter (fun k : ℕ => ((T.prod id : ℕ) : ℤ) ∣ f.eval (k : ℤ))).card : ℝ)
            ≤ ((x : ℝ) / ((T.prod id : ℕ) : ℝ) + 1) * rho f (T.prod id) := hcnt
          _ ≤ (2 * ((x : ℝ) / ((T.prod id : ℕ) : ℝ))) * U ^ 15 :=
              mul_le_mul (by linarith) hrhoT (by rw [rho_apply]; positivity) (by positivity)
          _ = 2 * U ^ 15 * (x : ℝ) * ((1 : ℝ) / ((T.prod id : ℕ) : ℝ)) := by ring
      -- Bound ∑ q ∈ Dyad s, 1 / q ≤ C_dy * log log log x / s
      have hDyad_sum : ∑ q ∈ Dyad s, (1 : ℝ) / (q : ℝ) ≤
          C_dy * Real.log (Real.log (Real.log (x : ℝ))) / (s : ℝ) := by
        let k := ⌈Real.log (Real.log (Real.log (x : ℝ))) / Real.log 2⌉₊ + 1
        have hsub : Dyad s ⊆ (2 ^ ((s - 1) + k) : ℕ).primesLE \ (2 ^ (s - 1) : ℕ).primesLE := by
          intro q hq
          obtain ⟨hqle, hqgt, -⟩ := mem_filter.mp hq
          have hqp := Nat.prime_of_mem_primesLE hqle
          refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
          · have h2k : Real.log (Real.log (x : ℝ)) ≤ (2 : ℝ) ^ (k - 1) := by
              have h1 : Real.log (Real.log (Real.log (x : ℝ))) ≤ ((k - 1 : ℕ) : ℝ) * Real.log 2 := by
                have hc := Nat.le_ceil (Real.log (Real.log (Real.log (x : ℝ))) / Real.log 2)
                have hkeq : k - 1 = ⌈Real.log (Real.log (Real.log (x : ℝ))) / Real.log 2⌉₊ := by omega
                rw [hkeq]
                exact (div_le_iff₀ hlog2).mp hc
              calc Real.log (Real.log (x : ℝ)) = Real.exp (Real.log (Real.log (Real.log (x : ℝ)))) :=
                    (Real.exp_log (by linarith)).symm
                _ ≤ Real.exp (((k - 1 : ℕ) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h1
                _ = (2 : ℝ) ^ (k - 1) := by rw [← Real.log_pow, Real.exp_log (by positivity)]
            have hle_pow : ⌊(2 : ℝ) ^ s * Real.log (Real.log (x : ℝ))⌋₊ ≤ 2 ^ ((s - 1) + k) := by
              apply Nat.floor_le_of_le
              calc (2 : ℝ) ^ s * Real.log (Real.log (x : ℝ))
                  ≤ (2 : ℝ) ^ s * (2 : ℝ) ^ (k - 1) := mul_le_mul_of_nonneg_left h2k (by positivity)
                _ = (2 : ℝ) ^ (s + (k - 1)) := (pow_add 2 s (k - 1)).symm
                _ = ((2 ^ ((s - 1) + k) : ℕ) : ℝ) := by
                    push_cast; congr 1; omega
            exact Nat.primesLE_mono hle_pow hqle
          · intro hmem
            have hle : (q : ℝ) ≤ (2 : ℝ) ^ (s - 1) := by
              exact_mod_cast (Nat.mem_primesLE.mp hmem).1
            linarith
        have hbl := sum_inv_primes_dyadic_blocks (s - 1) k (by omega)
        have hk_le : (k : ℝ) ≤ 4 * Real.log (Real.log (Real.log (x : ℝ))) / Real.log 2 := by
          have h1 : (k : ℝ) < Real.log (Real.log (Real.log (x : ℝ))) / Real.log 2 + 2 := by
            dsimp [k]; push_cast
            linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log (Real.log (Real.log (x : ℝ))) / Real.log 2)]
          have h2 : (2 : ℝ) ≤ 3 * Real.log (Real.log (Real.log (x : ℝ))) / Real.log 2 := by
            rw [le_div_iff₀ hlog2]
            have := (le_max_right _ _).trans hL3
            linarith
          linarith [show 4 * Real.log (Real.log (Real.log (x : ℝ))) / Real.log 2 =
            Real.log (Real.log (Real.log (x : ℝ))) / Real.log 2 +
            3 * Real.log (Real.log (Real.log (x : ℝ))) / Real.log 2 by ring]
        have hs1_ge : (s : ℝ) / 2 ≤ ((s - 1 : ℕ) : ℝ) := by
          have : s ≤ 2 * (s - 1) := by omega
          have hR : (s : ℝ) ≤ 2 * ((s - 1 : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        calc ∑ q ∈ Dyad s, (1 : ℝ) / (q : ℝ)
            ≤ ∑ q ∈ (2 ^ ((s - 1) + k) : ℕ).primesLE \ (2 ^ (s - 1) : ℕ).primesLE, (1 : ℝ) / (q : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ ≤ (2 * Real.log 4 / Real.log 2) * (k : ℝ) / ((s - 1 : ℕ) : ℝ) := hbl
          _ ≤ (2 * Real.log 4 / Real.log 2) * (4 * Real.log (Real.log (Real.log (x : ℝ))) / Real.log 2) /
                ((s : ℝ) / 2) := by
              apply div_le_div₀ (by positivity)
              · exact mul_le_mul_of_nonneg_left hk_le (by positivity)
              · positivity
              · exact hs1_ge
          _ = C_dy * Real.log (Real.log (Real.log (x : ℝ))) / (s : ℝ) := by dsimp [C_dy]; ring
      calc ∑ T ∈ (Dyad s).powersetCard 15,
            (((Icc 1 x).filter (fun k : ℕ => ((T.prod id : ℕ) : ℤ) ∣ f.eval (k : ℤ))).card : ℝ)
          ≤ ∑ T ∈ (Dyad s).powersetCard 15, 2 * U ^ 15 * (x : ℝ) * ((1 : ℝ) / ((T.prod id : ℕ) : ℝ)) :=
            Finset.sum_le_sum hper_T
        _ = 2 * U ^ 15 * (x : ℝ) * ∑ T ∈ (Dyad s).powersetCard 15, (1 : ℝ) / ((T.prod id : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
        _ ≤ 2 * U ^ 15 * (x : ℝ) * (∑ q ∈ Dyad s, (1 : ℝ) / (q : ℝ)) ^ 15 :=
            mul_le_mul_of_nonneg_left (sum_powersetCard_inv_prod_le_pow (Dyad s) 15) (by positivity)
        _ ≤ 2 * U ^ 15 * (x : ℝ) * (C_dy * Real.log (Real.log (Real.log (x : ℝ))) / (s : ℝ)) ^ 15 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hDyad_sum 15) (by positivity)
        _ = 2 * U ^ 15 * C_dy ^ 15 * (x : ℝ) * (Real.log (Real.log (Real.log (x : ℝ)))) ^ 15 / (s : ℝ) ^ 15 := by
            ring
    have hShi_le : ((Icc S_lo S_hi).card : ℝ) ≤ (2 / Real.log 2) * Real.log (x : ℝ) := by
      have hcard : (Icc S_lo S_hi).card ≤ S_hi := by
        rw [Nat.card_Icc]; omega
      have hlogx : ((Nat.log 2 x : ℕ) : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
        have h := Nat.pow_log_le_self 2 (by omega : x ≠ 0)
        simpa [Real.log_pow] using Real.log_le_log (by positivity) (by exact_mod_cast h : (2 : ℝ) ^ Nat.log 2 x ≤ (x : ℝ))
      have hShiR : (S_hi : ℝ) ≤ (2 / Real.log 2) * Real.log (x : ℝ) := by
        dsimp [S_hi]; push_cast
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
        have : Real.log 2 ≤ Real.log (x : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ x by omega))
        linarith
      exact (by exact_mod_cast hcard : ((Icc S_lo S_hi).card : ℝ) ≤ (S_hi : ℝ)).trans hShiR
    have hSlo15 : (Real.log (x : ℝ)) ^ 5 / (2 : ℝ) ^ 15 ≤ (S_lo : ℝ) ^ 15 := by
      have h1 := pow_le_pow_left₀ (by positivity) hSlo_ge 15
      rw [div_pow, ← Real.rpow_natCast ((Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) 15,
        ← Real.rpow_mul (by linarith)] at h1
      rw [show (1 / 3 : ℝ) * (15 : ℕ) = (5 : ℕ) by norm_num, Real.rpow_natCast] at h1
      exact h1
    calc (Bad.card : ℝ)
        ≤ ∑ s ∈ Icc S_lo S_hi,
            2 * U ^ 15 * C_dy ^ 15 * (x : ℝ) * (Real.log (Real.log (Real.log (x : ℝ)))) ^ 15 / (s : ℝ) ^ 15 :=
          h1.trans (Finset.sum_le_sum hper_s)
      _ ≤ ∑ _s ∈ Icc S_lo S_hi,
            2 * U ^ 15 * C_dy ^ 15 * (x : ℝ) * (Real.log (Real.log (Real.log (x : ℝ)))) ^ 15 / (S_lo : ℝ) ^ 15 := by
          apply Finset.sum_le_sum
          intro s hs
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (mem_Icc.mp hs).1) 15
      _ = ((Icc S_lo S_hi).card : ℝ) *
            (2 * U ^ 15 * C_dy ^ 15 * (x : ℝ) * (Real.log (Real.log (Real.log (x : ℝ)))) ^ 15 / (S_lo : ℝ) ^ 15) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 / Real.log 2) * Real.log (x : ℝ)) *
            (2 * U ^ 15 * C_dy ^ 15 * (x : ℝ) * (Real.log (Real.log (Real.log (x : ℝ)))) ^ 15 /
              ((Real.log (x : ℝ)) ^ 5 / (2 : ℝ) ^ 15)) := by
          apply mul_le_mul hShi_le _ (by positivity) (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hSlo15
      _ = 2 * U ^ 15 * C_dy ^ 15 * (2 / Real.log 2) * (2 : ℝ) ^ 15 *
            (x : ℝ) * (Real.log (Real.log (Real.log (x : ℝ)))) ^ 15 / (Real.log (x : ℝ)) ^ 4 := by
          field_simp
  -- Step 4: Subtract Bad from total sum and divide by 30 * d
  have hBad_contrib : ∑ k ∈ Bad, (dPlus f x k : ℝ) ≤
      (c_sum / 2) * (x : ℝ) * Real.log (Real.log (x : ℝ)) *
        Real.log (Real.log (Real.log (x : ℝ))) / Real.log (x : ℝ) := by
    have hL3_15 : (Real.log (Real.log (Real.log (x : ℝ)))) ^ 15 ≤
        (30 : ℝ) ^ 15 * (Real.log (x : ℝ)) ^ (1 / 2 : ℝ) := by
      have h1 : Real.log (Real.log (Real.log (x : ℝ))) ≤ Real.log (Real.log (x : ℝ)) :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h2 : Real.log (Real.log (x : ℝ)) ≤ 30 * (Real.log (x : ℝ)) ^ (1 / 30 : ℝ) := by
        have h := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ Real.log (x : ℝ)) (by norm_num : (0 : ℝ) < 1 / 30)
        linarith [show (Real.log (x : ℝ)) ^ (1 / 30 : ℝ) / (1 / 30 : ℝ) = 30 * (Real.log (x : ℝ)) ^ (1 / 30 : ℝ) by ring]
      have h3 := pow_le_pow_left₀ (by linarith) (h1.trans h2) 15
      rw [mul_pow, ← Real.rpow_natCast ((Real.log (x : ℝ)) ^ (1 / 30 : ℝ)) 15,
        ← Real.rpow_mul (by linarith)] at h3
      rw [show (1 / 30 : ℝ) * (15 : ℕ) = 1 / 2 by norm_num] at h3
      exact h3
    have hL1_sqrt : 4 * C_bad_const * (30 : ℝ) ^ 15 / c_sum ≤ (Real.log (x : ℝ)) ^ (1 / 2 : ℝ) := by
      have h1 : (4 * C_bad_const * (30 : ℝ) ^ 15 / c_sum + 10) ^ 2 ≤ Real.log (x : ℝ) :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hL1
      have h2 : 4 * C_bad_const * (30 : ℝ) ^ 15 / c_sum + 10 ≤ (Real.log (x : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) (by linarith) (by norm_num : (0 : ℝ) < 2)]
        exact_mod_cast h1
      linarith
    have hprod_sqrt : (Real.log (x : ℝ)) ^ (1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ (1 / 2 : ℝ) = Real.log (x : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    calc ∑ k ∈ Bad, (dPlus f x k : ℝ)
        ≤ ∑ _k ∈ Bad, C_det * (Real.log (x : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun k hk => hdPlus_det k (mem_filter.mp hk).1
      _ = (Bad.card : ℝ) * (C_det * (Real.log (x : ℝ)) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * U ^ 15 * C_dy ^ 15 * (2 / Real.log 2) * (2 : ℝ) ^ 15 *
            (x : ℝ) * (Real.log (Real.log (Real.log (x : ℝ)))) ^ 15 / (Real.log (x : ℝ)) ^ 4) *
            (C_det * (Real.log (x : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hBad_card (by positivity)
      _ = C_bad_const * (x : ℝ) * (Real.log (Real.log (Real.log (x : ℝ)))) ^ 15 / (Real.log (x : ℝ)) ^ 2 := by
          dsimp [C_bad_const]; field_simp
      _ ≤ C_bad_const * (x : ℝ) * ((30 : ℝ) ^ 15 * (Real.log (x : ℝ)) ^ (1 / 2 : ℝ)) / (Real.log (x : ℝ)) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hL3_15 (by positivity)
      _ = (C_bad_const * (30 : ℝ) ^ 15 / (Real.log (x : ℝ)) ^ (1 / 2 : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) := by
          have hsq : (Real.log (x : ℝ)) ^ 2 = Real.log (x : ℝ) * ((Real.log (x : ℝ)) ^ (1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ (1 / 2 : ℝ)) := by
            rw [hprod_sqrt]; ring
          rw [hsq]; field_simp
      _ ≤ (c_sum / 2) * ((x : ℝ) / Real.log (x : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_iff₀ (by positivity)]
          have h := (div_le_iff₀ hc_sum).mp hL1_sqrt
          have hnn : 0 ≤ C_bad_const * (30 : ℝ) ^ 15 := by positivity
          linarith
      _ ≤ (c_sum / 2) * (x : ℝ) * Real.log (Real.log (x : ℝ)) *
            Real.log (Real.log (Real.log (x : ℝ))) / Real.log (x : ℝ) := by
          have h16 : (1 : ℝ) ≤ Real.log (Real.log (x : ℝ)) * Real.log (Real.log (Real.log (x : ℝ))) := by nlinarith
          have h := mul_le_mul_of_nonneg_left h16 (show 0 ≤ (c_sum / 2) * ((x : ℝ) / Real.log (x : ℝ)) by positivity)
          linarith [show (c_sum / 2) * ((x : ℝ) / Real.log (x : ℝ)) *
            (Real.log (Real.log (x : ℝ)) * Real.log (Real.log (Real.log (x : ℝ)))) =
            (c_sum / 2) * (x : ℝ) * Real.log (Real.log (x : ℝ)) *
              Real.log (Real.log (Real.log (x : ℝ))) / Real.log (x : ℝ) by ring]
  let Hit := (Icc 1 x).filter (fun k => 0 < dPlus f x k)
  have hsplit_sum : ∑ k ∈ Icc 1 x, (dPlus f x k : ℝ) ≤
      (30 * (d : ℝ)) * (Hit.card : ℝ) + ∑ k ∈ Bad, (dPlus f x k : ℝ) := by
    have h1 : ∑ k ∈ Icc 1 x, (dPlus f x k : ℝ) = ∑ k ∈ Hit, (dPlus f x k : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 x) (fun k => 0 < dPlus f x k)]
      have hz : ∑ k ∈ (Icc 1 x).filter (fun k => ¬ 0 < dPlus f x k), (dPlus f x k : ℝ) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        have : dPlus f x k = 0 := Nat.eq_zero_of_not_pos (mem_filter.mp hk).2
        simp [this]
      rw [hz, add_zero]
    have hBad_sub : Bad ⊆ Hit := fun k hk => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨h1, by omega⟩
    rw [h1, ← Finset.sum_sdiff hBad_sub]
    have hgood : ∑ k ∈ Hit \ Bad, (dPlus f x k : ℝ) ≤ (30 * (d : ℝ)) * (Hit.card : ℝ) := by
      calc ∑ k ∈ Hit \ Bad, (dPlus f x k : ℝ)
          ≤ ∑ _k ∈ Hit \ Bad, (30 * (d : ℝ)) := by
            apply Finset.sum_le_sum; intro k hk
            obtain ⟨hH, hnB⟩ := mem_sdiff.mp hk
            have hle : dPlus f x k ≤ 30 * d := by
              by_contra! hgt
              exact hnB (mem_filter.mpr ⟨(mem_filter.mp hH).1, hgt⟩)
            exact_mod_cast hle
        _ = ((Hit \ Bad).card : ℝ) * (30 * (d : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Hit.card : ℝ) * (30 * (d : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sdiff_subset) (by positivity)
        _ = (30 * (d : ℝ)) * (Hit.card : ℝ) := mul_comm _ _
    linarith
  have hd_pos : (0 : ℝ) < 30 * (d : ℝ) := by positivity
  have hfinal : (c_sum / 2) * (x : ℝ) * Real.log (Real.log (x : ℝ)) *
        Real.log (Real.log (Real.log (x : ℝ))) / Real.log (x : ℝ) ≤
      (30 * (d : ℝ)) * (Hit.card : ℝ) := by
    have heq2 : c_sum * (x : ℝ) * Real.log (Real.log (x : ℝ)) *
        Real.log (Real.log (Real.log (x : ℝ))) / Real.log (x : ℝ) =
        2 * ((c_sum / 2) * (x : ℝ) * Real.log (Real.log (x : ℝ)) *
          Real.log (Real.log (Real.log (x : ℝ))) / Real.log (x : ℝ)) := by ring
    linarith
  have hdiv := (div_le_iff₀ hd_pos).mpr (by linarith : (c_sum / 2) * (x : ℝ) * Real.log (Real.log (x : ℝ)) *
    Real.log (Real.log (Real.log (x : ℝ))) / Real.log (x : ℝ) ≤ (Hit.card : ℝ) * (30 * (d : ℝ)))
  refine le_trans (le_of_eq ?_) hdiv
  ring

/-- Erdős (1952) Lemma 2: almost all `k ∈ [1, x]` satisfy `k > x / log x` and have no prime
factor in `(x, C₁₃ x log log x]`. -/
noncomputable def USet (f : ℤ[X]) (C₁₃ x : ℕ) : Finset ℕ :=
  (Icc (⌊(x : ℝ) / Real.log (x : ℝ)⌋₊ + 1) x).filter
    (fun k => ∀ p ∈ (⌊(C₁₃ : ℝ) * (x : ℝ) * Real.log (Real.log (x : ℝ))⌋₊.primesLE \ x.primesLE),
      ¬ (p : ℤ) ∣ f.eval (k : ℤ))

lemma lemma2_U_card_lower (f : ℤ[X]) (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (C₁₃ : ℕ) (hC₁₃ : 1 ≤ C₁₃) :
    ∃ C₁₄ : ℝ, 0 < C₁₄ ∧ ∀ᶠ x : ℕ in atTop,
      (((Icc 1 x) \ USet f C₁₃ x).card : ℝ) ≤
        C₁₄ * (x : ℝ) * Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ) := by
  classical
  obtain ⟨U₀, _, hU₀⟩ := OMA.CoeffBound975.roots_uniform f hf (by omega)
  let U : ℝ := max 1 U₀
  have hrhoU : ∀ p : ℕ, p.Prime → rho f p ≤ U := fun p hp =>
    ((le_abs_self _).trans (by simpa using hU₀ p hp 1)).trans (le_max_right _ _)
  let topFn : ℕ → ℝ := fun x => (C₁₃ : ℝ) * (x : ℝ) * Real.log (Real.log (x : ℝ))
  have htop : Tendsto topFn atTop atTop := by
    have h1 : Tendsto (fun x : ℕ => (x : ℝ) * Real.log (Real.log (x : ℝ))) atTop atTop :=
      Tendsto.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop tendsto_log_log_nat
    exact (Tendsto.const_mul_atTop (by exact_mod_cast (show 0 < C₁₃ by omega) : (0 : ℝ) < C₁₃) h1).congr
      (fun x => by dsimp [topFn]; ring)
  have hpi := (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one).filter_mono htop
  refine ⟨1 + 2 * U * (Real.log 4 + 1) * (C₁₃ : ℝ), by positivity, ?_⟩
  filter_upwards [hpi, tendsto_log_log_nat.eventually_ge_atTop 2, eventually_ge_atTop 16] with x hpix hL2 hx16
  have hxR : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hL1_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  let M := ⌊(C₁₃ : ℝ) * (x : ℝ) * Real.log (Real.log (x : ℝ))⌋₊
  have hsub : (Icc 1 x) \ USet f C₁₃ x ⊆
      Icc 1 ⌊(x : ℝ) / Real.log (x : ℝ)⌋₊ ∪
        (M.primesLE \ x.primesLE).biUnion (fun p => (Icc 1 x).filter (fun k : ℕ => (p : ℤ) ∣ f.eval (k : ℤ))) := by
    intro k hk
    obtain ⟨hkIcc, hknotU⟩ := mem_sdiff.mp hk
    by_cases hksmall : k ≤ ⌊(x : ℝ) / Real.log (x : ℝ)⌋₊
    · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp hkIcc).1, hksmall⟩)
    · apply mem_union_right
      have hkhi : k ∈ Icc (⌊(x : ℝ) / Real.log (x : ℝ)⌋₊ + 1) x :=
        mem_Icc.mpr ⟨by omega, (mem_Icc.mp hkIcc).2⟩
      have hex : ∃ p ∈ M.primesLE \ x.primesLE, (p : ℤ) ∣ f.eval (k : ℤ) := by
        by_contra! hall
        exact hknotU (mem_filter.mpr ⟨hkhi, hall⟩)
      obtain ⟨p, hp, hpdvd⟩ := hex
      exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hkIcc, hpdvd⟩⟩
  have hcard_le : (((Icc 1 x) \ USet f C₁₃ x).card : ℝ) ≤
      (⌊(x : ℝ) / Real.log (x : ℝ)⌋₊ : ℝ) +
        ∑ p ∈ M.primesLE \ x.primesLE,
          (((Icc 1 x).filter (fun k : ℕ => (p : ℤ) ∣ f.eval (k : ℤ))).card : ℝ) := by
    have h1 : ((Icc 1 x) \ USet f C₁₃ x).card ≤
        (Icc 1 ⌊(x : ℝ) / Real.log (x : ℝ)⌋₊).card +
          ∑ p ∈ M.primesLE \ x.primesLE,
            ((Icc 1 x).filter (fun k : ℕ => (p : ℤ) ∣ f.eval (k : ℤ))).card := by
      calc ((Icc 1 x) \ USet f C₁₃ x).card
          ≤ (Icc 1 ⌊(x : ℝ) / Real.log (x : ℝ)⌋₊ ∪
              (M.primesLE \ x.primesLE).biUnion fun p => (Icc 1 x).filter fun k : ℕ => (p : ℤ) ∣ f.eval (k : ℤ)).card :=
            card_le_card hsub
        _ ≤ (Icc 1 ⌊(x : ℝ) / Real.log (x : ℝ)⌋₊).card +
            ((M.primesLE \ x.primesLE).biUnion fun p => (Icc 1 x).filter fun k : ℕ => (p : ℤ) ∣ f.eval (k : ℤ)).card :=
            Finset.card_union_le _ _
        _ ≤ _ := Nat.add_le_add_left Finset.card_biUnion_le _
    rw [Nat.card_Icc, Nat.add_one_sub_one] at h1
    exact_mod_cast h1
  have hper_p : ∀ p ∈ M.primesLE \ x.primesLE,
      (((Icc 1 x).filter (fun k : ℕ => (p : ℤ) ∣ f.eval (k : ℤ))).card : ℝ) ≤ 2 * U := by
    intro p hp
    obtain ⟨hpM, hpnx⟩ := mem_sdiff.mp hp
    have hpp := Nat.prime_of_mem_primesLE hpM
    have hpx : x < p := by
      by_contra! hle
      exact hpnx (Nat.mem_primesLE.mpr ⟨hle, hpp⟩)
    have hxp : (x : ℝ) / (p : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hpp.pos)).mpr (by exact_mod_cast hpx.le)
    calc (((Icc 1 x).filter (fun k : ℕ => (p : ℤ) ∣ f.eval (k : ℤ))).card : ℝ)
        ≤ ((x : ℝ) / (p : ℝ) + 1) * rho f p := OMA.Small976.count_mod f x p hpp.pos
      _ ≤ 2 * U := mul_le_mul (by linarith) (hrhoU p hpp) (by rw [rho_apply]; positivity) (by norm_num)
  have hpiM : (M.primesLE.card : ℝ) ≤
      (Real.log 4 + 1) * (C₁₃ : ℝ) * (x : ℝ) * Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ) := by
    rw [Nat.primesLE_card_eq_primeCounting]
    change (M.primeCounting : ℝ) ≤ (Real.log 4 + 1) * topFn x / Real.log (topFn x) at hpix
    have hxle : (x : ℝ) ≤ topFn x := by
      dsimp [topFn]
      have hC1 : (1 : ℝ) ≤ C₁₃ := by exact_mod_cast hC₁₃
      have h1 : (1 : ℝ) ≤ (C₁₃ : ℝ) * Real.log (Real.log (x : ℝ)) := by nlinarith
      nlinarith
    have hlog_le : Real.log (x : ℝ) ≤ Real.log (topFn x) := Real.log_le_log hxR hxle
    refine hpix.trans ?_
    have heq : (Real.log 4 + 1) * topFn x = (Real.log 4 + 1) * (C₁₃ : ℝ) * (x : ℝ) * Real.log (Real.log (x : ℝ)) := by
      dsimp [topFn]; ring
    rw [heq]
    exact div_le_div_of_nonneg_left (by positivity) hL1_pos hlog_le
  have hfl_le : (⌊(x : ℝ) / Real.log (x : ℝ)⌋₊ : ℝ) ≤
      (x : ℝ) * Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ) := by
    calc (⌊(x : ℝ) / Real.log (x : ℝ)⌋₊ : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) := Nat.floor_le (by positivity)
      _ ≤ (x : ℝ) * Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ) := by
          apply div_le_div_of_nonneg_right _ hL1_pos.le
          nlinarith
  have hsum_le : ∑ p ∈ M.primesLE \ x.primesLE,
        (((Icc 1 x).filter (fun k : ℕ => (p : ℤ) ∣ f.eval (k : ℤ))).card : ℝ) ≤
      2 * U * (Real.log 4 + 1) * (C₁₃ : ℝ) * (x : ℝ) * Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ) := by
    calc _ ≤ ∑ _p ∈ M.primesLE \ x.primesLE, (2 * U) := Finset.sum_le_sum hper_p
      _ = ((M.primesLE \ x.primesLE).card : ℝ) * (2 * U) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M.primesLE.card : ℝ) * (2 * U) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card sdiff_subset) (by positivity)
      _ ≤ ((Real.log 4 + 1) * (C₁₃ : ℝ) * (x : ℝ) * Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) * (2 * U) :=
          mul_le_mul_of_nonneg_right hpiM (by positivity)
      _ = 2 * U * (Real.log 4 + 1) * (C₁₃ : ℝ) * (x : ℝ) * Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ) := by ring
  linarith [show (1 + 2 * U * (Real.log 4 + 1) * (C₁₃ : ℝ)) * (x : ℝ) * Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ) =
    (x : ℝ) * Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ) +
    2 * U * (Real.log 4 + 1) * (C₁₃ : ℝ) * (x : ℝ) * Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ) by ring]

set_option maxHeartbeats 800000 in
/-- Erdős (1952) Theorem: `F_f(n) ≫ n (log n)^{c log log log n}`. -/
theorem erdos_1952 (f : ℤ[X]) (hf : Irreducible f) (hd : 2 ≤ f.natDegree) :
    ∃ c > (0 : ℝ),
      (fun n : ℕ ↦ (n : ℝ) * Real.log n ^ (c * Real.log (Real.log (Real.log n)))) =O[atTop]
        fun n ↦ (Erdos976.F f n : ℝ) := by
  classical
  let d := f.natDegree
  obtain ⟨S, hS1, hS⟩ := OMA.Growth976.natAbs_eval_le f
  obtain ⟨C_g, hCg⟩ := OMA.Growth976.log_abs_eval_ge hf hd
  let C₁₃ : ℕ := S + 2
  have hC₁₃ : 1 ≤ C₁₃ := by omega
  have hS_lt_C13 : (S : ℝ) < (C₁₃ : ℝ) ^ (d - 1) := by
    have h1 : S < C₁₃ ^ (d - 1) := by
      have : C₁₃ ≤ C₁₃ ^ (d - 1) := le_self_pow₀ (by omega) (by omega)
      omega
    exact_mod_cast h1
  obtain ⟨c₆, hc₆, hLem1⟩ := lemma1_hits_lower f hf hd
  obtain ⟨C₁₄, hC₁₄, hLem2⟩ := lemma2_U_card_lower f hf hd C₁₃ hC₁₃
  -- Lemma 6 from Small976.of_mertens + Sharp976.close
  have hMertens_up := OMA.Sharp976.close f hf (by omega) (OMA.Average976.averaged f hf (by omega))
  obtain ⟨K₆, hLem6⟩ := OMA.Small976.of_mertens f hf hd hMertens_up 1 le_rfl
  let c₁₆ : ℝ := c₆ / 2
  have hc₁₆ : 0 < c₁₆ := by positivity
  let c₂ : ℝ := c₁₆ / (4 * (d : ℝ))
  have hc₂ : 0 < c₂ := by positivity
  refine ⟨c₂, hc₂, ?_⟩
  -- Prove eventually n * (log n)^(c₂ * log log log n) ≤ F f n
  have hev_bound : ∀ᶠ x : ℕ in atTop,
      (x : ℝ) * Real.log (x : ℝ) ^ (c₂ * Real.log (Real.log (Real.log (x : ℝ)))) ≤ (Erdos976.F f x : ℝ) := by
    have hev_L3 : ∀ᶠ x : ℕ in atTop,
        max (2 * C₁₄ / c₆ + 1) (4 * (C₁₄ * (1 + |C_g|) + (d : ℝ) + |C_g| + |K₆| + 1) / c₁₆ + 2) ≤
          Real.log (Real.log (Real.log (x : ℝ))) :=
      tendsto_log_log_log_nat.eventually_ge_atTop _
    have hev_L2 : ∀ᶠ x : ℕ in atTop, max 4 ((C₁₄ + (d : ℝ) + |C_g| + |K₆| + 1) * 4 / c₁₆ + 2) ≤
        Real.log (Real.log (x : ℝ)) :=
      tendsto_log_log_nat.eventually_ge_atTop _
    have hev_L1 : ∀ᶠ x : ℕ in atTop,
        max (16 : ℝ) (4 * (d : ℝ) * c₂ * Real.log (Real.log (x : ℝ)) * Real.log (Real.log (Real.log (x : ℝ))) +
          4 * (d : ℝ) * Real.log (Real.log (x : ℝ)) + 4 * |C_g| + 4) ≤ Real.log (x : ℝ) := by
      -- Since log log x * log log log x ≤ (log log x)^2 ≤ (6 * (log x)^(1/6))^2 = 36 * (log x)^(1/3) = o(log x)!
      have h1 : ∀ᶠ x : ℕ in atTop,
          (4 * (d : ℝ) * c₂ * 36 + 4 * (d : ℝ) * 6 + 4 * |C_g| + 20) ^ 3 ≤ Real.log (x : ℝ) :=
        tendsto_log_nat.eventually_ge_atTop _
      filter_upwards [h1, tendsto_log_log_nat.eventually_ge_atTop 2] with x hx1 hL2
      have hL1_pos : 0 < Real.log (x : ℝ) := by
        have hpos : (0 : ℝ) < (4 * (d : ℝ) * c₂ * 36 + 4 * (d : ℝ) * 6 + 4 * |C_g| + 20) ^ 3 := by positivity
        linarith
      have hL2_le : Real.log (Real.log (x : ℝ)) ≤ 6 * (Real.log (x : ℝ)) ^ (1 / 6 : ℝ) := by
        have h := Real.log_le_rpow_div hL1_pos.le (by norm_num : (0 : ℝ) < 1 / 6)
        linarith [show (Real.log (x : ℝ)) ^ (1 / 6 : ℝ) / (1 / 6 : ℝ) = 6 * (Real.log (x : ℝ)) ^ (1 / 6 : ℝ) by ring]
      have hL3_le : Real.log (Real.log (Real.log (x : ℝ))) ≤ Real.log (Real.log (x : ℝ)) :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hprod : Real.log (Real.log (x : ℝ)) * Real.log (Real.log (Real.log (x : ℝ))) ≤
          36 * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) := by
        have hsq := pow_le_pow_left₀ (by linarith) hL2_le 2
        rw [mul_pow, ← Real.rpow_natCast ((Real.log (x : ℝ)) ^ (1 / 6 : ℝ)) 2,
          ← Real.rpow_mul hL1_pos.le] at hsq
        have hsq' : (Real.log (Real.log (x : ℝ))) ^ 2 ≤ 36 * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) := by
          rw [show (1 / 6 : ℝ) * (2 : ℕ) = 1 / 3 by norm_num, show (6 : ℝ) ^ 2 = 36 by norm_num] at hsq
          exact hsq
        nlinarith
      have hL1_ge20 : (20 : ℝ) ^ 3 ≤ Real.log (x : ℝ) := by
        have h20 : (20 : ℝ) ≤ 4 * (d : ℝ) * c₂ * 36 + 4 * (d : ℝ) * 6 + 4 * |C_g| + 20 := by
          have : 0 ≤ 4 * (d : ℝ) * c₂ * 36 + 4 * (d : ℝ) * 6 + 4 * |C_g| := by positivity
          linarith
        exact (pow_le_pow_left₀ (by norm_num) h20 3).trans hx1
      have h13_ge1 : (1 : ℝ) ≤ (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      have hcub_le : (4 * (d : ℝ) * c₂ * 36 + 4 * (d : ℝ) * 6 + 4 * |C_g| + 20) * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) ≤
          Real.log (x : ℝ) := by
        have hcb : 4 * (d : ℝ) * c₂ * 36 + 4 * (d : ℝ) * 6 + 4 * |C_g| + 20 ≤ (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) := by
          rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) hL1_pos.le (by norm_num : (0 : ℝ) < 3)]
          exact_mod_cast hx1
        have hpow3 : ((Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) ^ 3 = Real.log (x : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL1_pos.le]; norm_num
        have hsq : ((Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) ^ 2 ≤ ((Real.log (x : ℝ)) ^ (1 / 3 : ℝ)) ^ 3 := by
          rw [pow_succ]; nlinarith [pow_nonneg (show 0 ≤ (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) by positivity) 2]
        nlinarith [pow_nonneg (show 0 ≤ (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) by positivity) 2]
      have h16_le_13 : (Real.log (x : ℝ)) ^ (1 / 6 : ℝ) ≤ (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      apply max_le
      · linarith
      · have hconst : 4 * |C_g| + 4 ≤ (4 * |C_g| + 20) * (Real.log (x : ℝ)) ^ (1 / 3 : ℝ) := by
          nlinarith [abs_nonneg C_g]
        nlinarith [mul_le_mul_of_nonneg_left hprod (show 0 ≤ 4 * (d : ℝ) * c₂ by positivity),
          mul_le_mul_of_nonneg_left (hL2_le.trans (mul_le_mul_of_nonneg_left h16_le_13 (by norm_num)))
            (show 0 ≤ 4 * (d : ℝ) by positivity)]
    filter_upwards [hLem1, hLem2, hLem6, hev_L1, hev_L2, hev_L3, eventually_ge_atTop 16] with
      x h1 h2 h6 hL1 hL2 hL3 hx16
    by_contra! hFlt
    have hxR : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have hL1_16 : (16 : ℝ) ≤ Real.log (x : ℝ) := (le_max_left _ _).trans hL1
    have hL2_4 : (4 : ℝ) ≤ Real.log (Real.log (x : ℝ)) := (le_max_left _ _).trans hL2
    have hL3_pos : 0 < Real.log (Real.log (Real.log (x : ℝ))) := by
      have h := (le_max_left _ _).trans hL3
      have : 0 < 2 * C₁₄ / c₆ + 1 := by positivity
      linarith
    -- Every prime factor of |f(k)| (k ∈ Icc 1 x) is ≤ F f x
    have hprod_ne : (∏ m ∈ Icc 1 x, f.eval (m : ℤ)).natAbs ≠ 0 := by
      rw [Int.natAbs_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun m _ => OMA.Growth976.eval_ne_zero hf hd (m : ℤ)
    have hp_le_F : ∀ k ∈ Icc 1 x, ∀ p : ℕ, p.Prime → p ∣ (f.eval (k : ℤ)).natAbs → p ≤ Erdos976.F f x := by
      intro k hk p hp hpk
      have hkdvd : (f.eval (k : ℤ)).natAbs ∣ (∏ m ∈ Icc 1 x, f.eval (m : ℤ)).natAbs :=
        Int.natAbs_dvd_natAbs.mpr (Finset.dvd_prod_of_mem _ hk)
      exact Nat.le_maxPrimeFac hprod_ne hp (hpk.trans hkdvd)
    -- Bound log (F f x) from hFlt
    have hlogF : ∀ p : ℕ, 0 < p → p ≤ Erdos976.F f x →
        Real.log (p : ℝ) ≤ Real.log (x : ℝ) + c₂ * Real.log (Real.log (x : ℝ)) * Real.log (Real.log (Real.log (x : ℝ))) := by
      intro p hp_pos hpF
      have hlt : (p : ℝ) < (x : ℝ) * Real.log (x : ℝ) ^ (c₂ * Real.log (Real.log (Real.log (x : ℝ)))) :=
        (by exact_mod_cast hpF : (p : ℝ) ≤ (Erdos976.F f x : ℝ)).trans_lt hFlt
      have h1 := Real.log_le_log (by exact_mod_cast hp_pos) hlt.le
      rw [Real.log_mul hxR.ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
        Real.log_rpow (by linarith)] at h1
      linarith
    -- For u ∈ USet f C₁₃ x, every prime in big x |f(u)| exceeds C₁₃ * x * log log x
    let U := USet f C₁₃ x
    have hU_sub : U ⊆ Icc 1 x := fun u hu => by
      have h1 := mem_Icc.mp (mem_filter.mp hu).1
      exact mem_Icc.mpr ⟨by omega, h1.2⟩
    have hbig_prime_gt : ∀ u ∈ U, ∀ p ∈ OMA.Split976.big x (f.eval (u : ℤ)).natAbs,
        (C₁₃ : ℝ) * (x : ℝ) * Real.log (Real.log (x : ℝ)) < (p : ℝ) := by
      intro u hu p hp
      have hp_mem := List.mem_filter.mp hp
      have hpp := Nat.prime_of_mem_primeFactorsList hp_mem.1
      have hpx : x < p := of_decide_eq_true hp_mem.2
      have hpdvd : (p : ℤ) ∣ f.eval (u : ℤ) := by
        simpa [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mp (Nat.dvd_of_mem_primeFactorsList hp_mem.1)
      have hnotle : ¬ p ≤ ⌊(C₁₃ : ℝ) * (x : ℝ) * Real.log (Real.log (x : ℝ))⌋₊ := by
        intro hle
        exact (mem_filter.mp hu).2 p (mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hle, hpp⟩,
          fun hm => by have := (Nat.mem_primesLE.mp hm).1; omega⟩) hpdvd
      push Not at hnotle
      exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hnotle)
    -- Lemma 3: for u ∈ U, (big x |f(u)|).length ≤ d - 1
    have hLem3_len : ∀ u ∈ U, (OMA.Split976.big x (f.eval (u : ℤ)).natAbs).length ≤ d - 1 := by
      intro u hu
      by_contra! hgt
      have hge : d ≤ (OMA.Split976.big x (f.eval (u : ℤ)).natAbs).length := by omega
      have hfk_pos : 0 < (f.eval (u : ℤ)).natAbs := Int.natAbs_pos.mpr (OMA.Growth976.eval_ne_zero hf hd (u : ℤ))
      have hfk_le : ((f.eval (u : ℤ)).natAbs : ℝ) ≤ (S : ℝ) * (x : ℝ) ^ d := by
        have := (hS u (mem_Icc.mp (hU_sub hu)).1).trans (Nat.mul_le_mul_left S (Nat.pow_le_pow_left (mem_Icc.mp (hU_sub hu)).2 d))
        exact_mod_cast this
      have hbig_le : ((OMA.Split976.big x (f.eval (u : ℤ)).natAbs).prod : ℝ) ≤ ((f.eval (u : ℤ)).natAbs : ℝ) := by
        have hsp := OMA.Split976.split x (f.eval (u : ℤ)).natAbs hfk_pos.ne'
        have hs1 : 1 ≤ OMA.Split976.small x (f.eval (u : ℤ)).natAbs := OMA.Split976.small_pos x _ hfk_pos
        have : (OMA.Split976.big x (f.eval (u : ℤ)).natAbs).prod ≤ (f.eval (u : ℤ)).natAbs := by
          conv_rhs => rw [← hsp]
          exact Nat.le_mul_of_pos_left _ hs1
        exact_mod_cast this
      have hbig_ge : ((C₁₃ : ℝ) * (x : ℝ) * Real.log (Real.log (x : ℝ))) ^ d ≤
          ((OMA.Split976.big x (f.eval (u : ℤ)).natAbs).prod : ℝ) := by
        have h1 : ((C₁₃ : ℝ) * (x : ℝ) * Real.log (Real.log (x : ℝ))) ^ (OMA.Split976.big x (f.eval (u : ℤ)).natAbs).length ≤
            ((OMA.Split976.big x (f.eval (u : ℤ)).natAbs).prod : ℝ) := by
          have hll : ∀ l : List ℕ, (∀ p ∈ l, (C₁₃ : ℝ) * (x : ℝ) * Real.log (Real.log (x : ℝ)) < (p : ℝ)) →
              ((C₁₃ : ℝ) * (x : ℝ) * Real.log (Real.log (x : ℝ))) ^ l.length ≤ (l.prod : ℝ) := by
            intro l; induction l with
            | nil => intro _; simp
            | cons a t ih =>
              intro hl
              rw [List.length_cons, pow_succ', List.prod_cons, Nat.cast_mul]
              exact mul_le_mul (hl a (List.mem_cons_self ..)).le
                (ih fun q hq => hl q (List.mem_cons_of_mem a hq)) (by positivity) (by positivity)
          exact hll _ (hbig_prime_gt u hu)
        have hbase : 1 ≤ (C₁₃ : ℝ) * (x : ℝ) * Real.log (Real.log (x : ℝ)) := by
          have hC1 : (1 : ℝ) ≤ C₁₃ := by exact_mod_cast hC₁₃
          have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
          have : (1 : ℝ) ≤ (C₁₃ : ℝ) * (x : ℝ) := by nlinarith
          nlinarith
        exact (pow_le_pow_right₀ hbase hge).trans h1
      have hgtS : (S : ℝ) * (x : ℝ) ^ d < ((C₁₃ : ℝ) * (x : ℝ) * Real.log (Real.log (x : ℝ))) ^ d := by
        rw [mul_pow, mul_pow]
        have hC_gt_S : (S : ℝ) < (C₁₃ : ℝ) ^ d := by
          have : (1 : ℝ) ≤ C₁₃ := by exact_mod_cast hC₁₃
          exact hS_lt_C13.trans_le (pow_le_pow_right₀ this (by omega))
        have hL2pow : 1 ≤ (Real.log (Real.log (x : ℝ))) ^ d := one_le_pow₀ (by linarith)
        have h1 : (S : ℝ) * (x : ℝ) ^ d < (C₁₃ : ℝ) ^ d * (x : ℝ) ^ d :=
          mul_lt_mul_of_pos_right hC_gt_S (pow_pos hxR d)
        have h2 : (C₁₃ : ℝ) ^ d * (x : ℝ) ^ d ≤ (C₁₃ : ℝ) ^ d * (x : ℝ) ^ d * (Real.log (Real.log (x : ℝ))) ^ d :=
          le_mul_of_one_le_right (by positivity) hL2pow
        exact h1.trans_le h2
      linarith
    -- Lemma 5: for u ∈ U with 0 < dPlus f x u, (big x |f(u)|).length ≤ d - 2
    let UHit := U.filter (fun u => 0 < dPlus f x u)
    have hLem5_len : ∀ u ∈ UHit, (OMA.Split976.big x (f.eval (u : ℤ)).natAbs).length ≤ d - 2 := by
      intro u hu
      obtain ⟨huU, huHit⟩ := mem_filter.mp hu
      have hfk_pos : 0 < (f.eval (u : ℤ)).natAbs := Int.natAbs_pos.mpr (OMA.Growth976.eval_ne_zero hf hd (u : ℤ))
      obtain ⟨a, ha⟩ := Finset.card_pos.mp huHit
      obtain ⟨haA, hadvd⟩ := mem_filter.mp ha
      obtain ⟨q, hqQ, haI⟩ := mem_biUnion.mp haA
      obtain ⟨p, hpP, rfl⟩ := mem_image.mp haI
      have hple : p ≤ x / q := (Nat.mem_primesLE.mp (mem_filter.mp hpP).1).1
      have hpq_le : p * q ≤ x := (Nat.mul_le_mul_right q hple).trans (Nat.div_mul_le_self x q)
      have hqpos : (0 : ℝ) < q := by exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp hqQ).1).pos
      have hpq_gt : (x : ℝ) / Real.log (Real.log (x : ℝ)) < ((p * q : ℕ) : ℝ) := by
        have h1 := (mem_filter.mp hpP).2.1
        rw [div_lt_iff₀ (by positivity)] at h1
        rw [div_lt_iff₀ (by linarith)]
        push_cast; linarith
      have hadvdN : p * q ∣ (f.eval (u : ℤ)).natAbs := by
        rw [← Int.natAbs_natCast (p * q)]
        exact Int.natAbs_dvd_natAbs.mpr hadvd
      have hsmall_ge : (x : ℝ) / Real.log (Real.log (x : ℝ)) < (OMA.Split976.small x (f.eval (u : ℤ)).natAbs : ℝ) := by
        have hdvd_s := OMA.Split976.divisor_small hfk_pos hadvdN hpq_le
        have hle_s : p * q ≤ OMA.Split976.small x (f.eval (u : ℤ)).natAbs :=
          Nat.le_of_dvd (OMA.Split976.small_pos x _ hfk_pos) hdvd_s
        exact hpq_gt.trans_le (by exact_mod_cast hle_s)
      by_contra! hgt
      have hge : d - 1 ≤ (OMA.Split976.big x (f.eval (u : ℤ)).natAbs).length := by omega
      have hfk_le : ((f.eval (u : ℤ)).natAbs : ℝ) ≤ (S : ℝ) * (x : ℝ) ^ d := by
        have := (hS u (mem_Icc.mp (hU_sub huU)).1).trans (Nat.mul_le_mul_left S (Nat.pow_le_pow_left (mem_Icc.mp (hU_sub huU)).2 d))
        exact_mod_cast this
      have hbig_ge : ((C₁₃ : ℝ) * (x : ℝ) * Real.log (Real.log (x : ℝ))) ^ (d - 1) ≤
          ((OMA.Split976.big x (f.eval (u : ℤ)).natAbs).prod : ℝ) := by
        have hll : ∀ l : List ℕ, (∀ r ∈ l, (C₁₃ : ℝ) * (x : ℝ) * Real.log (Real.log (x : ℝ)) < (r : ℝ)) →
            ((C₁₃ : ℝ) * (x : ℝ) * Real.log (Real.log (x : ℝ))) ^ l.length ≤ (l.prod : ℝ) := by
          intro l; induction l with
          | nil => intro _; simp
          | cons r t ih =>
            intro hl
            rw [List.length_cons, pow_succ', List.prod_cons, Nat.cast_mul]
            exact mul_le_mul (hl r (List.mem_cons_self ..)).le
              (ih fun r' hr' => hl r' (List.mem_cons_of_mem r hr')) (by positivity) (by positivity)
        have hbase : 1 ≤ (C₁₃ : ℝ) * (x : ℝ) * Real.log (Real.log (x : ℝ)) := by
          have hC1 : (1 : ℝ) ≤ C₁₃ := by exact_mod_cast hC₁₃
          have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
          have : (1 : ℝ) ≤ (C₁₃ : ℝ) * (x : ℝ) := by nlinarith
          nlinarith
        exact (pow_le_pow_right₀ hbase hge).trans (hll _ (hbig_prime_gt u huU))
      have hsp : ((f.eval (u : ℤ)).natAbs : ℝ) =
          (OMA.Split976.small x (f.eval (u : ℤ)).natAbs : ℝ) * ((OMA.Split976.big x (f.eval (u : ℤ)).natAbs).prod : ℝ) := by
        exact_mod_cast (OMA.Split976.split x (f.eval (u : ℤ)).natAbs hfk_pos.ne').symm
      have hprod_gt : (S : ℝ) * (x : ℝ) ^ d < ((f.eval (u : ℤ)).natAbs : ℝ) := by
        rw [hsp]
        have h1 : ((x : ℝ) / Real.log (Real.log (x : ℝ))) *
              ((C₁₃ : ℝ) * (x : ℝ) * Real.log (Real.log (x : ℝ))) ^ (d - 1) <
            (OMA.Split976.small x (f.eval (u : ℤ)).natAbs : ℝ) *
              ((OMA.Split976.big x (f.eval (u : ℤ)).natAbs).prod : ℝ) :=
          (mul_lt_mul_of_pos_right hsmall_ge (by positivity)).trans_le
            (mul_le_mul_of_nonneg_left hbig_ge (by positivity))
        have h2 : (S : ℝ) * (x : ℝ) ^ d < ((x : ℝ) / Real.log (Real.log (x : ℝ))) *
              ((C₁₃ : ℝ) * (x : ℝ) * Real.log (Real.log (x : ℝ))) ^ (d - 1) := by
          rw [mul_pow, mul_pow]
          have hxd : (x : ℝ) * (x : ℝ) ^ (d - 1) = (x : ℝ) ^ d := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
          have hL2_ge1 : (1 : ℝ) ≤ (Real.log (Real.log (x : ℝ))) ^ (d - 1) / Real.log (Real.log (x : ℝ)) := by
            rw [le_div_iff₀ (by linarith), one_mul]
            exact le_self_pow₀ (by linarith) (by omega : d - 1 ≠ 0)
          have hrew : ((x : ℝ) / Real.log (Real.log (x : ℝ))) *
              ((C₁₃ : ℝ) ^ (d - 1) * (x : ℝ) ^ (d - 1) * (Real.log (Real.log (x : ℝ))) ^ (d - 1)) =
              (C₁₃ : ℝ) ^ (d - 1) * (x : ℝ) ^ d * ((Real.log (Real.log (x : ℝ))) ^ (d - 1) / Real.log (Real.log (x : ℝ))) := by
            rw [← hxd]; ring
          rw [hrew]
          have hlt1 : (S : ℝ) * (x : ℝ) ^ d < (C₁₃ : ℝ) ^ (d - 1) * (x : ℝ) ^ d :=
            mul_lt_mul_of_pos_right hS_lt_C13 (pow_pos hxR d)
          exact hlt1.trans_le (le_mul_of_one_le_right (by positivity) hL2_ge1)
        exact h2.trans h1
      linarith
    -- Helper: log (small x |f(u)|) lower bound from (big x |f(u)|).length ≤ m
    have hlog_small_ge : ∀ u ∈ U, ∀ m : ℕ, (OMA.Split976.big x (f.eval (u : ℤ)).natAbs).length ≤ m →
        ((d : ℝ) - (m : ℝ)) * Real.log (x : ℝ) -
          (m : ℝ) * c₂ * Real.log (Real.log (x : ℝ)) * Real.log (Real.log (Real.log (x : ℝ))) -
          (d : ℝ) * Real.log (Real.log (x : ℝ)) - C_g ≤
        Real.log (OMA.Split976.small x (f.eval (u : ℤ)).natAbs : ℝ) := by
      intro u hu m hm
      have hfk_pos : 0 < (f.eval (u : ℤ)).natAbs := Int.natAbs_pos.mpr (OMA.Growth976.eval_ne_zero hf hd (u : ℤ))
      have hu_gt : (x : ℝ) / Real.log (x : ℝ) < (u : ℝ) := by
        have h1 : ⌊(x : ℝ) / Real.log (x : ℝ)⌋₊ + 1 ≤ u := (mem_Icc.mp (mem_filter.mp hu).1).1
        exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast h1)
      have hlog_f : (d : ℝ) * Real.log (x : ℝ) - (d : ℝ) * Real.log (Real.log (x : ℝ)) - C_g ≤
          Real.log ((f.eval (u : ℤ)).natAbs : ℝ) := by
        have h1 := hCg u (mem_Icc.mp (hU_sub hu)).1
        have hcast : (((f.eval (u : ℤ)).natAbs : ℕ) : ℝ) = |((f.eval (u : ℤ) : ℤ) : ℝ)| := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        rw [hcast]
        have hlogu : Real.log (x : ℝ) - Real.log (Real.log (x : ℝ)) ≤ Real.log (u : ℝ) := by
          rw [← Real.log_div hxR.ne' (by linarith)]
          exact Real.log_le_log (by positivity) hu_gt.le
        have := mul_le_mul_of_nonneg_left hlogu (Nat.cast_nonneg d)
        linarith
      have hlog_big : Real.log ((OMA.Split976.big x (f.eval (u : ℤ)).natAbs).prod : ℝ) ≤
          (m : ℝ) * (Real.log (x : ℝ) + c₂ * Real.log (Real.log (x : ℝ)) * Real.log (Real.log (Real.log (x : ℝ)))) := by
        have hll : ∀ l : List ℕ, (∀ p ∈ l, p.Prime ∧ p ∣ (f.eval (u : ℤ)).natAbs) →
            Real.log (l.prod : ℝ) ≤ (l.length : ℝ) *
              (Real.log (x : ℝ) + c₂ * Real.log (Real.log (x : ℝ)) * Real.log (Real.log (Real.log (x : ℝ)))) := by
          intro l; induction l with
          | nil => intro _; simp
          | cons p t ih =>
            intro hl
            obtain ⟨hpp, hpdvd⟩ := hl p (List.mem_cons_self ..)
            have htpos : (0 : ℝ) < (t.prod : ℝ) := by
              have : 0 < t.prod := List.prod_pos fun q hq => (hl q (List.mem_cons_of_mem p hq)).1.pos
              exact_mod_cast this
            rw [List.prod_cons, Nat.cast_mul, Real.log_mul (by exact_mod_cast hpp.ne_zero) htpos.ne',
              List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
            have hp_b := hlogF p hpp.pos (hp_le_F u (hU_sub hu) p hpp hpdvd)
            have ht_b := ih fun q hq => hl q (List.mem_cons_of_mem p hq)
            linarith
        have hb := hll (OMA.Split976.big x (f.eval (u : ℤ)).natAbs) fun p hp => by
          have hm1 := (List.mem_filter.mp hp).1
          exact ⟨Nat.prime_of_mem_primeFactorsList hm1, Nat.dvd_of_mem_primeFactorsList hm1⟩
        exact hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (by positivity))
      have hsp : Real.log ((f.eval (u : ℤ)).natAbs : ℝ) =
          Real.log (OMA.Split976.small x (f.eval (u : ℤ)).natAbs : ℝ) +
          Real.log ((OMA.Split976.big x (f.eval (u : ℤ)).natAbs).prod : ℝ) := by
        have hspN := OMA.Split976.split x (f.eval (u : ℤ)).natAbs hfk_pos.ne'
        have hspos : (0 : ℝ) < OMA.Split976.small x (f.eval (u : ℤ)).natAbs :=
          by exact_mod_cast OMA.Split976.small_pos x _ hfk_pos
        have hbpos : (0 : ℝ) < (OMA.Split976.big x (f.eval (u : ℤ)).natAbs).prod := by
          have : 0 < (OMA.Split976.big x (f.eval (u : ℤ)).natAbs).prod := by
            by_contra! h0; have : (OMA.Split976.big x (f.eval (u : ℤ)).natAbs).prod = 0 := by omega
            rw [this, mul_zero] at hspN; omega
          exact_mod_cast this
        rw [← Real.log_mul hspos.ne' hbpos.ne', ← Nat.cast_mul, hspN]
      linarith
    -- Lemma 4: UHit.card ≥ c₁₆ * x * log log x * log log log x / log x
    have hLem4 : c₁₆ * (x : ℝ) * Real.log (Real.log (x : ℝ)) *
          Real.log (Real.log (Real.log (x : ℝ))) / Real.log (x : ℝ) ≤ (UHit.card : ℝ) := by
      have hsub : (Icc 1 x).filter (fun k => 0 < dPlus f x k) ⊆ UHit ∪ ((Icc 1 x) \ U) := by
        intro k hk
        by_cases hkU : k ∈ U
        · exact mem_union_left _ (mem_filter.mpr ⟨hkU, (mem_filter.mp hk).2⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hk).1, hkU⟩)
      have hcard : (((Icc 1 x).filter (fun k => 0 < dPlus f x k)).card : ℝ) ≤
          (UHit.card : ℝ) + (((Icc 1 x) \ U).card : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans (Finset.card_union_le _ _)
      have hC14_lt : C₁₄ ≤ c₁₆ * Real.log (Real.log (Real.log (x : ℝ))) := by
        have h := (le_max_left _ _).trans hL3
        have hmul := (div_le_iff₀ hc₆).mp (by linarith : 2 * C₁₄ / c₆ ≤ Real.log (Real.log (Real.log (x : ℝ))))
        dsimp [c₁₆]; linarith
      have h2' : (((Icc 1 x) \ U).card : ℝ) ≤
          c₁₆ * (x : ℝ) * Real.log (Real.log (x : ℝ)) *
            Real.log (Real.log (Real.log (x : ℝ))) / Real.log (x : ℝ) := by
        refine h2.trans ?_
        apply div_le_div_of_nonneg_right _ (by linarith)
        have := mul_le_mul_of_nonneg_right hC14_lt (show 0 ≤ (x : ℝ) * Real.log (Real.log (x : ℝ)) by positivity)
        linarith
      have hc6_eq : c₆ = c₁₆ + c₁₆ := by dsimp [c₁₆]; ring
      rw [hc6_eq] at h1
      linarith [show (c₁₆ + c₁₆) * (x : ℝ) * Real.log (Real.log (x : ℝ)) *
        Real.log (Real.log (Real.log (x : ℝ))) / Real.log (x : ℝ) =
        c₁₆ * (x : ℝ) * Real.log (Real.log (x : ℝ)) *
          Real.log (Real.log (Real.log (x : ℝ))) / Real.log (x : ℝ) +
        c₁₆ * (x : ℝ) * Real.log (Real.log (x : ℝ)) *
          Real.log (Real.log (Real.log (x : ℝ))) / Real.log (x : ℝ) by ring]
    -- Sum log (small x |f(u)|) over U and contradict Lemma 6!
    let L₃ : ℝ := Real.log (x : ℝ) -
      (d : ℝ) * c₂ * Real.log (Real.log (x : ℝ)) * Real.log (Real.log (Real.log (x : ℝ))) -
      (d : ℝ) * Real.log (Real.log (x : ℝ)) - C_g
    have hL₃_nn : 0 ≤ L₃ := by
      have h := (le_max_right _ _).trans hL1
      have hCg_le : C_g ≤ |C_g| := le_abs_self C_g
      dsimp [L₃]; linarith
    have hL₃_le : L₃ ≤ Real.log (x : ℝ) + |C_g| := by
      have hCg_ge : -|C_g| ≤ C_g := neg_abs_le C_g
      dsimp [L₃]
      have : 0 ≤ (d : ℝ) * c₂ * Real.log (Real.log (x : ℝ)) * Real.log (Real.log (Real.log (x : ℝ))) := by positivity
      have : 0 ≤ (d : ℝ) * Real.log (Real.log (x : ℝ)) := by positivity
      linarith
    have hsum_lo : (U.card : ℝ) * L₃ + (UHit.card : ℝ) * Real.log (x : ℝ) ≤
        ∑ k ∈ Icc 1 x, Real.log (OMA.Split976.small x (f.eval (k : ℤ)).natAbs : ℝ) := by
      have h1 : ∑ u ∈ U, Real.log (OMA.Split976.small x (f.eval (u : ℤ)).natAbs : ℝ) ≤
          ∑ k ∈ Icc 1 x, Real.log (OMA.Split976.small x (f.eval (k : ℤ)).natAbs : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun k _ _ => Real.log_natCast_nonneg _
      refine le_trans ?_ h1
      rw [← Finset.sum_sdiff (s₁ := UHit) (s₂ := U) (filter_subset _ _)]
      have hUHit_ge : ∑ u ∈ UHit, Real.log (OMA.Split976.small x (f.eval (u : ℤ)).natAbs : ℝ) ≥
          (UHit.card : ℝ) * (L₃ + Real.log (x : ℝ)) := by
        calc (UHit.card : ℝ) * (L₃ + Real.log (x : ℝ))
            = ∑ _u ∈ UHit, (L₃ + Real.log (x : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ u ∈ UHit, Real.log (OMA.Split976.small x (f.eval (u : ℤ)).natAbs : ℝ) := by
              apply Finset.sum_le_sum; intro u hu
              have h5 := hlog_small_ge u (mem_filter.mp hu).1 (d - 2) (hLem5_len u hu)
              have hd2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
                rw [Nat.cast_sub hd]; push_cast; rfl
              rw [hd2] at h5
              have hnn : 0 ≤ 2 * c₂ * Real.log (Real.log (x : ℝ)) * Real.log (Real.log (Real.log (x : ℝ))) := by positivity
              dsimp [L₃]; linarith
      have hUrest_ge : ∑ u ∈ U \ UHit, Real.log (OMA.Split976.small x (f.eval (u : ℤ)).natAbs : ℝ) ≥
          ((U \ UHit).card : ℝ) * L₃ := by
        calc ((U \ UHit).card : ℝ) * L₃ = ∑ _u ∈ U \ UHit, L₃ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ u ∈ U \ UHit, Real.log (OMA.Split976.small x (f.eval (u : ℤ)).natAbs : ℝ) := by
              apply Finset.sum_le_sum; intro u hu
              have h3 := hlog_small_ge u (mem_sdiff.mp hu).1 (d - 1) (hLem3_len u (mem_sdiff.mp hu).1)
              have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; rfl
              rw [hd1] at h3
              have hnn : 0 ≤ c₂ * Real.log (Real.log (x : ℝ)) * Real.log (Real.log (Real.log (x : ℝ))) := by positivity
              dsimp [L₃]; linarith
      have hcard_split : ((U \ UHit).card : ℝ) + (UHit.card : ℝ) = (U.card : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card (filter_subset _ _)
      have hmul_eq : ((U \ UHit).card : ℝ) * L₃ + (UHit.card : ℝ) * (L₃ + Real.log (x : ℝ)) =
          (U.card : ℝ) * L₃ + (UHit.card : ℝ) * Real.log (x : ℝ) := by
        rw [← hcard_split]; ring
      linarith
    have hUcard_ge : (x : ℝ) - C₁₄ * (x : ℝ) * Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ) ≤ (U.card : ℝ) := by
      have h := Finset.card_sdiff_add_card_eq_card hU_sub
      rw [Nat.card_Icc, Nat.add_one_sub_one] at h
      have hR : (((Icc 1 x) \ U).card : ℝ) + (U.card : ℝ) = (x : ℝ) := by exact_mod_cast h
      linarith
    have hUL3 : (x : ℝ) * L₃ - C₁₄ * (x : ℝ) * Real.log (Real.log (x : ℝ)) * (1 + |C_g| / Real.log (x : ℝ)) ≤
        (U.card : ℝ) * L₃ := by
      have h1 := mul_le_mul_of_nonneg_right hUcard_ge hL₃_nn
      have h2 : (C₁₄ * (x : ℝ) * Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ)) * L₃ ≤
          C₁₄ * (x : ℝ) * Real.log (Real.log (x : ℝ)) * (1 + |C_g| / Real.log (x : ℝ)) := by
        have h := mul_le_mul_of_nonneg_left hL₃_le
          (show 0 ≤ C₁₄ * (x : ℝ) * Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ) by positivity)
        refine h.trans (le_of_eq ?_)
        field_simp
      linarith
    have hUHit_log : c₁₆ * (x : ℝ) * Real.log (Real.log (x : ℝ)) * Real.log (Real.log (Real.log (x : ℝ))) ≤
        (UHit.card : ℝ) * Real.log (x : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hLem4 (show 0 ≤ Real.log (x : ℝ) by linarith)
      rwa [div_mul_cancel₀ _ (by linarith)] at h
    have hdc₂ : (d : ℝ) * c₂ = c₁₆ / 4 := by
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      dsimp [c₂]; field_simp
    -- Compare lower bound with Lemma 6: x * log x + K₆ * x
    have h6' : ∑ k ∈ Icc 1 x, Real.log (OMA.Split976.small x (f.eval (k : ℤ)).natAbs : ℝ) ≤
        (x : ℝ) * Real.log (x : ℝ) + K₆ * (x : ℝ) := by simpa [one_mul] using h6
    have hCg_div : |C_g| / Real.log (x : ℝ) ≤ |C_g| := by
      exact div_le_self (abs_nonneg _) (by linarith)
    have hmain_pos : (x : ℝ) * ((c₁₆ / 2) * Real.log (Real.log (x : ℝ)) * Real.log (Real.log (Real.log (x : ℝ))) -
        (C₁₄ * (1 + |C_g|) + (d : ℝ) + |C_g| + |K₆|) * Real.log (Real.log (x : ℝ))) > 0 := by
      apply mul_pos hxR
      have hL3_big := (le_max_right _ _).trans hL3
      have h1 : (C₁₄ * (1 + |C_g|) + (d : ℝ) + |C_g| + |K₆| + 1) * 4 ≤
          c₁₆ * Real.log (Real.log (Real.log (x : ℝ))) := by
        have h := (div_le_iff₀ hc₁₆).mp (by linarith :
          4 * (C₁₄ * (1 + |C_g|) + (d : ℝ) + |C_g| + |K₆| + 1) / c₁₆ ≤
            Real.log (Real.log (Real.log (x : ℝ))))
        linarith
      have h2 : C₁₄ * (1 + |C_g|) + (d : ℝ) + |C_g| + |K₆| <
          (c₁₆ / 2) * Real.log (Real.log (Real.log (x : ℝ))) := by
        have hnn : 0 ≤ c₁₆ * Real.log (Real.log (Real.log (x : ℝ))) := by positivity
        linarith
      nlinarith
    have hcomb : (x : ℝ) * Real.log (x : ℝ) + K₆ * (x : ℝ) <
        (x : ℝ) * L₃ - C₁₄ * (x : ℝ) * Real.log (Real.log (x : ℝ)) * (1 + |C_g| / Real.log (x : ℝ)) +
        c₁₆ * (x : ℝ) * Real.log (Real.log (x : ℝ)) * Real.log (Real.log (Real.log (x : ℝ))) := by
      have hCg_le : C_g ≤ |C_g| := le_abs_self C_g
      have hK6_le : K₆ ≤ |K₆| := le_abs_self K₆
      have h1 : C₁₄ * (x : ℝ) * Real.log (Real.log (x : ℝ)) * (1 + |C_g| / Real.log (x : ℝ)) ≤
          C₁₄ * (x : ℝ) * Real.log (Real.log (x : ℝ)) * (1 + |C_g|) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : (x : ℝ) * (|C_g| + |K₆|) ≤ (x : ℝ) * ((|C_g| + |K₆|) * Real.log (Real.log (x : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hxR.le
        nlinarith [abs_nonneg C_g, abs_nonneg K₆]
      have h3 : (x : ℝ) * ((d : ℝ) * c₂ * Real.log (Real.log (x : ℝ)) * Real.log (Real.log (Real.log (x : ℝ)))) =
          (x : ℝ) * ((c₁₆ / 4) * Real.log (Real.log (x : ℝ)) * Real.log (Real.log (Real.log (x : ℝ)))) := by
        rw [hdc₂]
      have hq : 0 ≤ (x : ℝ) * ((c₁₆ / 4) * Real.log (Real.log (x : ℝ)) * Real.log (Real.log (Real.log (x : ℝ)))) := by
        positivity
      have hdiff : (x : ℝ) * L₃ - C₁₄ * (x : ℝ) * Real.log (Real.log (x : ℝ)) * (1 + |C_g|) +
          c₁₆ * (x : ℝ) * Real.log (Real.log (x : ℝ)) * Real.log (Real.log (Real.log (x : ℝ))) -
          ((x : ℝ) * Real.log (x : ℝ) + K₆ * (x : ℝ)) ≥
          (x : ℝ) * ((c₁₆ / 2) * Real.log (Real.log (x : ℝ)) * Real.log (Real.log (Real.log (x : ℝ))) -
            (C₁₄ * (1 + |C_g|) + (d : ℝ) + |C_g| + |K₆|) * Real.log (Real.log (x : ℝ))) := by
        have h4 : (x : ℝ) * (C_g + K₆) ≤ (x : ℝ) * (|C_g| + |K₆|) :=
          mul_le_mul_of_nonneg_left (by linarith) hxR.le
        dsimp [L₃]
        linarith [h3, hq, h2, h4]
      linarith [h1, hmain_pos, hdiff]
    linarith
  -- Convert hev_bound to IsBigO
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [hev_bound, tendsto_log_nat.eventually_ge_atTop 1] with n hn hL1
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hn

end OMA.Erdos976Main
end

theorem OMA.solution : type_of% @Erdos976.erdos_976.variants.erdos :=
  OMA.Erdos976Main.erdos_1952
