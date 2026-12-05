import OMAStatements.S_arxiv_2611_31549
namespace OMA.P_arxiv_2611_31549
open Polynomial RatFunc
noncomputable def nthPrime (j : ℕ) : ℕ := Nat.nth Nat.Prime j
lemma nthPrime_prime (j : ℕ) : (nthPrime j).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
instance instFactNthPrime (j : ℕ) : Fact (nthPrime j).Prime :=
  ⟨nthPrime_prime j⟩
lemma nthPrime_zero : nthPrime 0 = 2 := Nat.nth_prime_zero_eq_two
lemma nthPrime_strictMono : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime
lemma nthPrime_injective : Function.Injective nthPrime :=
  nthPrime_strictMono.injective
lemma exists_nthPrime_eq {p : ℕ} (hp : p.Prime) : ∃ j : ℕ, nthPrime j = p :=
  ⟨Nat.count Nat.Prime p, Nat.nth_count hp⟩
def stageB : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * n + 1
def stageQ (n : ℕ) : ℕ := 2 * n + 2
noncomputable def ordPoly (h : Polynomial ℚ) (f : RatFunc ℚ) : ℤ :=
  open Classical in
  if f = 0 then 0
  else (multiplicity h f.num : ℤ) - (multiplicity h f.denom : ℤ)
noncomputable def ratFuncMap (E : Type*) [Field E] [Algebra ℚ E] : RatFunc ℚ →+* RatFunc E :=
  IsFractionRing.lift (A := Polynomial ℚ) (K := RatFunc ℚ)
    (g := (algebraMap (Polynomial E) (RatFunc E)).comp (Polynomial.mapRingHom (algebraMap ℚ E)))
    (by
      intro P Q hPQ
      have h1 : Polynomial.map (algebraMap ℚ E) P = Polynomial.map (algebraMap ℚ E) Q :=
        (IsFractionRing.injective (Polynomial E) (RatFunc E)) hPQ
      exact Polynomial.map_injective (algebraMap ℚ E) (algebraMap ℚ E).injective h1)
lemma ratFuncMap_algebraMap (E : Type*) [Field E] [Algebra ℚ E] (P : Polynomial ℚ) :
    ratFuncMap E (algebraMap (Polynomial ℚ) (RatFunc ℚ) P) =
      algebraMap (Polynomial E) (RatFunc E) (P.map (algebraMap ℚ E)) := by
  simpa [ratFuncMap] using
    (IsFractionRing.lift_algebraMap (A := Polynomial ℚ) (K := RatFunc ℚ)
      (g := (algebraMap (Polynomial E) (RatFunc E)).comp (Polynomial.mapRingHom (algebraMap ℚ E)))
      (by
        intro P Q hPQ
        have h1 : Polynomial.map (algebraMap ℚ E) P = Polynomial.map (algebraMap ℚ E) Q :=
          (IsFractionRing.injective (Polynomial E) (RatFunc E)) hPQ
        exact Polynomial.map_injective (algebraMap ℚ E) (algebraMap ℚ E).injective h1) P)
lemma ratFuncMap_X (E : Type*) [Field E] [Algebra ℚ E] :
    ratFuncMap E (RatFunc.X : RatFunc ℚ) = (RatFunc.X : RatFunc E) := by
  have hX : (RatFunc.X : RatFunc ℚ) = algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X := rfl
  have hXE : (RatFunc.X : RatFunc E) = algebraMap (Polynomial E) (RatFunc E) Polynomial.X := rfl
  rw [hX, ratFuncMap_algebraMap, Polynomial.map_X, hXE]
lemma ratFuncMap_C (E : Type*) [Field E] [Algebra ℚ E] (c : ℚ) :
    ratFuncMap E (RatFunc.C c) = RatFunc.C (algebraMap ℚ E c) := by
  have h1 : (RatFunc.C c : RatFunc ℚ) = algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C c) := rfl
  have h2 : (RatFunc.C (algebraMap ℚ E c) : RatFunc E) =
      algebraMap (Polynomial E) (RatFunc E) (Polynomial.C (algebraMap ℚ E c)) := rfl
  rw [h1, ratFuncMap_algebraMap, Polynomial.map_C, h2]
noncomputable def evalTrans {p : ℕ} [Fact p.Prime] {γ : ℚ_[p]}
    (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0) :
    RatFunc ℚ →+* ℚ_[p] :=
  IsFractionRing.lift (A := Polynomial ℚ) (K := RatFunc ℚ)
    (g := (Polynomial.aeval γ).toRingHom)
    (by
      intro P Q hPQ
      by_contra hne
      have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
      have h0 : Polynomial.aeval γ (P - Q) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact hPQ
      exact hγ (P - Q) hsub h0)
lemma evalTrans_algebraMap {p : ℕ} [Fact p.Prime] {γ : ℚ_[p]}
    (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0) (P : Polynomial ℚ) :
    evalTrans hγ (algebraMap (Polynomial ℚ) (RatFunc ℚ) P) = Polynomial.aeval γ P := by
  simp [evalTrans]
lemma evalTrans_X {p : ℕ} [Fact p.Prime] {γ : ℚ_[p]}
    (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0) :
    evalTrans hγ (RatFunc.X : RatFunc ℚ) = γ := by
  have hX : (RatFunc.X : RatFunc ℚ) = algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X := rfl
  rw [hX, evalTrans_algebraMap, Polynomial.aeval_X]
lemma evalTrans_C {p : ℕ} [Fact p.Prime] {γ : ℚ_[p]}
    (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0) (c : ℚ) :
    evalTrans hγ (RatFunc.C c) = algebraMap ℚ ℚ_[p] c := by
  have hC : (RatFunc.C c : RatFunc ℚ) = algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C c) := rfl
  rw [hC, evalTrans_algebraMap, Polynomial.aeval_C]
noncomputable def valTrans {p : ℕ} [Fact p.Prime] {γ : ℚ_[p]}
    (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0) (f : RatFunc ℚ) : ℤ :=
  (evalTrans hγ f).valuation
structure WParam (i : ℕ) where
  a : ℕ
  ha_pos : 1 ≤ a
  ha_le : a ≤ i + 1
  k : Fin i → ℤ
  hk_abs : ∀ h : Fin i, |k h| ≤ (i + 1 : ℤ)
def uExponents (K : ℕ → ℕ) : (i : ℕ) → (Fin i → ℤ) → (Fin i → ℤ)
  | 0, _ => fun h => h.elim0
  | i + 1, k =>
    let prev := uExponents K i (fun h => k h.castSucc)
    fun h =>
      if hh : h.1 < i then
        prev ⟨h.1, hh⟩ - (K i : ℤ) * k ⟨i, Nat.lt_succ_self i⟩
      else
        k ⟨i, Nat.lt_succ_self i⟩
noncomputable def Bpoly (F : ℕ → Polynomial ℚ) (K : ℕ → ℕ) (i : ℕ) : Polynomial ℚ :=
  (∏ h ∈ Finset.range i, F h) ^ (K i)
noncomputable def Ufunc (F : ℕ → Polynomial ℚ) (K : ℕ → ℕ) (i : ℕ) : RatFunc ℚ :=
  algebraMap (Polynomial ℚ) (RatFunc ℚ) (F i) /
    algebraMap (Polynomial ℚ) (RatFunc ℚ) (Bpoly F K i)
noncomputable def bFunc (F : ℕ → Polynomial ℚ) (K : ℕ → ℕ) (n : ℕ) : RatFunc ℚ :=
  Ufunc F K (stageB n)
noncomputable def qFunc (F : ℕ → Polynomial ℚ) (K : ℕ → ℕ) (n : ℕ) : RatFunc ℚ :=
  Ufunc F K (stageQ n)
noncomputable def aFunc (F : ℕ → Polynomial ℚ) (K : ℕ → ℕ) : ℕ → RatFunc ℚ
  | 0 => RatFunc.X
  | n + 1 => aFunc F K n * bFunc F K (n + 1) / qFunc F K n
noncomputable def wFunc (F : ℕ → Polynomial ℚ) (K : ℕ → ℕ) (i : ℕ) (wp : WParam i) : RatFunc ℚ :=
  (Ufunc F K i) ^ wp.a * ∏ h : Fin i, (Ufunc F K h.1) ^ (wp.k h)
noncomputable def Hpoly (F : ℕ → Polynomial ℚ) (K : ℕ → ℕ) (i : ℕ) (wp : WParam i) : Polynomial ℚ :=
  ∏ h : Fin i, (F h.1) ^ ((wp.a : ℤ) * (K i : ℤ) - uExponents K i wp.k h).toNat
noncomputable def polyDerivNum {R : Type*} [CommRing R] (γ : R) (P Q : Polynomial R) : R :=
  P.derivative.eval γ * Q.eval γ - P.eval γ * Q.derivative.eval γ
noncomputable def polyDerivVal {E : Type*} [Field E] (γ : E) (P Q : Polynomial E) : E :=
  polyDerivNum γ P Q / (Q.eval γ) ^ 2
noncomputable def Bring (F : ℕ → Polynomial ℚ) : Subring (RatFunc ℚ) :=
  Subring.closure
    (Set.range (algebraMap (Polynomial ℚ) (RatFunc ℚ)) ∪
      Set.range (fun i : ℕ => (algebraMap (Polynomial ℚ) (RatFunc ℚ) (F i))⁻¹))
noncomputable def Dring (F : ℕ → Polynomial ℚ)
    (α β : ∀ (p : ℕ) [Fact p.Prime], ℤ_[p])
    (hα : ∀ (p : ℕ) [Fact p.Prime], ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval (α p : ℚ_[p]) P ≠ 0)
    (hβ : ∀ (p : ℕ) [Fact p.Prime], ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval (β p : ℚ_[p]) P ≠ 0) :
    Subring (RatFunc ℚ) where
  carrier := {f : RatFunc ℚ | f ∈ Bring F ∧
    ∀ (p : ℕ) [Fact p.Prime], 0 ≤ valTrans (hα p) f ∧ 0 ≤ valTrans (hβ p) f}
  mul_mem' := by
    intro x y hx hy
    refine ⟨(Bring F).mul_mem hx.1 hy.1, fun p _ => ?_⟩
    have hmul : ∀ {γ : ℚ_[p]} (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0),
        0 ≤ valTrans hγ x → 0 ≤ valTrans hγ y → 0 ≤ valTrans hγ (x * y) := by
      intro γ hγ hx0 hy0
      unfold valTrans at hx0 hy0 ⊢
      rw [map_mul]
      by_cases h1 : evalTrans hγ x = 0
      · simp [h1]
      by_cases h2 : evalTrans hγ y = 0
      · simp [h2]
      rw [Padic.valuation_mul h1 h2]
      omega
    exact ⟨hmul (hα p) (hx.2 p).1 (hy.2 p).1, hmul (hβ p) (hx.2 p).2 (hy.2 p).2⟩
  one_mem' := by
    refine ⟨(Bring F).one_mem, fun p _ => ?_⟩
    simp [valTrans]
  add_mem' := by
    intro x y hx hy
    refine ⟨(Bring F).add_mem hx.1 hy.1, fun p _ => ?_⟩
    have hadd : ∀ {γ : ℚ_[p]} (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0),
        0 ≤ valTrans hγ x → 0 ≤ valTrans hγ y → 0 ≤ valTrans hγ (x + y) := by
      intro γ hγ hx0 hy0
      unfold valTrans at hx0 hy0 ⊢
      rw [map_add]
      by_cases h0 : evalTrans hγ x + evalTrans hγ y = 0
      · simp [h0]
      exact le_trans (le_min hx0 hy0) (Padic.le_valuation_add h0)
    exact ⟨hadd (hα p) (hx.2 p).1 (hy.2 p).1, hadd (hβ p) (hx.2 p).2 (hy.2 p).2⟩
  zero_mem' := by
    refine ⟨(Bring F).zero_mem, fun p _ => ?_⟩
    simp [valTrans]
  neg_mem' := by
    intro x hx
    refine ⟨(Bring F).neg_mem hx.1, fun p _ => ?_⟩
    simp only [valTrans, map_neg, ← Padic.norm_le_one_iff_val_nonneg, norm_neg]
    simpa only [valTrans, ← Padic.norm_le_one_iff_val_nonneg] using hx.2 p
noncomputable def AsRing (p : ℕ) [Fact p.Prime] (s : ℕ) : Subring (RatFunc ℚ_[p]) :=
  Subring.closure
    (Set.range (fun z : ℤ_[p] => RatFunc.C (z : ℚ_[p])) ∪
      {(p : RatFunc ℚ_[p]) ^ s * RatFunc.X})
noncomputable def gPoly (p : ℕ) [Fact p.Prime] (s : ℕ) (αp βp : ℚ_[p]) : RatFunc ℚ_[p] :=
  ((p : RatFunc ℚ_[p]) ^ s * RatFunc.X - RatFunc.C ((p : ℚ_[p]) ^ s * αp)) *
    ((p : RatFunc ℚ_[p]) ^ s * RatFunc.X - RatFunc.C ((p : ℚ_[p]) ^ s * βp))
structure RealizationData where
  F : ℕ → Polynomial ℚ
  K : ℕ → ℕ
  α : ∀ (p : ℕ) [Fact p.Prime], ℤ_[p]
  β : ∀ (p : ℕ) [Fact p.Prime], ℤ_[p]
  F_monic : ∀ i, (F i).Monic
  F_irred : ∀ i, Irreducible (F i)
  F_deg_ge : ∀ i, 5 ≤ (F i).natDegree
  F_deg_strictMono : StrictMono (fun i => (F i).natDegree)
  F_eval_zero_ne : ∀ i, (F i).eval 0 ≠ 0
  α_trans : ∀ (p : ℕ) [Fact p.Prime], ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval (α p : ℚ_[p]) P ≠ 0
  β_trans : ∀ (p : ℕ) [Fact p.Prime], ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval (β p : ℚ_[p]) P ≠ 0
  α_val : ∀ (p : ℕ) [Fact p.Prime], ((α p : ℚ_[p])).valuation = if p = 2 then 2 else 1
  β_val : ∀ (p : ℕ) [Fact p.Prime], ((β p : ℚ_[p])).valuation = 0
  H_exp_pos : ∀ i (wp : WParam i) (h : Fin i),
    1 ≤ (wp.a : ℤ) * (K i : ℤ) - uExponents K i wp.k h
  H_deg_lt : ∀ i (wp : WParam i),
    (Hpoly F K i wp).natDegree < wp.a * (F i).natDegree
  b_val_α : ∀ n j,
    valTrans (α_trans (nthPrime j)) (bFunc F K n) = if j = 2 * n then 3 else 0
  b_val_β : ∀ n (p : ℕ) [Fact p.Prime],
    valTrans (β_trans p) (bFunc F K n) = 0
  q_val_α : ∀ n j,
    valTrans (α_trans (nthPrime j)) (qFunc F K n) =
      if j = 2 * n then 2 else if j = 2 * n + 1 then 1 else if j = 2 * n + 2 then 2 else 0
  q_val_β : ∀ n (p : ℕ) [Fact p.Prime],
    valTrans (β_trans p) (qFunc F K n) = 0
  val_eventually : ∀ f : RatFunc ℚ, f ≠ 0 → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
    valTrans (α_trans p) f = ordPoly Polynomial.X f ∧ valTrans (β_trans p) f = 0
  a_congr : ∀ m : ℕ, 2 ≤ m → ∃ N : ℕ, ∀ n ≥ N,
    (aFunc F K n - 1) / (m : RatFunc ℚ) ∈ Dring F α β α_trans β_trans
  sep_retained : ∀ (lam mu : AlgebraicClosure ℚ),
    (∀ j, Polynomial.aeval lam (F j) ≠ 0) →
    (∀ j, Polynomial.aeval mu (F j) ≠ 0) →
    lam ≠ mu →
    ∃ N : ℕ, ∀ i ≥ N, ∀ wp : WParam i,
      Polynomial.aeval lam (F i ^ wp.a) * Polynomial.aeval mu (Hpoly F K i wp) ≠
        Polynomial.aeval mu (F i ^ wp.a) * Polynomial.aeval lam (Hpoly F K i wp)
  deriv_retained : ∀ (lam : AlgebraicClosure ℚ),
    (∀ j, Polynomial.aeval lam (F j) ≠ 0) →
    ∃ N : ℕ, ∀ i ≥ N, ∀ wp : WParam i,
      polyDerivNum lam
        ((F i ^ wp.a).map (algebraMap ℚ (AlgebraicClosure ℚ)))
        ((Hpoly F K i wp).map (algebraMap ℚ (AlgebraicClosure ℚ))) ≠ 0
  deriv_padic_α : ∀ (p : ℕ) [Fact p.Prime] (M : ℤ),
    ∃ N : ℕ, ∀ i ≥ N, ∀ wp : WParam i,
      let P := (F i ^ wp.a).map (algebraMap ℚ ℚ_[p])
      let Q := (Hpoly F K i wp).map (algebraMap ℚ ℚ_[p])
      polyDerivVal (α p : ℚ_[p]) P Q ≠ 0 ∧ (polyDerivVal (α p : ℚ_[p]) P Q).valuation ≤ M
  deriv_padic_β : ∀ (p : ℕ) [Fact p.Prime] (M : ℤ),
    ∃ N : ℕ, ∀ i ≥ N, ∀ wp : WParam i,
      let P := (F i ^ wp.a).map (algebraMap ℚ ℚ_[p])
      let Q := (Hpoly F K i wp).map (algebraMap ℚ ℚ_[p])
      polyDerivVal (β p : ℚ_[p]) P Q ≠ 0 ∧ (polyDerivVal (β p : ℚ_[p]) P Q).valuation ≤ M
  div_est : ∀ (p : ℕ) [Fact p.Prime] (s : ℕ),
    ∃ N : ℕ, ∀ i ≥ N, ∀ wp : WParam i,
      ∃ u v : RatFunc ℚ_[p], u ∈ AsRing p s ∧ v ∈ AsRing p s ∧
        (gPoly p s (α p : ℚ_[p]) (β p : ℚ_[p])) ^ wp.a / (p : RatFunc ℚ_[p]) ^ (i + 1) =
          u + v * ratFuncMap ℚ_[p] (wFunc F K i wp)
noncomputable abbrev RealizationData.B (r : RealizationData) : Subring (RatFunc ℚ) :=
  Bring r.F
noncomputable abbrev RealizationData.D (r : RealizationData) : Subring (RatFunc ℚ) :=
  Dring r.F r.α r.β r.α_trans r.β_trans
lemma wFunc_eq_div_Hpoly (r : RealizationData) (i : ℕ) (wp : WParam i) :
    wFunc r.F r.K i wp =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (r.F i ^ wp.a) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Hpoly r.F r.K i wp) := by
  have hFne : ∀ j, algebraMap (Polynomial ℚ) (RatFunc ℚ) (r.F j) ≠ 0 := by
    intro j
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ))]
    exact (r.F_monic j).ne_zero
  have hprod : ∀ m (k : Fin m → ℤ),
      (∏ h : Fin m, (Ufunc r.F r.K h.1) ^ (k h)) =
        ∏ h : Fin m, (algebraMap (Polynomial ℚ) (RatFunc ℚ) (r.F h.1)) ^ (uExponents r.K m k h) := by
    intro m
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (fun h => k h.castSucc)]
      have hUm : Ufunc r.F r.K m =
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (r.F m) /
            (∏ h : Fin m, algebraMap (Polynomial ℚ) (RatFunc ℚ) (r.F h.1)) ^ (r.K m) := by
        simp [Ufunc, Bpoly, map_pow, map_prod, ← Fin.prod_univ_eq_prod_range]
      rw [hUm, div_zpow, ← zpow_natCast, ← zpow_mul, ← Finset.prod_zpow]
      rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
      have hinv : (∏ x : Fin m, (algebraMap (Polynomial ℚ) (RatFunc ℚ) (r.F x.1) ^ ((r.K m : ℤ) * k (Fin.last m)))⁻¹) =
          ∏ x : Fin m, algebraMap (Polynomial ℚ) (RatFunc ℚ) (r.F x.1) ^ (-((r.K m : ℤ) * k (Fin.last m))) := by
        refine Finset.prod_congr rfl fun x _ => (zpow_neg _ _).symm
      rw [hinv, ← mul_assoc, mul_right_comm, ← Finset.prod_mul_distrib]
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun x _ => ?_
        rw [← zpow_add₀ (hFne x.1)]
        congr 1
        simp only [uExponents, Fin.val_castSucc, x.2, ↓reduceDIte, Fin.eta, Fin.last, sub_eq_add_neg]
      · simp [uExponents, Fin.last]
  unfold wFunc
  rw [hprod i wp.k]
  have hUi : Ufunc r.F r.K i =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (r.F i) /
        (∏ h : Fin i, algebraMap (Polynomial ℚ) (RatFunc ℚ) (r.F h.1)) ^ (r.K i) := by
    simp [Ufunc, Bpoly, map_pow, map_prod, ← Fin.prod_univ_eq_prod_range]
  rw [hUi, div_pow, ← pow_mul, ← Finset.prod_pow, div_mul_eq_mul_div, ← map_pow]
  rw [eq_div_iff (by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ))]
    unfold Hpoly
    exact Finset.prod_ne_zero_iff.mpr fun h _ => pow_ne_zero _ (r.F_monic h.1).ne_zero)]
  rw [div_mul_eq_mul_div, div_eq_iff (Finset.prod_ne_zero_iff.mpr fun h _ => pow_ne_zero _ (hFne h.1))]
  rw [mul_assoc]
  congr 1
  simp only [Hpoly, map_prod, map_pow]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun h _ => ?_
  have hpos := r.H_exp_pos i wp h
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hFne h.1)]
  congr 1
  have hcomm : ((r.K i * wp.a : ℕ) : ℤ) = (wp.a : ℤ) * (r.K i : ℤ) := by push_cast; ring
  rw [hcomm]
  omega
end OMA.P_arxiv_2611_31549

namespace OMA.P_arxiv_2611_31549
namespace B
open Polynomial RatFunc
lemma padic_norm_lt_of_val_gt {p : ℕ} [Fact p.Prime] {x y : ℚ_[p]}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : x.valuation < y.valuation) :
    ‖y‖ < ‖x‖ := by
  rw [Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hy]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact zpow_lt_zpow_right₀ hp1 (by omega)
lemma padic_val_neg {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) : (-x).valuation = x.valuation := by
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    have hnorm : ‖-x‖ = ‖x‖ := norm_neg x
    rw [Padic.norm_eq_zpow_neg_valuation hnx, Padic.norm_eq_zpow_neg_valuation hx] at hnorm
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have heq := zpow_right_injective₀ (by positivity) hp1.ne' hnorm
    omega
lemma padic_val_add_eq_left {p : ℕ} [Fact p.Prime] {x y : ℚ_[p]}
    (hx : x ≠ 0) (h : y = 0 ∨ x.valuation < y.valuation) :
    x + y ≠ 0 ∧ (x + y).valuation = x.valuation := by
  by_cases hy : y = 0
  · subst hy; simp [hx]
  · have hlt : x.valuation < y.valuation := h.resolve_left hy
    have hxy : x + y ≠ 0 := by
      intro h0
      have hyx : y = -x := eq_neg_of_add_eq_zero_right h0
      have hnorm : ‖y‖ = ‖x‖ := by rw [hyx, norm_neg]
      exact (ne_of_lt (padic_norm_lt_of_val_gt hx hy hlt)) hnorm
    refine ⟨hxy, ?_⟩
    have h1 : x.valuation ≤ (x + y).valuation := by
      simpa [min_eq_left hlt.le] using Padic.le_valuation_add hxy
    have h2 : (x + y).valuation ≤ x.valuation := by
      by_contra hgt
      push Not at hgt
      have hmin : min (x + y).valuation (-y).valuation ≤ ((x + y) + (-y)).valuation := by
        apply Padic.le_valuation_add
        simpa using hx
      rw [padic_val_neg, add_neg_cancel_right] at hmin
      omega
    omega
lemma padic_val_inv {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) : x⁻¹.valuation = -x.valuation := by
  by_cases hx : x = 0
  · simp [hx]
  · have hix : x⁻¹ ≠ 0 := inv_ne_zero hx
    have hmul := Padic.valuation_mul hx hix
    rw [mul_inv_cancel₀ hx, Padic.valuation_one] at hmul
    omega
lemma padic_val_div {p : ℕ} [Fact p.Prime] {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x / y).valuation = x.valuation - y.valuation := by
  rw [div_eq_mul_inv, Padic.valuation_mul hx (inv_ne_zero hy), padic_val_inv, sub_eq_add_neg]
lemma padic_val_pow {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (x ^ n).valuation = (n : ℤ) * x.valuation := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Padic.valuation_mul (pow_ne_zero n hx) hx, ih]
    push_cast; ring
lemma padic_val_p_pow {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ((p : ℚ_[p]) ^ n).valuation = (n : ℤ) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [padic_val_pow hp0, Padic.valuation_p, mul_one]
lemma padic_val_natCast_of_not_dvd {p : ℕ} [Fact p.Prime] {a : ℕ} (ha : ¬ (p ∣ a)) :
    (a : ℚ_[p]).valuation = 0 := by
  have hq := Padic.valuation_ratCast (p := p) (a : ℚ)
  rw [Rat.cast_natCast, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd ha] at hq
  simpa using hq
lemma padic_val_intCast_of_not_dvd {p : ℕ} [Fact p.Prime] {a : ℤ} (ha : ¬ ((p : ℤ) ∣ a)) :
    (a : ℚ_[p]).valuation = 0 := by
  have ha' : ¬ (p ∣ a.natAbs) := fun h => ha (Int.natCast_dvd.mpr h)
  have h := padic_val_natCast_of_not_dvd (p := p) ha'
  rcases Int.natAbs_eq a with heq | heq
  · rw [heq]; simpa using h
  · rw [heq, Int.cast_neg, padic_val_neg]; simpa using h
lemma padic_val_intCast_nonneg {p : ℕ} [Fact p.Prime] (a : ℤ) :
    0 ≤ (a : ℚ_[p]).valuation := by
  rw [← Padic.norm_le_one_iff_val_nonneg]
  exact PadicInt.norm_le_one (a : ℤ_[p])
lemma padic_val_sum_ge {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ_[p])
    (m : ℤ) (hf : ∀ i ∈ s, f i = 0 ∨ m ≤ (f i).valuation) :
    ∑ i ∈ s, f i = 0 ∨ m ≤ (∑ i ∈ s, f i).valuation := by
  classical
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    by_cases hsum : f a + ∑ i ∈ s, f i = 0
    · left; exact hsum
    · right
      rcases h1 with hfa | hfa
      · rw [hfa, zero_add] at hsum ⊢; exact h2.resolve_left hsum
      · rcases h2 with hs | hs
        · rw [hs, add_zero]; exact hfa
        · exact le_trans (le_min hfa hs) (Padic.le_valuation_add hsum)
lemma padic_mem_padicInt_of_val_nonneg {p : ℕ} [Fact p.Prime] {x : ℚ_[p]}
    (hx : 0 ≤ x.valuation) : ∃ z : ℤ_[p], (z : ℚ_[p]) = x :=
  ⟨⟨x, (Padic.norm_le_one_iff_val_nonneg x).mpr hx⟩, rfl⟩
lemma countable_poly_rat : Countable (Polynomial ℚ) := by
  let enc : Polynomial ℚ → List ℚ := fun P => List.ofFn (fun j : Fin (P.natDegree + 1) => P.coeff j.1)
  have henc : Function.Injective enc := by
    intro P Q hPQ
    have hlen : P.natDegree + 1 = Q.natDegree + 1 := by
      have := congrArg List.length hPQ
      simpa [enc] using this
    have hdeg : P.natDegree = Q.natDegree := Nat.succ.inj hlen
    ext j
    by_cases hj : j < P.natDegree + 1
    · have hj' : j < Q.natDegree + 1 := hdeg ▸ hj
      have hget := congrArg (fun l : List ℚ => l[j]?) hPQ
      simp only [enc, List.getElem?_ofFn, hj, hj', ↓reduceDIte, Option.some.injEq] at hget
      exact hget
    · have h1 : P.natDegree < j := by omega
      have h2 : Q.natDegree < j := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, Polynomial.coeff_eq_zero_of_natDegree_lt h2]
  exact Function.Injective.countable henc
noncomputable def binTerm (p : ℕ) [Fact p.Prime] (f : ℕ → Bool) (j : ℕ) : ℤ_[p] :=
  (if f j then (1 : ℤ_[p]) else 0) * (p : ℤ_[p]) ^ j
lemma binTerm_summable (p : ℕ) [Fact p.Prime] (f : ℕ → Bool) :
    Summable (binTerm p f) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlt : ((p : ℝ)⁻¹) < 1 := inv_lt_one_of_one_lt₀ hp1
  have hgeom : Summable (fun j : ℕ => ((p : ℝ)⁻¹) ^ j) :=
    summable_geometric_of_lt_one (by positivity) hlt
  refine Summable.of_norm_bounded hgeom fun j => ?_
  unfold binTerm
  rw [norm_mul, norm_pow]
  have hnp : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := by
    change ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹
    rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero),
      Padic.valuation_p, zpow_neg_one]
  rw [hnp]
  by_cases hfj : f j = true
  · simp [hfj]
  · simp [hfj]
noncomputable def binLim (p : ℕ) [Fact p.Prime] (f : ℕ → Bool) : ℤ_[p] :=
  ∑' j : ℕ, binTerm p f j
lemma binLim_sub_partial_dvd (p : ℕ) [Fact p.Prime] (f : ℕ → Bool) (n : ℕ) :
    ((p : ℤ_[p]) ^ n) ∣ (binLim p f - ∑ j ∈ Finset.range n, binTerm p f j) := by
  have hsum := (binTerm_summable p f).sum_add_tsum_nat_add n
  have hsub : binLim p f - ∑ j ∈ Finset.range n, binTerm p f j =
      ∑' j : ℕ, binTerm p f (j + n) := by
    unfold binLim
    rw [← hsum, add_sub_cancel_left]
  rw [hsub]
  have hterm : (fun j : ℕ => binTerm p f (j + n)) =
      fun j : ℕ => (p : ℤ_[p]) ^ n * binTerm p (fun k => f (k + n)) j := by
    ext j
    unfold binTerm
    rw [pow_add]
    ring
  rw [hterm]
  have hmul : (∑' j : ℕ, (p : ℤ_[p]) ^ n * binTerm p (fun k => f (k + n)) j) =
      (p : ℤ_[p]) ^ n * ∑' j : ℕ, binTerm p (fun k => f (k + n)) j :=
    ((binTerm_summable p (fun k => f (k + n))).hasSum.mul_left ((p : ℤ_[p]) ^ n)).tsum_eq
  rw [hmul]
  exact dvd_mul_right _ _
lemma binLim_injective (p : ℕ) [Fact p.Prime] : Function.Injective (binLim p) := by
  intro f g hfg
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hpre : ∑ j ∈ Finset.range n, binTerm p f j = ∑ j ∈ Finset.range n, binTerm p g j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [binTerm, ih j (Finset.mem_range.mp hj)]
    have hf := binLim_sub_partial_dvd p f (n + 1)
    have hg := binLim_sub_partial_dvd p g (n + 1)
    have hdiff : ((p : ℤ_[p]) ^ (n + 1)) ∣
        ((binLim p g - ∑ j ∈ Finset.range (n + 1), binTerm p g j) -
         (binLim p f - ∑ j ∈ Finset.range (n + 1), binTerm p f j)) := dvd_sub hg hf
    have heq : (binLim p g - ∑ j ∈ Finset.range (n + 1), binTerm p g j) -
        (binLim p f - ∑ j ∈ Finset.range (n + 1), binTerm p f j) =
        ((if f n then (1 : ℤ_[p]) else 0) - (if g n then (1 : ℤ_[p]) else 0)) * (p : ℤ_[p]) ^ n := by
      rw [hfg, Finset.sum_range_succ, Finset.sum_range_succ, hpre]
      unfold binTerm
      ring
    rw [heq, pow_succ] at hdiff
    have hp0 : (p : ℤ_[p]) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have hp_dvd : (p : ℤ_[p]) ∣ ((if f n then (1 : ℤ_[p]) else 0) - (if g n then (1 : ℤ_[p]) else 0)) := by
      obtain ⟨q, hq⟩ := hdiff
      refine ⟨q, ?_⟩
      apply mul_right_cancel₀ hp0
      calc ((if f n then (1 : ℤ_[p]) else 0) - (if g n then (1 : ℤ_[p]) else 0)) * (p : ℤ_[p]) ^ n
          = (p : ℤ_[p]) ^ n * (p : ℤ_[p]) * q := hq
        _ = (p : ℤ_[p]) * q * (p : ℤ_[p]) ^ n := by ring
    by_contra hne
    have hnotu : ¬ ((p : ℤ_[p]) ∣ 1) := by
      rintro ⟨q, hq⟩
      have h1 : ‖(1 : ℤ_[p])‖ = 1 := norm_one
      rw [hq, norm_mul] at h1
      have hnp : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := by
        change ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹
        rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero),
          Padic.valuation_p, zpow_neg_one]
      have hq1 : ‖q‖ ≤ 1 := PadicInt.norm_le_one q
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
      have hpinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
      rw [hnp] at h1
      have hpos : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
      nlinarith
    cases hfn : f n <;> cases hgn : g n
    · exact hne (hfn.trans hgn.symm)
    · rw [hfn, hgn] at hp_dvd
      simp only [Bool.false_eq_true, ↓reduceIte, zero_sub] at hp_dvd
      exact hnotu (dvd_neg.mp hp_dvd)
    · rw [hfn, hgn] at hp_dvd
      simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hp_dvd
      exact hnotu hp_dvd
    · exact hne (hfn.trans hgn.symm)
lemma exists_transcendental_padic (p : ℕ) [Fact p.Prime] (w : ℤ) (k : ℕ) :
    ∃ z : ℤ_[p],
      (∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval (z : ℚ_[p]) P ≠ 0) ∧
      ∃ t : ℤ_[p], z = (w : ℤ_[p]) + (p : ℤ_[p]) ^ k * t := by
  classical
  have : Countable (Polynomial ℚ) := countable_poly_rat
  let S : Set ℤ_[p] := {z | ∃ P : Polynomial ℚ, P ≠ 0 ∧ Polynomial.aeval (z : ℚ_[p]) P = 0}
  have hS_count : S.Countable := by
    have hsub : S ⊆ ⋃ P : {P : Polynomial ℚ // P ≠ 0},
        {z : ℤ_[p] | Polynomial.aeval (z : ℚ_[p]) P.1 = 0} := by
      rintro z ⟨P, hP, hz⟩
      exact Set.mem_iUnion.mpr ⟨⟨P, hP⟩, hz⟩
    refine Set.Countable.mono hsub (Set.countable_iUnion fun P => ?_)
    have hfin : {x : ℚ_[p] | Polynomial.aeval x P.1 = 0}.Finite := by
      have hmap : P.1.map (algebraMap ℚ ℚ_[p]) ≠ 0 := by
        intro h0
        exact P.2 (Polynomial.map_injective (algebraMap ℚ ℚ_[p]) (algebraMap ℚ ℚ_[p]).injective
          (by simpa using h0))
      have hset : {x : ℚ_[p] | Polynomial.aeval x P.1 = 0} =
          ((P.1.map (algebraMap ℚ ℚ_[p])).roots.toFinset : Set ℚ_[p]) := by
        ext x
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap,
          Polynomial.IsRoot.def]
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      rw [hset]
      exact Finset.finite_toSet _
    exact (hfin.preimage (Subtype.val_injective.injOn)).countable
  let φ : (ℕ → Bool) → ℤ_[p] := fun f => (w : ℤ_[p]) + (p : ℤ_[p]) ^ k * binLim p f
  have hφ_inj : Function.Injective φ := by
    intro f g hfg
    have h1 : (p : ℤ_[p]) ^ k * binLim p f = (p : ℤ_[p]) ^ k * binLim p g :=
      add_left_cancel hfg
    have hpk : (p : ℤ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    exact binLim_injective p (mul_left_cancel₀ hpk h1)
  have hnot_all : ¬ ∀ f : ℕ → Bool, φ f ∈ S := by
    intro hall
    have hcount : Countable (ℕ → Bool) := by
      have hpre : (φ ⁻¹' S).Countable := hS_count.preimage hφ_inj
      have huniv : φ ⁻¹' S = Set.univ := Set.eq_univ_iff_forall.mpr hall
      rw [huniv] at hpre
      exact Set.countable_univ_iff.mp hpre
    obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n, hn⟩ := hg (fun m => !(g m m))
    have hnn := congrFun hn n
    cases h : g n n <;> simp [h] at hnn
  push Not at hnot_all
  obtain ⟨f, hf⟩ := hnot_all
  refine ⟨φ f, ?_, binLim p f, rfl⟩
  intro P hP h0
  exact hf ⟨P, hP, h0⟩
lemma exists_alpha (p : ℕ) [Fact p.Prime] :
    ∃ z : ℤ_[p],
      (∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval (z : ℚ_[p]) P ≠ 0) ∧
      ((z : ℚ_[p])).valuation = if p = 2 then 2 else 1 := by
  let v : ℕ := if p = 2 then 2 else 1
  obtain ⟨z, htrans, t, hz⟩ := exists_transcendental_padic p ((p : ℤ) ^ v) (v + 1)
  refine ⟨z, htrans, ?_⟩
  have hz' : (z : ℚ_[p]) = (p : ℚ_[p]) ^ v + (p : ℚ_[p]) ^ (v + 1) * (t : ℚ_[p]) := by
    have h := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hz
    simpa using h
  rw [hz']
  have hpv : (p : ℚ_[p]) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hadd := padic_val_add_eq_left (p := p) hpv (y := (p : ℚ_[p]) ^ (v + 1) * (t : ℚ_[p])) (by
    by_cases ht : (t : ℚ_[p]) = 0
    · left; simp [ht]
    · right
      have hpv1 : (p : ℚ_[p]) ^ (v + 1) ≠ 0 :=
        pow_ne_zero (v + 1) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      rw [padic_val_p_pow, Padic.valuation_mul hpv1 ht, padic_val_p_pow]
      have ht0 : 0 ≤ (t : ℚ_[p]).valuation :=
        (Padic.norm_le_one_iff_val_nonneg _).mp (PadicInt.norm_le_one t)
      omega)
  rw [hadd.2, padic_val_p_pow]
  by_cases hp2 : p = 2 <;> simp [v, hp2]
lemma exists_beta (p : ℕ) [Fact p.Prime] (w : ℕ) (hw : ¬ (p ∣ w)) :
    ∃ z : ℤ_[p],
      (∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval (z : ℚ_[p]) P ≠ 0) ∧
      ((z : ℚ_[p])).valuation = 0 ∧
      ∃ t : ℤ_[p], z = (w : ℤ_[p]) + (p : ℤ_[p]) * t := by
  obtain ⟨z, htrans, t, hz⟩ := exists_transcendental_padic p (w : ℤ) 1
  refine ⟨z, htrans, ?_, t, by simpa using hz⟩
  have hz' : (z : ℚ_[p]) = (w : ℚ_[p]) + (p : ℚ_[p]) * (t : ℚ_[p]) := by
    have h := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hz
    simpa using h
  rw [hz']
  have hw0 : (w : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hw (h ▸ dvd_zero p))
  have hvw : (w : ℚ_[p]).valuation = 0 := padic_val_natCast_of_not_dvd hw
  have hadd := padic_val_add_eq_left (p := p) hw0 (y := (p : ℚ_[p]) * (t : ℚ_[p])) (by
    by_cases ht : (t : ℚ_[p]) = 0
    · left; simp [ht]
    · right
      have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      rw [hvw, Padic.valuation_mul hp0 ht, Padic.valuation_p]
      have ht0 : 0 ≤ (t : ℚ_[p]).valuation :=
        (Padic.norm_le_one_iff_val_nonneg _).mp (PadicInt.norm_le_one t)
      omega)
  rw [hadd.2, hvw]
lemma countable_algClosure : Countable (AlgebraicClosure ℚ) := by
  classical
  have : Countable (Polynomial ℚ) := countable_poly_rat
  have huniv : (Set.univ : Set (AlgebraicClosure ℚ)).Countable := by
    have hsub : (Set.univ : Set (AlgebraicClosure ℚ)) ⊆
        ⋃ P : {P : Polynomial ℚ // P ≠ 0},
          {x : AlgebraicClosure ℚ | Polynomial.aeval x P.1 = 0} := by
      intro x _
      obtain ⟨P, hP, hx⟩ := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x
      exact Set.mem_iUnion.mpr ⟨⟨P, hP⟩, hx⟩
    refine Set.Countable.mono hsub (Set.countable_iUnion fun P => ?_)
    have hmap : P.1.map (algebraMap ℚ (AlgebraicClosure ℚ)) ≠ 0 := by
      intro h0
      exact P.2 (Polynomial.map_injective (algebraMap ℚ (AlgebraicClosure ℚ))
        (algebraMap ℚ (AlgebraicClosure ℚ)).injective (by simpa using h0))
    have hset : {x : AlgebraicClosure ℚ | Polynomial.aeval x P.1 = 0} =
        ((P.1.map (algebraMap ℚ (AlgebraicClosure ℚ))).roots.toFinset : Set (AlgebraicClosure ℚ)) := by
      ext x
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmap,
        Polynomial.IsRoot.def]
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rw [hset]
    exact (Finset.finite_toSet _).countable
  exact Set.countable_univ_iff.mp huniv
lemma exists_enum_algClosure :
    ∃ enum : ℕ → AlgebraicClosure ℚ, Function.Surjective enum := by
  have : Countable (AlgebraicClosure ℚ) := countable_algClosure
  exact exists_surjective_nat (AlgebraicClosure ℚ)
lemma two_mul_lt_two_pow {u : ℕ} (hu : 4 ≤ u) : 2 * u < 2 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega
lemma exists_pow_lt_two_pow (C d : ℕ) : ∃ U : ℕ, ∀ u ≥ U, C * (2 * u) ^ d < 2 ^ u := by
  have hlim : Filter.Tendsto (fun u : ℕ => ((C : ℝ) * (2 * (u : ℝ)) ^ d) / (2 : ℝ) ^ u)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun u : ℕ => ((u : ℝ) ^ d) / (2 : ℝ) ^ u) Filter.atTop (nhds 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt d (r := (2 : ℝ)) (by norm_num)
    have hconst : Filter.Tendsto (fun u : ℕ => ((C : ℝ) * (2 : ℝ) ^ d) * (((u : ℝ) ^ d) / (2 : ℝ) ^ u))
        Filter.atTop (nhds (((C : ℝ) * (2 : ℝ) ^ d) * 0)) := h1.const_mul _
    rw [mul_zero] at hconst
    refine hconst.congr fun u => ?_
    rw [mul_pow]; ring
  obtain ⟨U, hU⟩ := (Metric.tendsto_atTop.mp hlim) 1 one_pos
  refine ⟨U, fun u hu => ?_⟩
  have hspec := hU u hu
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hspec
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
  rw [div_lt_one h2pos] at hspec
  exact_mod_cast hspec
lemma eval_int_poly_bound (V : Polynomial ℤ) (w : ℕ) (hw : 1 ≤ w) :
    |V.eval (w : ℤ)| ≤ (∑ j ∈ Finset.range (V.natDegree + 1), (V.coeff j).natAbs : ℕ) * (w : ℤ) ^ V.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  calc |∑ j ∈ Finset.range (V.natDegree + 1), V.coeff j * (w : ℤ) ^ j|
      ≤ ∑ j ∈ Finset.range (V.natDegree + 1), |V.coeff j * (w : ℤ) ^ j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (V.natDegree + 1), ((V.coeff j).natAbs : ℤ) * (w : ℤ) ^ V.natDegree := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [abs_mul, abs_pow, Int.abs_eq_natAbs, abs_of_nonneg (Nat.cast_nonneg w)]
        have hjle : j ≤ V.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpow : (w : ℤ) ^ j ≤ (w : ℤ) ^ V.natDegree :=
          pow_le_pow_right₀ (by exact_mod_cast hw) hjle
        exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ = (∑ j ∈ Finset.range (V.natDegree + 1), (V.coeff j).natAbs : ℕ) * (w : ℤ) ^ V.natDegree := by
        rw [← Finset.sum_mul]; push_cast; rfl
lemma eval_int_poly_padic_congr {p : ℕ} [Fact p.Prime] (V : Polynomial ℤ)
    (z : ℤ_[p]) (w : ℤ) (t : ℤ_[p]) (hz : z = (w : ℤ_[p]) + (p : ℤ_[p]) * t) :
    ∃ u : ℤ_[p], Polynomial.aeval (z : ℚ_[p]) (V.map (Int.castRingHom ℚ)) =
      ((V.eval w : ℤ) : ℚ_[p]) + (p : ℚ_[p]) * (u : ℚ_[p]) := by
  have h1 : Polynomial.aeval (z : ℚ_[p]) (V.map (Int.castRingHom ℚ)) =
      ((Polynomial.aeval z V : ℤ_[p]) : ℚ_[p]) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    simp [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  rw [h1]
  have hdvd : (p : ℤ_[p]) ∣ (Polynomial.aeval z V - ((V.eval w : ℤ) : ℤ_[p])) := by
    have hcomp : Polynomial.aeval z V - ((V.eval w : ℤ) : ℤ_[p]) =
        (V.map (Int.castRingHom ℤ_[p])).eval ((w : ℤ_[p]) + (p : ℤ_[p]) * t) -
        (V.map (Int.castRingHom ℤ_[p])).eval (w : ℤ_[p]) := by
      rw [hz]
      congr 1
      · rw [Polynomial.eval_map]; rfl
      · rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
        push_cast; rfl
    rw [hcomp]
    have hsub : ((w : ℤ_[p]) + (p : ℤ_[p]) * t) - (w : ℤ_[p]) = (p : ℤ_[p]) * t := by ring
    have hd := Polynomial.sub_dvd_eval_sub ((w : ℤ_[p]) + (p : ℤ_[p]) * t) (w : ℤ_[p])
      (V.map (Int.castRingHom ℤ_[p]))
    rw [hsub] at hd
    exact dvd_trans (dvd_mul_right _ _) hd
  obtain ⟨u, hu⟩ := hdvd
  refine ⟨u, ?_⟩
  have hu' := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) hu
  simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_natCast] at hu'
  have hcast : (((V.eval w : ℤ) : ℤ_[p]) : ℚ_[p]) = ((V.eval w : ℤ) : ℚ_[p]) := by simp
  rw [hcast] at hu'
  exact (eq_add_of_sub_eq hu').trans (add_comm _ _)
lemma guard_val_eventually_zero
    (β : ∀ (p : ℕ) [Fact p.Prime], ℤ_[p])
    (hβ_trans : ∀ (p : ℕ) [Fact p.Prime], ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval (β p : ℚ_[p]) P ≠ 0)
    (hβ_w : ∃ M0 : ℕ, ∀ (p : ℕ) [Fact p.Prime], M0 < p →
      ∃ w : ℕ, Nat.log 2 p ≤ w ∧ w ≤ 2 * Nat.log 2 p ∧
        ∃ t : ℤ_[p], β p = (w : ℤ_[p]) + (p : ℤ_[p]) * t)
    (f : RatFunc ℚ) (hf : f ≠ 0) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → valTrans (hβ_trans p) f = 0 := by
  have clear_den : ∀ P : Polynomial ℚ, P ≠ 0 →
      ∃ (d : ℕ) (V : Polynomial ℤ), 0 < d ∧ V ≠ 0 ∧
        (d : ℚ) • P = V.map (Int.castRingHom ℚ) := by
    intro P hP
    let d : ℕ := ∏ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).den
    have hd : 0 < d := Finset.prod_pos fun j _ => (P.coeff j).pos
    let V : Polynomial ℤ := ∑ j ∈ Finset.range (P.natDegree + 1),
      Polynomial.monomial j (((d : ℚ) * P.coeff j).num)
    have hmap : (d : ℚ) • P = V.map (Int.castRingHom ℚ) := by
      ext j
      simp only [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_map, Int.coe_castRingHom]
      by_cases hj : j ∈ Finset.range (P.natDegree + 1)
      · have hcoeff : V.coeff j = ((d : ℚ) * P.coeff j).num := by
          simp [V, Polynomial.coeff_monomial, hj]
        rw [hcoeff]
        have hdvd : (P.coeff j).den ∣ d := Finset.dvd_prod_of_mem _ hj
        obtain ⟨q, hq⟩ := hdvd
        have heq : (d : ℚ) * P.coeff j = (((q : ℤ) * (P.coeff j).num : ℤ) : ℚ) := by
          rw [hq, Nat.cast_mul, mul_comm ((P.coeff j).den : ℚ), mul_assoc,
            mul_comm ((P.coeff j).den : ℚ), Rat.mul_den_eq_num]
          push_cast; ring
        have hnum : ((d : ℚ) * P.coeff j).num = (q : ℤ) * (P.coeff j).num := by
          rw [heq]; exact Rat.num_intCast _
        rw [hnum, heq]
      · have hgt : P.natDegree < j := by
          simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
        have hP0 : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
        have hV0 : V.coeff j = 0 := by
          simp [V, Polynomial.coeff_monomial, hj]
        rw [hP0, hV0]; simp
    have hV0 : V ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hmap
      have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      exact hP ((smul_eq_zero.mp hmap).resolve_left hd0)
    exact ⟨d, V, hd, hV0, hmap⟩
  obtain ⟨d1, V, hd1, hV0, hVeq⟩ := clear_den f.num (RatFunc.num_ne_zero hf)
  obtain ⟨d2, W, hd2, hW0, hWeq⟩ := clear_den f.denom (RatFunc.denom_ne_zero f)
  have hev_poly : ∀ U : Polynomial ℤ, U ≠ 0 →
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
        (Polynomial.aeval (β p : ℚ_[p]) (U.map (Int.castRingHom ℚ))).valuation = 0 := by
    intro U hU
    obtain ⟨M0, hM0⟩ := hβ_w
    let C : ℕ := ∑ j ∈ Finset.range (U.natDegree + 1), (U.coeff j).natAbs
    obtain ⟨U1, hU1⟩ := exists_pow_lt_two_pow C U.natDegree
    let R0 : ℕ := (U.roots.toFinset.sup (fun z : ℤ => z.natAbs)) + 1
    let U0 : ℕ := max (max U1 R0) 4
    refine ⟨max (M0 + 1) (2 ^ U0), fun p _ hp => ?_⟩
    have hpM0 : M0 < p := by omega
    obtain ⟨w, hw_lo, hw_hi, t, ht⟩ := hM0 p hpM0
    have hlog_ge : U0 ≤ Nat.log 2 p :=
      Nat.le_log_of_pow_le (by norm_num) (le_trans (le_max_right _ _) hp)
    have hw_ge1 : 1 ≤ w := by omega
    have hUw_ne : U.eval (w : ℤ) ≠ 0 := by
      intro h0
      have hmem : (w : ℤ) ∈ U.roots.toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hU]; exact h0
      have hle : w ≤ U.roots.toFinset.sup (fun z : ℤ => z.natAbs) := by
        have := Finset.le_sup (f := fun z : ℤ => z.natAbs) hmem
        simpa using this
      omega
    have hbound : |U.eval (w : ℤ)| < (p : ℤ) := by
      have hb1 := eval_int_poly_bound U w hw_ge1
      have hpow : (w : ℤ) ^ U.natDegree ≤ ((2 * Nat.log 2 p : ℕ) : ℤ) ^ U.natDegree :=
        pow_le_pow_left₀ (Nat.cast_nonneg w) (by exact_mod_cast hw_hi) _
      have hb2 : (C : ℤ) * ((2 * Nat.log 2 p : ℕ) : ℤ) ^ U.natDegree < ((2 ^ Nat.log 2 p : ℕ) : ℤ) := by
        have hlt := hU1 (Nat.log 2 p) (by omega)
        exact_mod_cast hlt
      have hb3 : (2 ^ Nat.log 2 p : ℕ) ≤ p :=
        Nat.pow_log_le_self 2 (Fact.out : p.Prime).ne_zero
      have hb3' : ((2 ^ Nat.log 2 p : ℕ) : ℤ) ≤ (p : ℤ) := by exact_mod_cast hb3
      have hC0 : (0 : ℤ) ≤ (C : ℤ) := Nat.cast_nonneg C
      have hmul : (C : ℤ) * (w : ℤ) ^ U.natDegree ≤ (C : ℤ) * ((2 * Nat.log 2 p : ℕ) : ℤ) ^ U.natDegree :=
        mul_le_mul_of_nonneg_left hpow hC0
      linarith
    have hnotdvd : ¬ ((p : ℤ) ∣ U.eval (w : ℤ)) := by
      intro hdvd
      have hdvd_abs : (p : ℤ) ∣ |U.eval (w : ℤ)| := by
        rcases abs_cases (U.eval (w : ℤ)) with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq]; exact hdvd
        · rw [heq]; exact dvd_neg.mpr hdvd
      have hle := Int.le_of_dvd (abs_pos.mpr hUw_ne) hdvd_abs
      omega
    obtain ⟨u, hu⟩ := eval_int_poly_padic_congr U (β p) (w : ℤ) t (by simpa using ht)
    rw [hu]
    have hUw0 : ((U.eval (w : ℤ) : ℤ) : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hUw_ne
    have hv0 : ((U.eval (w : ℤ) : ℤ) : ℚ_[p]).valuation = 0 := padic_val_intCast_of_not_dvd hnotdvd
    have hadd := padic_val_add_eq_left (p := p) hUw0 (y := (p : ℚ_[p]) * (u : ℚ_[p])) (by
      by_cases hu0 : (u : ℚ_[p]) = 0
      · left; simp [hu0]
      · right
        have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
        rw [hv0, Padic.valuation_mul hp0 hu0, Padic.valuation_p]
        have hu1 : 0 ≤ (u : ℚ_[p]).valuation :=
          (Padic.norm_le_one_iff_val_nonneg _).mp (PadicInt.norm_le_one u)
        omega)
    rw [hadd.2, hv0]
  obtain ⟨N1, hN1⟩ := hev_poly V hV0
  obtain ⟨N2, hN2⟩ := hev_poly W hW0
  refine ⟨max (max N1 N2) (max d1 d2 + 1), fun p _ hp => ?_⟩
  have h1 := hN1 p (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hp)
  have h2 := hN2 p (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hp)
  have hd1_nd : ¬ (p ∣ d1) := Nat.not_dvd_of_pos_of_lt hd1 (by omega)
  have hd2_nd : ¬ (p ∣ d2) := Nat.not_dvd_of_pos_of_lt hd2 (by omega)
  have hvd1 : (d1 : ℚ_[p]).valuation = 0 := padic_val_natCast_of_not_dvd hd1_nd
  have hvd2 : (d2 : ℚ_[p]).valuation = 0 := padic_val_natCast_of_not_dvd hd2_nd
  unfold valTrans
  rw [← RatFunc.num_div_denom f, map_div₀, evalTrans_algebraMap, evalTrans_algebraMap]
  have hnum0 : Polynomial.aeval (β p : ℚ_[p]) f.num ≠ 0 :=
    hβ_trans p f.num (RatFunc.num_ne_zero hf)
  have hden0 : Polynomial.aeval (β p : ℚ_[p]) f.denom ≠ 0 :=
    hβ_trans p f.denom (RatFunc.denom_ne_zero f)
  rw [padic_val_div hnum0 hden0]
  have hvnum : (Polynomial.aeval (β p : ℚ_[p]) f.num).valuation = 0 := by
    have hmul : (d1 : ℚ_[p]) * Polynomial.aeval (β p : ℚ_[p]) f.num =
        Polynomial.aeval (β p : ℚ_[p]) (V.map (Int.castRingHom ℚ)) := by
      rw [← hVeq, map_smul, Algebra.smul_def]; simp
    have hd10 : (d1 : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hd1.ne'
    have hvm := congrArg Padic.valuation hmul
    rw [Padic.valuation_mul hd10 hnum0, hvd1, zero_add, h1] at hvm
    exact hvm
  have hvden : (Polynomial.aeval (β p : ℚ_[p]) f.denom).valuation = 0 := by
    have hmul : (d2 : ℚ_[p]) * Polynomial.aeval (β p : ℚ_[p]) f.denom =
        Polynomial.aeval (β p : ℚ_[p]) (W.map (Int.castRingHom ℚ)) := by
      rw [← hWeq, map_smul, Algebra.smul_def]; simp
    have hd20 : (d2 : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hd2.ne'
    have hvm := congrArg Padic.valuation hmul
    rw [Padic.valuation_mul hd20 hden0, hvd2, zero_add, h2] at hvm
    exact hvm
  rw [hvnum, hvden, sub_zero]
lemma primary_val_eventually_ordX
    (α : ∀ (p : ℕ) [Fact p.Prime], ℤ_[p])
    (hα_trans : ∀ (p : ℕ) [Fact p.Prime], ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval (α p : ℚ_[p]) P ≠ 0)
    (hα_val : ∀ (p : ℕ) [Fact p.Prime], ((α p : ℚ_[p])).valuation = if p = 2 then 2 else 1)
    (f : RatFunc ℚ) (hf : f ≠ 0) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      valTrans (hα_trans p) f = ordPoly Polynomial.X f := by
  have factor_X : ∀ P : Polynomial ℚ, P ≠ 0 →
      ∃ (Q : Polynomial ℚ), P = Polynomial.X ^ (multiplicity Polynomial.X P) * Q ∧ Q.eval 0 ≠ 0 := by
    intro P hP
    have hfin : FiniteMultiplicity Polynomial.X P :=
      FiniteMultiplicity.of_prime_left Polynomial.prime_X hP
    obtain ⟨Q, hQ⟩ := pow_multiplicity_dvd Polynomial.X P
    refine ⟨Q, hQ, ?_⟩
    intro hQ0
    have hXdvd : Polynomial.X ∣ Q := by simpa using Polynomial.dvd_iff_isRoot.mpr hQ0
    obtain ⟨R, hR⟩ := hXdvd
    have hdvd : Polynomial.X ^ (multiplicity Polynomial.X P + 1) ∣ P := by
      refine ⟨R, ?_⟩
      conv_lhs => rw [hQ, hR]
      rw [pow_succ]; ring
    exact hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) hdvd
  obtain ⟨Q1, hQ1, hQ1_0⟩ := factor_X f.num (RatFunc.num_ne_zero hf)
  obtain ⟨Q2, hQ2, hQ2_0⟩ := factor_X f.denom (RatFunc.denom_ne_zero f)
  have hev_Q : ∀ Q : Polynomial ℚ, Q.eval 0 ≠ 0 →
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
        (Polynomial.aeval (α p : ℚ_[p]) Q).valuation = 0 := by
    intro Q hQ0
    let denProd : ℕ := ∏ j ∈ Finset.range (Q.natDegree + 1), (Q.coeff j).den
    let N0 : ℕ := max (max denProd (Q.eval 0).num.natAbs) 3
    refine ⟨N0 + 1, fun p _ hp => ?_⟩
    have hp_gt2 : p ≠ 2 := by omega
    have hαv : ((α p : ℚ_[p])).valuation = 1 := by rw [hα_val p]; simp [hp_gt2]
    have hcoeff_int : ∀ j ∈ Finset.range (Q.natDegree + 1),
        0 ≤ ((Q.coeff j : ℚ) : ℚ_[p]).valuation := by
      intro j hj
      have hden_nd : ¬ (p ∣ (Q.coeff j).den) := by
        have hle : (Q.coeff j).den ≤ denProd :=
          Nat.le_of_dvd (Finset.prod_pos fun k _ => (Q.coeff k).pos) (Finset.dvd_prod_of_mem _ hj)
        exact Nat.not_dvd_of_pos_of_lt (Q.coeff j).pos (by omega)
      have hcast : ((Q.coeff j : ℚ) : ℚ_[p]) = ((Q.coeff j).num : ℚ_[p]) / ((Q.coeff j).den : ℚ_[p]) := by
        have := (Rat.num_div_den (Q.coeff j)).symm
        exact_mod_cast congrArg (algebraMap ℚ ℚ_[p]) this
      rw [hcast]
      by_cases hnum0 : (Q.coeff j).num = 0
      · simp [hnum0]
      · rw [padic_val_div (Int.cast_ne_zero.mpr hnum0) (Nat.cast_ne_zero.mpr (Q.coeff j).pos.ne'),
          padic_val_natCast_of_not_dvd hden_nd, sub_zero]
        exact padic_val_intCast_nonneg _
    have hQ0_val : ((Q.eval 0 : ℚ) : ℚ_[p]).valuation = 0 := by
      have h0eq : Q.eval 0 = Q.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero Q).symm
      have hden_nd : ¬ (p ∣ (Q.eval 0).den) := by
        rw [h0eq]
        have hle : (Q.coeff 0).den ≤ denProd :=
          Nat.le_of_dvd (Finset.prod_pos fun k _ => (Q.coeff k).pos)
            (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.succ_pos _)))
        exact Nat.not_dvd_of_pos_of_lt (Q.coeff 0).pos (by omega)
      have hnum_nd : ¬ ((p : ℤ) ∣ (Q.eval 0).num) := by
        intro hdvd
        have hpos : 0 < (Q.eval 0).num.natAbs :=
          Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hQ0)
        have hle : p ≤ (Q.eval 0).num.natAbs := Nat.le_of_dvd hpos (Int.natCast_dvd.mp hdvd)
        omega
      have hcast : ((Q.eval 0 : ℚ) : ℚ_[p]) = ((Q.eval 0).num : ℚ_[p]) / ((Q.eval 0).den : ℚ_[p]) := by
        exact_mod_cast congrArg (algebraMap ℚ ℚ_[p]) (Rat.num_div_den (Q.eval 0)).symm
      rw [hcast, padic_val_div (Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hQ0))
        (Nat.cast_ne_zero.mpr (Q.eval 0).pos.ne'),
        padic_val_intCast_of_not_dvd hnum_nd, padic_val_natCast_of_not_dvd hden_nd, sub_zero]
    have hsplit : Polynomial.aeval (α p : ℚ_[p]) Q =
        ((Q.eval 0 : ℚ) : ℚ_[p]) +
        ∑ j ∈ (Finset.range (Q.natDegree + 1)).erase 0,
          ((Q.coeff j : ℚ) : ℚ_[p]) * (α p : ℚ_[p]) ^ j := by
      rw [Polynomial.aeval_eq_sum_range, ← Polynomial.coeff_zero_eq_eval_zero]
      have h0mem : (0 : ℕ) ∈ Finset.range (Q.natDegree + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      rw [← Finset.add_sum_erase _ _ h0mem]
      simp [Algebra.smul_def]
    rw [hsplit]
    have htail : (∑ j ∈ (Finset.range (Q.natDegree + 1)).erase 0,
          ((Q.coeff j : ℚ) : ℚ_[p]) * (α p : ℚ_[p]) ^ j) = 0 ∨
        (1 : ℤ) ≤ (∑ j ∈ (Finset.range (Q.natDegree + 1)).erase 0,
          ((Q.coeff j : ℚ) : ℚ_[p]) * (α p : ℚ_[p]) ^ j).valuation := by
      apply padic_val_sum_ge
      intro j hj
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      have hjr : j ∈ Finset.range (Q.natDegree + 1) := (Finset.mem_erase.mp hj).2
      by_cases hcj : ((Q.coeff j : ℚ) : ℚ_[p]) = 0
      · left; simp [hcj]
      · right
        have hα0 : (α p : ℚ_[p]) ≠ 0 := by
          have := hα_trans p Polynomial.X Polynomial.X_ne_zero
          simpa using this
        rw [Padic.valuation_mul hcj (pow_ne_zero j hα0), padic_val_pow hα0, hαv]
        have hc0 := hcoeff_int j hjr
        omega
    have hQ0p : ((Q.eval 0 : ℚ) : ℚ_[p]) ≠ 0 := by exact_mod_cast hQ0
    have hadd := padic_val_add_eq_left (p := p) hQ0p (by
      rcases htail with h0 | h1
      · left; exact h0
      · right; omega)
    rw [hadd.2, hQ0_val]
  obtain ⟨N1, hN1⟩ := hev_Q Q1 hQ1_0
  obtain ⟨N2, hN2⟩ := hev_Q Q2 hQ2_0
  refine ⟨max (max N1 N2) 3, fun p _ hp => ?_⟩
  have hp2 : p ≠ 2 := by omega
  have hαv : ((α p : ℚ_[p])).valuation = 1 := by rw [hα_val p]; simp [hp2]
  have hα0 : (α p : ℚ_[p]) ≠ 0 := by
    have := hα_trans p Polynomial.X Polynomial.X_ne_zero; simpa using this
  have h1 := hN1 p (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hp)
  have h2 := hN2 p (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hp)
  unfold valTrans ordPoly
  rw [if_neg hf]
  have hnum0 : Polynomial.aeval (α p : ℚ_[p]) f.num ≠ 0 :=
    hα_trans p f.num (RatFunc.num_ne_zero hf)
  have hden0 : Polynomial.aeval (α p : ℚ_[p]) f.denom ≠ 0 :=
    hα_trans p f.denom (RatFunc.denom_ne_zero f)
  have hQ1ne : Q1 ≠ 0 := fun h => hQ1_0 (by simp [h])
  have hQ2ne : Q2 ≠ 0 := fun h => hQ2_0 (by simp [h])
  have hnum_v : (Polynomial.aeval (α p : ℚ_[p]) f.num).valuation = (multiplicity Polynomial.X f.num : ℤ) := by
    have hmul : Polynomial.aeval (α p : ℚ_[p]) f.num =
        (α p : ℚ_[p]) ^ multiplicity Polynomial.X f.num * Polynomial.aeval (α p : ℚ_[p]) Q1 := by
      conv_lhs => rw [hQ1]
      simp [map_mul, map_pow]
    rw [hmul, Padic.valuation_mul (pow_ne_zero _ hα0) (hα_trans p Q1 hQ1ne),
      padic_val_pow hα0, hαv, h1]; ring
  have hden_v : (Polynomial.aeval (α p : ℚ_[p]) f.denom).valuation = (multiplicity Polynomial.X f.denom : ℤ) := by
    have hmul : Polynomial.aeval (α p : ℚ_[p]) f.denom =
        (α p : ℚ_[p]) ^ multiplicity Polynomial.X f.denom * Polynomial.aeval (α p : ℚ_[p]) Q2 := by
      conv_lhs => rw [hQ2]
      simp [map_mul, map_pow]
    rw [hmul, Padic.valuation_mul (pow_ne_zero _ hα0) (hα_trans p Q2 hQ2ne),
      padic_val_pow hα0, hαv, h2]; ring
  have hfeq : evalTrans (hα_trans p) f =
      Polynomial.aeval (α p : ℚ_[p]) f.num / Polynomial.aeval (α p : ℚ_[p]) f.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom f]
    rw [map_div₀, evalTrans_algebraMap, evalTrans_algebraMap]
  rw [hfeq, padic_val_div hnum0 hden0, hnum_v, hden_v]
noncomputable def Lpoly {E : Type*} [Field E] (α β : E) : Polynomial E :=
  (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β)
lemma Lpoly_eval_zero {E : Type*} [Field E] (α β : E) :
    (Lpoly α β).eval 0 = α * β := by
  simp [Lpoly]
lemma Lpoly_eval_left {E : Type*} [Field E] (α β : E) :
    (Lpoly α β).eval α = 0 := by
  simp [Lpoly]
lemma Lpoly_eval_right {E : Type*} [Field E] (α β : E) :
    (Lpoly α β).eval β = 0 := by
  simp [Lpoly]
lemma Lpoly_deriv_left {E : Type*} [Field E] (α β : E) :
    (Lpoly α β).derivative.eval α = α - β := by
  simp [Lpoly, Polynomial.derivative_mul]
lemma Lpoly_deriv_right {E : Type*} [Field E] (α β : E) :
    (Lpoly α β).derivative.eval β = β - α := by
  simp [Lpoly, Polynomial.derivative_mul]
lemma Lpoly_natDegree_le {E : Type*} [Field E] (α β : E) :
    (Lpoly α β).natDegree ≤ 2 := by
  unfold Lpoly
  have h1 : (Polynomial.X - Polynomial.C α).natDegree ≤ 1 :=
    le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
  have h2 : (Polynomial.X - Polynomial.C β).natDegree ≤ 1 :=
    le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
  exact le_trans Polynomial.natDegree_mul_le (by omega)
lemma local_interpolation {E : Type*} [Field E] {α β : E} (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α ≠ β)
    (u v : E) {d : ℕ} (hd : 3 ≤ d) :
    ∃ J : Polynomial E,
      J.Monic ∧ J.natDegree = d ∧ J.eval 0 = 0 ∧ J.eval α = u ∧ J.eval β = v ∧
      ∀ C0 : E,
        let PC := J + Polynomial.C (C0 / (Lpoly α β).eval 0) * Lpoly α β
        PC.Monic ∧ PC.natDegree = d ∧ PC.eval 0 = C0 ∧ PC.eval α = u ∧ PC.eval β = v ∧
        PC.derivative.eval α = J.derivative.eval α + C0 * ((Lpoly α β).derivative.eval α / (Lpoly α β).eval 0) ∧
        PC.derivative.eval β = J.derivative.eval β + C0 * ((Lpoly α β).derivative.eval β / (Lpoly α β).eval 0) := by
  let A : Polynomial E :=
    Polynomial.C (((u - α ^ d) - (v - β ^ d)) / (α - β)) * (Polynomial.X - Polynomial.C β) +
      Polynomial.C (v - β ^ d)
  have hAdeg : A.natDegree ≤ 1 := by
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    simp only [Polynomial.natDegree_C, max_le_iff, zero_le, and_true]
    refine le_trans Polynomial.natDegree_mul_le ?_
    simp only [Polynomial.natDegree_C, zero_add]
    exact le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
  have hAα : A.eval α = u - α ^ d := by
    simp only [A, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    have hsub : α - β ≠ 0 := sub_ne_zero.mpr hαβ
    field_simp
    ring
  have hAβ : A.eval β = v - β ^ d := by
    simp [A]
  have hL0 : (Lpoly α β).eval 0 ≠ 0 := by
    rw [Lpoly_eval_zero]; exact mul_ne_zero hα hβ
  let J : Polynomial E :=
    Polynomial.X ^ d + A - Polynomial.C (A.eval 0 / (Lpoly α β).eval 0) * Lpoly α β
  have htail_deg : ∀ c : E, (A + Polynomial.C c * Lpoly α β).natDegree < d := by
    intro c
    have h1 : (A + Polynomial.C c * Lpoly α β).natDegree ≤ 2 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by omega) ?_)
      refine le_trans Polynomial.natDegree_mul_le ?_
      simp only [Polynomial.natDegree_C, zero_add]
      exact Lpoly_natDegree_le α β
    omega
  have hJeq : J = Polynomial.X ^ d + (A + Polynomial.C (-(A.eval 0 / (Lpoly α β).eval 0)) * Lpoly α β) := by
    simp only [J, map_neg, neg_mul]; ring
  have hJmonic : J.Monic := by
    rw [hJeq]
    have hlt := htail_deg (-(A.eval 0 / (Lpoly α β).eval 0))
    have hXd : (Polynomial.X ^ d : Polynomial E).natDegree = d := Polynomial.natDegree_X_pow d
    exact (Polynomial.monic_X_pow d).add_of_left (Polynomial.degree_lt_degree (by omega))
  have hJdeg : J.natDegree = d := by
    rw [hJeq]
    have hlt := htail_deg (-(A.eval 0 / (Lpoly α β).eval 0))
    have hXd : (Polynomial.X ^ d : Polynomial E).natDegree = d := Polynomial.natDegree_X_pow d
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hXd]
  have hJ0 : J.eval 0 = 0 := by
    simp only [J, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    rw [zero_pow (by omega : d ≠ 0), zero_add, div_mul_cancel₀ _ hL0, sub_self]
  have hJα : J.eval α = u := by
    simp only [J, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, Lpoly_eval_left, mul_zero, sub_zero, hAα]
    ring
  have hJβ : J.eval β = v := by
    simp only [J, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, Lpoly_eval_right, mul_zero, sub_zero, hAβ]
    ring
  refine ⟨J, hJmonic, hJdeg, hJ0, hJα, hJβ, fun C0 => ?_⟩
  dsimp only
  have hPCeq : J + Polynomial.C (C0 / (Lpoly α β).eval 0) * Lpoly α β =
      Polynomial.X ^ d + (A + Polynomial.C ((C0 - A.eval 0) / (Lpoly α β).eval 0) * Lpoly α β) := by
    simp only [J, sub_div, map_sub]; ring
  have hlt := htail_deg ((C0 - A.eval 0) / (Lpoly α β).eval 0)
  have hXd : (Polynomial.X ^ d : Polynomial E).natDegree = d := Polynomial.natDegree_X_pow d
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPCeq]; exact (Polynomial.monic_X_pow d).add_of_left (Polynomial.degree_lt_degree (by omega))
  · rw [hPCeq, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hXd]
  · simp [hJ0, div_mul_cancel₀ _ hL0]
  · simp [hJα, Lpoly_eval_left]
  · simp [hJβ, Lpoly_eval_right]
  · simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  · simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    ring
lemma exists_int_crt (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (e : ℕ → ℕ) (r : ℕ → ℤ) :
    ∃ x0 : ℤ, ∀ p ∈ S, ((p : ℤ) ^ (e p)) ∣ (x0 - r p) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => by simp at h⟩
  | insert p s hp ih =>
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨y, hy⟩ := ih hs_prime
    let M : ℕ := ∏ q ∈ s, q ^ (e q)
    have hcop : Nat.Coprime (p ^ (e p)) M := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp : p ≠ q := fun heq => hp (heq ▸ hq)
      exact ((Nat.coprime_primes hp_prime (hs_prime q hq)).mpr hqp).pow _ _
    have hcopZ : IsCoprime ((p : ℤ) ^ (e p)) (M : ℤ) := by
      exact_mod_cast hcop.isCoprime
    obtain ⟨a, b, hab⟩ := hcopZ
    refine ⟨r p * (b * (M : ℤ)) + y * (a * (p : ℤ) ^ (e p)), fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with hqp | hqs
    · subst hqp
      have hsub : r q * (b * (M : ℤ)) + y * (a * (q : ℤ) ^ (e q)) - r q =
          (q : ℤ) ^ (e q) * (a * (y - r q)) := by
        have hbm : b * (M : ℤ) = 1 - a * (q : ℤ) ^ (e q) := by linarith
        rw [hbm]; ring
      rw [hsub]; exact dvd_mul_right _ _
    · have hqM : ((q : ℤ) ^ (e q)) ∣ (M : ℤ) := by
        exact_mod_cast Finset.dvd_prod_of_mem (fun t => t ^ (e t)) hqs
      have hsub : r p * (b * (M : ℤ)) + y * (a * (p : ℤ) ^ (e p)) - r q =
          (y - r q) + (M : ℤ) * (b * (r p - y)) := by
        have hap : a * (p : ℤ) ^ (e p) = 1 - b * (M : ℤ) := by linarith
        rw [hap]; ring
      rw [hsub]
      exact dvd_add (hy q hqs) (dvd_mul_of_dvd_left hqM _)
lemma irreducible_of_eisenstein_shift {d : ℕ} (hd : 2 ≤ d)
    {ℓ : ℕ} (hℓ : ℓ.Prime) {b : ℕ} (hb : 0 < b) (hℓb : ¬ (ℓ ∣ b))
    {P : Polynomial ℚ} (hP_monic : P.Monic) (hP_deg : P.natDegree = d)
    {Q : Polynomial ℤ} (hQ_map : (b : ℚ) • P = Q.map (Int.castRingHom ℚ))
    (hQ_mod : ∀ j, ((ℓ : ℤ)) ∣ ((Q.comp (Polynomial.X + Polynomial.C 1)).coeff j -
      (b : ℤ) * (Polynomial.X ^ d : Polynomial ℤ).coeff j))
    (hQ_1_ndvd : ¬ (((ℓ : ℤ) ^ 2) ∣ Q.eval 1)) :
    Irreducible P := by
  let R : Polynomial ℤ := Q.comp (Polynomial.X + Polynomial.C 1)
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hQ_deg : Q.natDegree = d := by
    have h1 : (Q.map (Int.castRingHom ℚ)).natDegree = Q.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)) Q
    have h2 : ((b : ℚ) • P).natDegree = d := by
      rw [← Polynomial.C_mul', Polynomial.natDegree_C_mul hb0, hP_deg]
    rw [← h1, ← hQ_map, h2]
  have hQ_lc : Q.leadingCoeff = (b : ℤ) := by
    have h1 : (Q.map (Int.castRingHom ℚ)).leadingCoeff = ((Q.leadingCoeff : ℤ) : ℚ) := by
      rw [Polynomial.leadingCoeff_map_of_injective (Int.cast_injective (α := ℚ))]; rfl
    have h2 : ((b : ℚ) • P).leadingCoeff = (b : ℚ) := by
      rw [← Polynomial.C_mul', Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        hP_monic.leadingCoeff, mul_one]
    rw [← hQ_map, h2] at h1
    exact_mod_cast h1.symm
  have hR_deg : R.natDegree = d := by
    dsimp only [R]
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one, hQ_deg]
  have hR_lc : R.leadingCoeff = (b : ℤ) := by
    dsimp only [R]
    have h1 : (Polynomial.X + Polynomial.C 1 : Polynomial ℤ).Monic := Polynomial.monic_X_add_C 1
    have hdeg1 : (Polynomial.X + Polynomial.C 1 : Polynomial ℤ).natDegree = 1 :=
      Polynomial.natDegree_X_add_C 1
    have hlc : R.leadingCoeff =
        Q.leadingCoeff * ((Polynomial.X + Polynomial.C 1 : Polynomial ℤ).leadingCoeff) ^ Q.natDegree := by
      have h := Polynomial.leadingCoeff_comp (p := Q) (q := Polynomial.X + Polynomial.C 1)
        (by rw [hdeg1]; norm_num)
      exact h
    rw [hlc, hQ_lc, h1.leadingCoeff, one_pow, mul_one]
  have hR_0 : R.coeff 0 = Q.eval 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [R, Polynomial.eval_comp]
  let R0 : Polynomial ℤ := R.primPart
  have hR0_prim : R0.IsPrimitive := R.isPrimitive_primPart
  have hR_eq : Polynomial.C R.content * R0 = R := R.eq_C_content_mul_primPart.symm
  have hR_ne : R ≠ 0 := by
    intro h0
    have := hR_lc
    rw [h0, Polynomial.leadingCoeff_zero] at this
    exact hb.ne' (by exact_mod_cast this.symm)
  have hcont_ne : R.content ≠ 0 := by
    intro h0; exact hR_ne (Polynomial.content_eq_zero_iff.mp h0)
  have hcont_dvd_b : R.content ∣ (b : ℤ) := by
    rw [← hR_lc]
    exact Polynomial.content_dvd_coeff R.natDegree
  have hℓ_ndvd_cont : ¬ ((ℓ : ℤ) ∣ R.content) := by
    intro hdvd
    exact hℓb (Int.natCast_dvd_natCast.mp (dvd_trans hdvd hcont_dvd_b))
  have hR0_deg : R0.natDegree = d := by
    have h := congrArg Polynomial.natDegree hR_eq
    rw [Polynomial.natDegree_C_mul hcont_ne, hR_deg] at h
    exact h
  have hR0_lc : R.content * R0.leadingCoeff = (b : ℤ) := by
    have h := congrArg Polynomial.leadingCoeff hR_eq
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hR_lc] at h
    exact h
  have hℓ_primeZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  have hP_prime : (Ideal.span {(ℓ : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hℓ_primeZ.ne_zero).mpr hℓ_primeZ
  have hEis : R0.IsEisensteinAt (Ideal.span {(ℓ : ℤ)}) := by
    refine {
      leading := ?_
      mem := ?_
      notMem := ?_
    }
    · intro hmem
      rw [Ideal.mem_span_singleton] at hmem
      have hdvd : (ℓ : ℤ) ∣ (b : ℤ) := by
        rw [← hR0_lc]; exact dvd_mul_of_dvd_right hmem _
      exact hℓb (Int.natCast_dvd_natCast.mp hdvd)
    · intro n hn
      rw [Ideal.mem_span_singleton]
      have hn_lt : n < d := by omega
      have hmn := hQ_mod n
      have hXn : (Polynomial.X ^ d : Polynomial ℤ).coeff n = 0 := by
        rw [Polynomial.coeff_X_pow, if_neg (by omega)]
      rw [hXn, mul_zero, sub_zero] at hmn
      have hRn : R.coeff n = R.content * R0.coeff n := by
        have h := congrArg (fun f : Polynomial ℤ => f.coeff n) hR_eq
        simpa [Polynomial.coeff_C_mul] using h.symm
      rw [hRn] at hmn
      exact (hℓ_primeZ.dvd_or_dvd hmn).resolve_left hℓ_ndvd_cont
    · intro hmem
      rw [pow_two, Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton] at hmem
      have hR00 : R.coeff 0 = R.content * R0.coeff 0 := by
        have h := congrArg (fun f : Polynomial ℤ => f.coeff 0) hR_eq
        simpa [Polynomial.coeff_C_mul] using h.symm
      have hdvd : ((ℓ : ℤ) ^ 2) ∣ Q.eval 1 := by
        rw [← hR_0, hR00, pow_two]
        exact dvd_mul_of_dvd_right hmem _
      exact hQ_1_ndvd hdvd
  have hR0_irred : Irreducible R0 :=
    hEis.irreducible hP_prime hR0_prim (by omega)
  have hR0Q_irred : Irreducible (R0.map (Int.castRingHom ℚ)) :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hR0_prim).mp hR0_irred
  have hRQ_eq : Polynomial.C (b : ℚ) * (P.comp (Polynomial.X + Polynomial.C 1)) =
      Polynomial.C (R.content : ℚ) * (R0.map (Int.castRingHom ℚ)) := by
    have hcomp : Polynomial.C (b : ℚ) * (P.comp (Polynomial.X + Polynomial.C 1)) =
        ((b : ℚ) • P).comp (Polynomial.X + Polynomial.C 1) := by
      rw [← Polynomial.C_mul', Polynomial.mul_comp, Polynomial.C_comp]
    rw [hcomp, hQ_map]
    have hmap_comp : (Q.map (Int.castRingHom ℚ)).comp (Polynomial.X + Polynomial.C 1) =
        R.map (Int.castRingHom ℚ) := by
      dsimp only [R]
      rw [Polynomial.map_comp]
      simp
    rw [hmap_comp]
    conv_lhs => rw [← hR_eq]
    rw [Polynomial.map_mul, Polynomial.map_C]
    rfl
  have hPshift_eq : P.comp (Polynomial.X + Polynomial.C 1) =
      Polynomial.C ((R.content : ℚ) / (b : ℚ)) * (R0.map (Int.castRingHom ℚ)) := by
    calc P.comp (Polynomial.X + Polynomial.C 1)
        = Polynomial.C (b : ℚ)⁻¹ * (Polynomial.C (b : ℚ) * (P.comp (Polynomial.X + Polynomial.C 1))) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb0, map_one, one_mul]
      _ = Polynomial.C (b : ℚ)⁻¹ * (Polynomial.C (R.content : ℚ) * (R0.map (Int.castRingHom ℚ))) := by
            rw [hRQ_eq]
      _ = Polynomial.C ((R.content : ℚ) / (b : ℚ)) * (R0.map (Int.castRingHom ℚ)) := by
            rw [← mul_assoc, ← map_mul, div_eq_inv_mul]
  have hunit_c : IsUnit (Polynomial.C ((R.content : ℚ) / (b : ℚ))) := by
    have hne : (R.content : ℚ) / (b : ℚ) ≠ 0 :=
      div_ne_zero (Int.cast_ne_zero.mpr hcont_ne) hb0
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne)
  have hPshift_irred : Irreducible (P.comp (Polynomial.X + Polynomial.C 1)) := by
    rw [hPshift_eq]
    exact (associated_unit_mul_left (R0.map (Int.castRingHom ℚ)) _ hunit_c).symm.irreducible hR0Q_irred
  let e : Polynomial ℚ ≃+* Polynomial ℚ :=
    (Polynomial.algEquivOfCompEqX (Polynomial.X + Polynomial.C 1) (Polynomial.X - Polynomial.C 1)
      (by simp) (by simp)).toRingEquiv
  have he : e P = P.comp (Polynomial.X + Polynomial.C 1) := rfl
  rw [← he] at hPshift_irred
  exact (MulEquiv.irreducible_iff e.toMulEquiv).mp hPshift_irred
lemma exists_arith_prog_eval_ne_zero {k : Type*} [Field k] [Algebra ℚ k]
    (f : Polynomial k) (hf : f ≠ 0) (a M : ℤ) (hM : M ≠ 0) (b : ℕ) (hb : b ≠ 0) :
    ∃ n : ℤ, f.eval (algebraMap ℚ k (((a + M * n : ℤ) : ℚ) / (b : ℚ))) ≠ 0 := by
  classical
  let g : ℤ → k := fun n => algebraMap ℚ k (((a + M * n : ℤ) : ℚ) / (b : ℚ))
  have hg_inj : Function.Injective g := by
    intro n1 n2 h
    have hq : (((a + M * n1 : ℤ) : ℚ) / (b : ℚ)) = (((a + M * n2 : ℤ) : ℚ) / (b : ℚ)) :=
      (algebraMap ℚ k).injective h
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
    have hq' : ((a + M * n1 : ℤ) : ℚ) = ((a + M * n2 : ℤ) : ℚ) := by
      have := congrArg (fun x => x * (b : ℚ)) hq
      simpa [div_mul_cancel₀ _ hb0] using this
    have hz : a + M * n1 = a + M * n2 := by exact_mod_cast hq'
    exact mul_left_cancel₀ hM (add_left_cancel hz)
  by_contra hall
  push Not at hall
  have hsub : Set.range g ⊆ (f.roots.toFinset : Set k) := by
    rintro _ ⟨n, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hf]
    exact hall n
  have hfin : (Set.range g).Finite := (Finset.finite_toSet _).subset hsub
  have hinf : (Set.range g).Infinite := Set.infinite_range_of_injective hg_inj
  exact hinf hfin
lemma exists_arith_prog_eval2_ne_zero {k : Type*} [Field k] [Algebra ℚ k]
    (Φ : Polynomial (Polynomial k)) (hΦ : Φ ≠ 0)
    (a1 a2 M : ℤ) (hM : M ≠ 0) (b : ℕ) (hb : b ≠ 0) :
    ∃ n1 n2 : ℤ,
      let c1 : k := algebraMap ℚ k (((a1 + M * n1 : ℤ) : ℚ) / (b : ℚ))
      let c2 : k := algebraMap ℚ k (((a2 + M * n2 : ℤ) : ℚ) / (b : ℚ))
      (Φ.map (Polynomial.evalRingHom c2)).eval c1 ≠ 0 := by
  have hlc : Φ.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hΦ
  obtain ⟨n2, hn2⟩ := exists_arith_prog_eval_ne_zero Φ.leadingCoeff hlc a2 M hM b hb
  let c2 : k := algebraMap ℚ k (((a2 + M * n2 : ℤ) : ℚ) / (b : ℚ))
  have hmap_ne : Φ.map (Polynomial.evalRingHom c2) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial k => p.coeff Φ.natDegree) h0
    simp only [Polynomial.coeff_map, Polynomial.coe_evalRingHom, Polynomial.coeff_zero] at hc
    exact hn2 hc
  obtain ⟨n1, hn1⟩ := exists_arith_prog_eval_ne_zero
    (Φ.map (Polynomial.evalRingHom c2)) hmap_ne a1 M hM b hb
  exact ⟨n1, n2, hn1⟩
end B
end OMA.P_arxiv_2611_31549

namespace OMA.P_arxiv_2611_31549
namespace B
open Polynomial RatFunc
lemma padicInt_val_zero_of_toZMod_ne_zero {p : ℕ} [Fact p.Prime] {z : ℤ_[p]}
    (hz : PadicInt.toZMod z ≠ 0) :
    (z : ℚ_[p]) ≠ 0 ∧ (z : ℚ_[p]).valuation = 0 := by
  have hnotker : z ∉ RingHom.ker (PadicInt.toZMod (p := p)) := by
    simpa [RingHom.mem_ker] using hz
  rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hnotker
  have hnorm : ‖(z : ℚ_[p])‖ = 1 := PadicInt.isUnit_iff.mp hnotker
  have hz0 : (z : ℚ_[p]) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  refine ⟨hz0, ?_⟩
  have hnv := Padic.norm_eq_zpow_neg_valuation hz0
  rw [hnorm] at hnv
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h1 : (p : ℝ) ^ (0 : ℤ) = (p : ℝ) ^ (-(z : ℚ_[p]).valuation) := by simpa using hnv
  have heq := zpow_right_injective₀ (by positivity) hp1.ne' h1
  omega
lemma toZMod_eq_zero_of_val_pos {p : ℕ} [Fact p.Prime] {z : ℤ_[p]}
    (hz : 1 ≤ (z : ℚ_[p]).valuation) :
    PadicInt.toZMod z = 0 := by
  by_contra hne
  have h0 := (padicInt_val_zero_of_toZMod_ne_zero hne).2
  omega
lemma lift_p_integral_poly {p : ℕ} [Fact p.Prime] (P : Polynomial ℚ)
    (hP : ∀ j, 0 ≤ ((P.coeff j : ℚ) : ℚ_[p]).valuation) :
    ∃ Pz : Polynomial ℤ_[p],
      Pz.map (algebraMap ℤ_[p] ℚ_[p]) = P.map (algebraMap ℚ ℚ_[p]) ∧
      Pz.natDegree = P.natDegree ∧
      (P.Monic → Pz.Monic) ∧
      ∀ z : ℤ_[p], Polynomial.aeval (z : ℚ_[p]) P = ((Pz.eval z : ℤ_[p]) : ℚ_[p]) := by
  let coeffZ : ℕ → ℤ_[p] := fun j =>
    ⟨((P.coeff j : ℚ) : ℚ_[p]), (Padic.norm_le_one_iff_val_nonneg _).mpr (hP j)⟩
  let Pz : Polynomial ℤ_[p] := ∑ j ∈ Finset.range (P.natDegree + 1),
    Polynomial.monomial j (coeffZ j)
  have hcoeff : ∀ j, ((Pz.coeff j : ℤ_[p]) : ℚ_[p]) = ((P.coeff j : ℚ) : ℚ_[p]) := by
    intro j
    by_cases hj : j ∈ Finset.range (P.natDegree + 1)
    · have h1 : Pz.coeff j = coeffZ j := by simp [Pz, Polynomial.coeff_monomial, hj]
      rw [h1]
    · have hgt : P.natDegree < j := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
      have h1 : Pz.coeff j = 0 := by simp [Pz, Polynomial.coeff_monomial, hj]
      rw [h1, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      simp only [PadicInt.coe_zero, Rat.cast_zero]
  have hmap : Pz.map (algebraMap ℤ_[p] ℚ_[p]) = P.map (algebraMap ℚ ℚ_[p]) := by
    ext j
    simp only [Polynomial.coeff_map]
    exact hcoeff j
  have hdeg : Pz.natDegree = P.natDegree := by
    have h1 : (Pz.map (algebraMap ℤ_[p] ℚ_[p])).natDegree = Pz.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Subtype.val_injective Pz
    have h2 : (P.map (algebraMap ℚ ℚ_[p])).natDegree = P.natDegree :=
      Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℚ_[p]).injective P
    rw [← h1, hmap, h2]
  refine ⟨Pz, hmap, hdeg, ?_, ?_⟩
  · intro hmon
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    apply Subtype.ext
    change ((Pz.coeff P.natDegree : ℤ_[p]) : ℚ_[p]) = 1
    rw [hcoeff, show P.coeff P.natDegree = 1 from hmon.leadingCoeff, Rat.cast_one]
  · intro z
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← hmap, Polynomial.eval_map]
    simp [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
lemma p_integral_eval_alpha_unit {p : ℕ} [Fact p.Prime] (P : Polynomial ℚ)
    (hP : ∀ j, 0 ≤ ((P.coeff j : ℚ) : ℚ_[p]).valuation)
    (hP0_ne : P.eval 0 ≠ 0)
    (hP0_val : ((P.eval 0 : ℚ) : ℚ_[p]).valuation = 0)
    (α : ℤ_[p]) (hα : 1 ≤ (α : ℚ_[p]).valuation) :
    (Polynomial.aeval (α : ℚ_[p]) P).valuation = 0 := by
  obtain ⟨Pz, _, _, _, heval⟩ := lift_p_integral_poly (p := p) P hP
  rw [heval α]
  have hα0 : PadicInt.toZMod α = 0 := toZMod_eq_zero_of_val_pos hα
  have hmod : PadicInt.toZMod (Pz.eval α) = PadicInt.toZMod (Pz.eval 0) := by
    have h1 := Polynomial.hom_eval₂ Pz (RingHom.id ℤ_[p]) PadicInt.toZMod α
    have h2 := Polynomial.hom_eval₂ Pz (RingHom.id ℤ_[p]) PadicInt.toZMod 0
    simp only [Polynomial.eval₂_id] at h1 h2
    rw [h1, h2, hα0, map_zero]
  have hne : PadicInt.toZMod (Pz.eval 0) ≠ 0 := by
    intro h0
    have hker : Pz.eval 0 ∈ RingHom.ker (PadicInt.toZMod (p := p)) := h0
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      PadicInt.isUnit_iff] at hker
    have hev0 : ((Pz.eval 0 : ℤ_[p]) : ℚ_[p]) = ((P.eval 0 : ℚ) : ℚ_[p]) := by
      have h := (heval 0).symm
      rw [PadicInt.coe_zero, Polynomial.aeval_def, Polynomial.eval₂_at_zero,
        Polynomial.coeff_zero_eq_eval_zero] at h
      exact h
    have hne0 : ((Pz.eval 0 : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
      rw [hev0]; exact_mod_cast hP0_ne
    have hnorm1 : ‖(Pz.eval 0 : ℤ_[p])‖ = 1 := by
      change ‖((Pz.eval 0 : ℤ_[p]) : ℚ_[p])‖ = 1
      rw [Padic.norm_eq_zpow_neg_valuation hne0, hev0, hP0_val]; simp
    exact hker hnorm1
  rw [← hmod] at hne
  exact (padicInt_val_zero_of_toZMod_ne_zero hne).2
lemma exists_guard_residue {i : ℕ} (Fprev : Fin i → Polynomial ℚ)
    (p : ℕ) [Fact p.Prime]
    (hmon : ∀ h : Fin i, (Fprev h).Monic)
    (hint : ∀ h : Fin i, ∀ j, 0 ≤ (((Fprev h).coeff j : ℚ) : ℚ_[p]).valuation)
    (hbig : 2 ^ (4 + ∑ h : Fin i, (Fprev h).natDegree) < p) :
    ∃ w : ℕ, Nat.log 2 p ≤ w ∧ w ≤ 2 * Nat.log 2 p ∧ 1 < w ∧ w < p ∧
      ∀ (β : ℤ_[p]), (∃ t : ℤ_[p], β = (w : ℤ_[p]) + (p : ℤ_[p]) * t) →
        ∀ h : Fin i, (Polynomial.aeval (β : ℚ_[p]) (Fprev h)).valuation = 0 := by
  classical
  let u : ℕ := Nat.log 2 p
  have hD : 4 + ∑ h : Fin i, (Fprev h).natDegree ≤ u :=
    Nat.le_log_of_pow_le (by norm_num) hbig.le
  have hu4 : 4 ≤ u := by omega
  have h2u_lt : 2 * u < p := by
    have h1 : 2 * u < 2 ^ u := two_mul_lt_two_pow hu4
    have h2 : 2 ^ u ≤ p := Nat.pow_log_le_self 2 (Fact.out : p.Prime).ne_zero
    omega
  choose Pz hPz_map hPz_deg hPz_mon hPz_eval using
    fun h : Fin i => lift_p_integral_poly (p := p) (Fprev h) (hint h)
  let Fmod : Fin i → Polynomial (ZMod p) := fun h => (Pz h).map PadicInt.toZMod
  have hFmod_mon : ∀ h : Fin i, (Fmod h).Monic :=
    fun h => (hPz_mon h (hmon h)).map PadicInt.toZMod
  have hFmod_deg : ∀ h : Fin i, (Fmod h).natDegree = (Fprev h).natDegree := by
    intro h
    have h1 : (Fmod h).natDegree = (Pz h).natDegree :=
      (hPz_mon h (hmon h)).natDegree_map PadicInt.toZMod
    rw [h1, hPz_deg h]
  let bad : Finset (ZMod p) := Finset.univ.biUnion fun h : Fin i => (Fmod h).roots.toFinset
  have hbad_card : bad.card ≤ ∑ h : Fin i, (Fprev h).natDegree := by
    calc bad.card ≤ ∑ h : Fin i, ((Fmod h).roots.toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ h : Fin i, (Fmod h).roots.card :=
            Finset.sum_le_sum fun h _ => Multiset.toFinset_card_le _
      _ ≤ ∑ h : Fin i, (Fmod h).natDegree :=
            Finset.sum_le_sum fun h _ => Polynomial.card_roots' (Fmod h)
      _ = ∑ h : Fin i, (Fprev h).natDegree := by
            refine Finset.sum_congr rfl fun h _ => hFmod_deg h
  let I : Finset ℕ := Finset.Icc u (2 * u)
  let Imod : Finset (ZMod p) := I.image (fun w : ℕ => (w : ZMod p))
  have hinj : Set.InjOn (fun w : ℕ => (w : ZMod p)) (I : Set ℕ) := by
    intro w1 hw1 w2 hw2 heq
    have h1 : w1 < p := by have := (Finset.mem_Icc.mp hw1).2; omega
    have h2 : w2 < p := by have := (Finset.mem_Icc.mp hw2).2; omega
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
    exact hv
  have hImod_card : Imod.card = u + 1 := by
    rw [Finset.card_image_of_injOn hinj]
    simp only [I, Nat.card_Icc]
    omega
  have hlt_card : bad.card < Imod.card := by omega
  obtain ⟨z, hzI, hzbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  obtain ⟨w, hwI, rfl⟩ := Finset.mem_image.mp hzI
  have hw_lo : u ≤ w := (Finset.mem_Icc.mp hwI).1
  have hw_hi : w ≤ 2 * u := (Finset.mem_Icc.mp hwI).2
  refine ⟨w, hw_lo, hw_hi, by omega, by omega, fun β ⟨t, hβ⟩ h => ?_⟩
  rw [hPz_eval h β]
  have hmod_ev : PadicInt.toZMod ((Pz h).eval β) = (Fmod h).eval (w : ZMod p) := by
    have h1 := Polynomial.hom_eval₂ (Pz h) (RingHom.id ℤ_[p]) PadicInt.toZMod β
    simp only [Polynomial.eval₂_id, RingHom.comp_id] at h1
    rw [h1, ← Polynomial.eval_map]
    have hβmod : PadicInt.toZMod β = (w : ZMod p) := by
      rw [hβ, map_add, map_mul, map_natCast, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
    rw [hβmod]
  have hne : (Fmod h).eval (w : ZMod p) ≠ 0 := by
    intro h0
    apply hzbad
    rw [Finset.mem_biUnion]
    refine ⟨h, Finset.mem_univ h, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hFmod_mon h).ne_zero]
    exact h0
  rw [← hmod_ev] at hne
  exact (padicInt_val_zero_of_toZMod_ne_zero hne).2
noncomputable def evalVar2 {k : Type*} [CommRing k] (p0 lam : k) : Polynomial (Polynomial k) :=
  Polynomial.C (Polynomial.C p0 + Polynomial.C (lam ^ 2) * Polynomial.X) +
    Polynomial.C (Polynomial.C lam) * Polynomial.X
lemma evalVar2_eval {k : Type*} [CommRing k] (p0 lam c1 c2 : k) :
    ((evalVar2 p0 lam).map (Polynomial.evalRingHom c2)).eval c1 =
      p0 + c1 * lam + c2 * lam ^ 2 := by
  simp only [evalVar2, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  ring
noncomputable def evalLine {k : Type*} [CommRing k] (mu : k) (F : Polynomial (Polynomial k)) :
    Polynomial k :=
  F.eval (Polynomial.C (-mu) * Polynomial.X)
lemma evalLine_evalVar2 {k : Type*} [CommRing k] (p0 lam mu : k) :
    evalLine mu (evalVar2 p0 lam) =
      Polynomial.C p0 + Polynomial.C (lam * (lam - mu)) * Polynomial.X := by
  unfold evalLine evalVar2
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    map_sub, map_mul, map_neg, pow_two]
  ring
lemma poly_nonvanishing_stage
    (P0 : Polynomial ℚ) (hP0_0 : P0.eval 0 ≠ 0)
    (R : Finset (AlgebraicClosure ℚ))
    {ι : Type*} (W : Finset ι) (aOf : ι → ℕ) (Hof : ι → Polynomial ℚ)
    (ha_pos : ∀ w ∈ W, 1 ≤ aOf w)
    (hH_ne : ∀ w ∈ W, ∀ lam ∈ R, Polynomial.aeval lam (Hof w) ≠ 0) :
    ∃ Φ : Polynomial (Polynomial (AlgebraicClosure ℚ)), Φ ≠ 0 ∧
      ∀ c1 c2 : ℚ,
        ((Φ.map (Polynomial.evalRingHom (algebraMap ℚ (AlgebraicClosure ℚ) c2))).eval
          (algebraMap ℚ (AlgebraicClosure ℚ) c1)) ≠ 0 →
        let P : Polynomial ℚ := P0 + Polynomial.C c1 * Polynomial.X + Polynomial.C c2 * Polynomial.X ^ 2
        (∀ lam ∈ R, Polynomial.aeval lam P ≠ 0) ∧
        (∀ lam ∈ R, ∀ mu ∈ R, lam ≠ mu → ∀ w ∈ W,
          Polynomial.aeval lam (P ^ aOf w) * Polynomial.aeval mu (Hof w) ≠
            Polynomial.aeval mu (P ^ aOf w) * Polynomial.aeval lam (Hof w)) ∧
        (∀ lam ∈ R, ∀ w ∈ W,
          polyDerivNum lam
            ((P ^ aOf w).map (algebraMap ℚ (AlgebraicClosure ℚ)))
            ((Hof w).map (algebraMap ℚ (AlgebraicClosure ℚ))) ≠ 0) := by
  classical
  let k := AlgebraicClosure ℚ
  let evP0 : k → k := fun z => Polynomial.aeval z P0
  let evP0' : k → k := fun z => Polynomial.aeval z P0.derivative
  let evH : ι → k → k := fun w z => Polynomial.aeval z (Hof w)
  let evH' : ι → k → k := fun w z => Polynomial.aeval z (Hof w).derivative
  let f1 : k → Polynomial (Polynomial k) := fun lam => evalVar2 (evP0 lam) lam
  have hf1_ne : ∀ lam ∈ R, f1 lam ≠ 0 := by
    intro lam _
    by_cases h0 : lam = 0
    · subst h0
      intro hzero
      have hc := congrArg (fun F : Polynomial (Polynomial k) => (F.coeff 0).coeff 0) hzero
      simp only [f1, evalVar2, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_zero, mul_zero, add_zero, Polynomial.coeff_zero,
        zero_pow (by norm_num : 2 ≠ 0), map_zero, zero_mul] at hc
      have hne : evP0 0 ≠ 0 := by
        simp only [evP0, Polynomial.aeval_def, Polynomial.eval₂_at_zero,
          Polynomial.coeff_zero_eq_eval_zero]
        exact (_root_.map_ne_zero _).mpr hP0_0
      exact hne hc
    · intro hzero
      have hc := congrArg (fun F : Polynomial (Polynomial k) => (F.coeff 1).coeff 0) hzero
      simp [f1, evalVar2] at hc
      exact h0 hc
  let f2 : k → k → ι → Polynomial (Polynomial k) := fun lam mu w =>
    Polynomial.C (Polynomial.C (evH w mu)) * (evalVar2 (evP0 lam) lam) ^ aOf w -
      Polynomial.C (Polynomial.C (evH w lam)) * (evalVar2 (evP0 mu) mu) ^ aOf w
  have hf2_ne : ∀ lam ∈ R, ∀ mu ∈ R, lam ≠ mu → ∀ w ∈ W, f2 lam mu w ≠ 0 := by
    intro lam hlam mu hmu hne w hw hzero
    have hline_ne : ∀ (x y : k), x ∈ R → y ∈ R → x ≠ y → x ≠ 0 →
        evalLine y (f2 x y w) ≠ 0 := by
      intro x y hx hy hxy hx0
      have heq : evalLine y (f2 x y w) =
          Polynomial.C (evH w y) * (Polynomial.C (evP0 x) + Polynomial.C (x * (x - y)) * Polynomial.X) ^ aOf w -
          Polynomial.C (evH w x * (evP0 y) ^ aOf w) := by
        unfold evalLine f2
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
        have h1 : (evalVar2 (evP0 x) x).eval (Polynomial.C (-y) * Polynomial.X) =
            Polynomial.C (evP0 x) + Polynomial.C (x * (x - y)) * Polynomial.X :=
          evalLine_evalVar2 (evP0 x) x y
        have h2 : (evalVar2 (evP0 y) y).eval (Polynomial.C (-y) * Polynomial.X) =
            Polynomial.C (evP0 y) := by
          have := evalLine_evalVar2 (evP0 y) y y
          simpa [evalLine] using this
        rw [h1, h2, ← map_pow, ← map_mul]
      rw [heq]
      have hslope : x * (x - y) ≠ 0 := mul_ne_zero hx0 (sub_ne_zero.mpr hxy)
      have hHy : evH w y ≠ 0 := hH_ne w hw y hy
      have ha1 : 1 ≤ aOf w := ha_pos w hw
      intro h0
      have hcoeff := congrArg (fun g : Polynomial k => g.coeff (aOf w)) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_C, if_neg (by omega), sub_zero,
        Polynomial.coeff_C_mul] at hcoeff
      let lin : Polynomial k := Polynomial.C (evP0 x) + Polynomial.C (x * (x - y)) * Polynomial.X
      have hlin : lin.natDegree = 1 := by
        dsimp only [lin]
        rw [add_comm, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul hslope, Polynomial.natDegree_X]
      have hlc : lin.leadingCoeff = x * (x - y) := by
        rw [Polynomial.leadingCoeff, hlin]; simp [lin]
      have hpow_deg : (lin ^ aOf w).natDegree = aOf w := by
        rw [Polynomial.natDegree_pow, hlin, mul_one]
      have hpow_lc : (lin ^ aOf w).coeff (aOf w) = (x * (x - y)) ^ aOf w := by
        have h := Polynomial.leadingCoeff_pow lin (aOf w)
        rw [Polynomial.leadingCoeff, hpow_deg, hlc] at h
        exact h
      change evH w y * (lin ^ aOf w).coeff (aOf w) = 0 at hcoeff
      rw [hpow_lc] at hcoeff
      exact mul_ne_zero hHy (pow_ne_zero _ hslope) hcoeff
    by_cases hlam0 : lam = 0
    · have hmu0 : mu ≠ 0 := fun hm => hne (hlam0.trans hm.symm)
      have hneg : f2 mu lam w = -f2 lam mu w := by simp [f2]
      have h0 : f2 mu lam w = 0 := by rw [hneg, hzero, neg_zero]
      exact hline_ne mu lam hmu hlam hne.symm hmu0 (by simp [evalLine, h0])
    · exact hline_ne lam mu hlam hmu hne hlam0 (by simp [evalLine, hzero])
  let evalDerivVar2 : k → Polynomial (Polynomial k) := fun lam =>
    Polynomial.C (Polynomial.C (evP0' lam) + Polynomial.C (2 * lam) * Polynomial.X) + Polynomial.X
  let f3 : k → ι → Polynomial (Polynomial k) := fun lam w =>
    Polynomial.C (Polynomial.C ((aOf w : k) * evH w lam)) * evalDerivVar2 lam -
      Polynomial.C (Polynomial.C (evH' w lam)) * evalVar2 (evP0 lam) lam
  have hf3_ne : ∀ lam ∈ R, ∀ w ∈ W, f3 lam w ≠ 0 := by
    intro lam hlam w hw hzero
    have ha_ne : (aOf w : k) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ha_pos w hw; omega)
    have hH_l : evH w lam ≠ 0 := hH_ne w hw lam hlam
    by_cases hlam0 : lam = 0
    · subst hlam0
      have hc := congrArg (fun F : Polynomial (Polynomial k) => (F.coeff 1).coeff 0) hzero
      simp only [f3, evalDerivVar2, evalVar2, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X, one_ne_zero, ↓reduceIte,
        zero_add, mul_one, mul_zero, zero_mul, sub_zero, Polynomial.coeff_zero, Polynomial.coeff_C_zero,
        map_zero] at hc
      exact mul_ne_zero ha_ne hH_l hc
    · have hev : evalLine lam (f3 lam w) =
          Polynomial.C ((aOf w : k) * evH w lam * evP0' lam - evH' w lam * evP0 lam) +
          Polynomial.C ((aOf w : k) * evH w lam * lam) * Polynomial.X := by
        unfold evalLine f3 evalDerivVar2
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_X]
        have h2 : (evalVar2 (evP0 lam) lam).eval (Polynomial.C (-lam) * Polynomial.X) =
            Polynomial.C (evP0 lam) := by
          have := evalLine_evalVar2 (evP0 lam) lam lam
          simpa [evalLine] using this
        rw [h2]
        simp only [map_sub, map_mul, map_neg, map_ofNat]
        ring
      have h0 : evalLine lam (f3 lam w) = 0 := by simp [evalLine, hzero]
      rw [hev] at h0
      have hc := congrArg (fun g : Polynomial k => g.coeff 1) h0
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, one_ne_zero, ↓reduceIte, zero_add,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one, Polynomial.coeff_zero] at hc
      exact mul_ne_zero (mul_ne_zero ha_ne hH_l) hlam0 hc
  let Φ1 : Polynomial (Polynomial k) := ∏ lam ∈ R, f1 lam
  let Φ2 : Polynomial (Polynomial k) :=
    ∏ lam ∈ R, ∏ mu ∈ R.erase lam, ∏ w ∈ W, f2 lam mu w
  let Φ3 : Polynomial (Polynomial k) := ∏ lam ∈ R, ∏ w ∈ W, f3 lam w
  let Φ : Polynomial (Polynomial k) := Φ1 * Φ2 * Φ3
  have hΦ1 : Φ1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun lam hlam => hf1_ne lam hlam
  have hΦ2 : Φ2 ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun lam hlam =>
      Finset.prod_ne_zero_iff.mpr fun mu hmu =>
        Finset.prod_ne_zero_iff.mpr fun w hw => ?_
    exact hf2_ne lam hlam mu (Finset.mem_of_mem_erase hmu) (Finset.ne_of_mem_erase hmu).symm w hw
  have hΦ3 : Φ3 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun lam hlam =>
      Finset.prod_ne_zero_iff.mpr fun w hw => hf3_ne lam hlam w hw
  refine ⟨Φ, mul_ne_zero (mul_ne_zero hΦ1 hΦ2) hΦ3, fun c1 c2 hΦ_ev => ?_⟩
  let c1k : k := algebraMap ℚ k c1
  let c2k : k := algebraMap ℚ k c2
  let evalPt : Polynomial (Polynomial k) →+* k :=
    (Polynomial.evalRingHom c1k).comp (Polynomial.mapRingHom (Polynomial.evalRingHom c2k))
  have hΦ_ev' : evalPt Φ ≠ 0 := hΦ_ev
  have hΦ1_ev : evalPt Φ1 ≠ 0 := fun h => hΦ_ev' (by simp [Φ, map_mul, h])
  have hΦ2_ev : evalPt Φ2 ≠ 0 := fun h => hΦ_ev' (by simp [Φ, map_mul, h])
  have hΦ3_ev : evalPt Φ3 ≠ 0 := fun h => hΦ_ev' (by simp [Φ, map_mul, h])
  dsimp only
  let P : Polynomial ℚ := P0 + Polynomial.C c1 * Polynomial.X + Polynomial.C c2 * Polynomial.X ^ 2
  have hP_eval : ∀ lam : k, Polynomial.aeval lam P = evP0 lam + c1k * lam + c2k * lam ^ 2 := by
    intro lam
    simp [P, evP0, c1k, c2k, map_add, map_mul, map_pow]
  have hP'_eval : ∀ lam : k, Polynomial.aeval lam P.derivative = evP0' lam + c1k + 2 * c2k * lam := by
    intro lam
    have hd : P.derivative = P0.derivative + Polynomial.C c1 + Polynomial.C (2 * c2) * Polynomial.X := by
      simp only [P, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, Polynomial.derivative_X, mul_one, Polynomial.derivative_X_pow]
      simp only [Nat.cast_ofNat, pow_one, map_mul, map_ofNat]
      ring
    rw [hd]
    simp [evP0', c1k, c2k, map_add, map_mul]
  have hf1_ev : ∀ lam ∈ R, Polynomial.aeval lam P ≠ 0 := by
    intro lam hlam
    rw [map_prod] at hΦ1_ev
    have hne := (Finset.prod_ne_zero_iff.mp hΦ1_ev) lam hlam
    have heq : evalPt (f1 lam) = Polynomial.aeval lam P := by
      simp only [evalPt, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom, f1]
      rw [evalVar2_eval, hP_eval]
    rwa [heq] at hne
  refine ⟨hf1_ev, ?_, ?_⟩
  · intro lam hlam mu hmu hne w hw
    rw [map_prod] at hΦ2_ev
    have h1 := (Finset.prod_ne_zero_iff.mp hΦ2_ev) lam hlam
    rw [map_prod] at h1
    have h2 := (Finset.prod_ne_zero_iff.mp h1) mu (Finset.mem_erase.mpr ⟨hne.symm, hmu⟩)
    rw [map_prod] at h2
    have h3 := (Finset.prod_ne_zero_iff.mp h2) w hw
    have heq : evalPt (f2 lam mu w) =
        Polynomial.aeval lam (P ^ aOf w) * Polynomial.aeval mu (Hof w) -
          Polynomial.aeval mu (P ^ aOf w) * Polynomial.aeval lam (Hof w) := by
      simp only [evalPt, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom,
        f2, map_sub, map_mul, map_pow, Polynomial.map_C, Polynomial.eval_C]
      rw [evalVar2_eval, evalVar2_eval, ← hP_eval, ← hP_eval]
      simp only [evH, map_pow]; ring
    rw [heq] at h3
    exact sub_ne_zero.mp h3
  · intro lam hlam w hw
    rw [map_prod] at hΦ3_ev
    have h1 := (Finset.prod_ne_zero_iff.mp hΦ3_ev) lam hlam
    rw [map_prod] at h1
    have h2 := (Finset.prod_ne_zero_iff.mp h1) w hw
    have heq : evalPt (f3 lam w) =
        (aOf w : k) * Polynomial.aeval lam (Hof w) * Polynomial.aeval lam P.derivative -
          Polynomial.aeval lam (Hof w).derivative * Polynomial.aeval lam P := by
      simp only [evalPt, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom,
        f3, evalDerivVar2, map_sub, map_mul, map_add, Polynomial.map_C, Polynomial.eval_C,
        Polynomial.map_X, Polynomial.eval_X]
      rw [evalVar2_eval, ← hP_eval, hP'_eval]
      simp only [evH, evH']; ring
    rw [heq] at h2
    unfold polyDerivNum
    have hPm : (P ^ aOf w).map (algebraMap ℚ (AlgebraicClosure ℚ)) =
        (P.map (algebraMap ℚ (AlgebraicClosure ℚ))) ^ aOf w :=
      map_pow (Polynomial.mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ))) P (aOf w)
    rw [hPm, Polynomial.derivative_pow]
    have hevP : (P.map (algebraMap ℚ (AlgebraicClosure ℚ))).eval lam = Polynomial.aeval lam P := by
      rw [Polynomial.eval_map, Polynomial.aeval_def]
    have hevP' : (P.map (algebraMap ℚ (AlgebraicClosure ℚ))).derivative.eval lam =
        Polynomial.aeval lam P.derivative := by
      rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.aeval_def]
    have hevH : ((Hof w).map (algebraMap ℚ (AlgebraicClosure ℚ))).eval lam =
        Polynomial.aeval lam (Hof w) := by
      rw [Polynomial.eval_map, Polynomial.aeval_def]
    have hevH' : ((Hof w).map (algebraMap ℚ (AlgebraicClosure ℚ))).derivative.eval lam =
        Polynomial.aeval lam (Hof w).derivative := by
      rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.aeval_def]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_natCast]
    rw [hevP, hevP', hevH, hevH']
    have ha1 : 1 ≤ aOf w := ha_pos w hw
    have hpow_split : Polynomial.aeval lam P ^ aOf w =
        Polynomial.aeval lam P ^ (aOf w - 1) * Polynomial.aeval lam P := by
      rw [← pow_succ, Nat.sub_add_cancel ha1]
    have hfact : (aOf w : k) * Polynomial.aeval lam P ^ (aOf w - 1) * Polynomial.aeval lam P.derivative *
          Polynomial.aeval lam (Hof w) -
          Polynomial.aeval lam P ^ aOf w * Polynomial.aeval lam (Hof w).derivative =
        Polynomial.aeval lam P ^ (aOf w - 1) *
          ((aOf w : k) * Polynomial.aeval lam (Hof w) * Polynomial.aeval lam P.derivative -
            Polynomial.aeval lam (Hof w).derivative * Polynomial.aeval lam P) := by
      rw [hpow_split]; ring
    rw [hfact]
    exact mul_ne_zero (pow_ne_zero _ (hf1_ev lam hlam)) h2
end B
end OMA.P_arxiv_2611_31549

namespace OMA.P_arxiv_2611_31549
namespace B
open Polynomial RatFunc
lemma exists_int_approx_padicInt {p : ℕ} [Fact p.Prime] (z : ℤ_[p]) (e : ℕ) :
    ∃ r : ℤ, ((z : ℚ_[p]) - (r : ℚ_[p])) = 0 ∨ (e : ℤ) ≤ ((z : ℚ_[p]) - (r : ℚ_[p])).valuation := by
  let a : ℕ := (PadicInt.toZModPow e z).val
  refine ⟨(a : ℤ), ?_⟩
  have hmod : PadicInt.toZModPow e (z - (a : ℤ_[p])) = 0 := by
    rw [map_sub, map_natCast]
    have ha : ((a : ZMod (p ^ e))) = PadicInt.toZModPow e z := ZMod.natCast_zmod_val _
    rw [ha, sub_self]
  have hmem : z - (a : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ e} := by
    rw [← PadicInt.ker_toZModPow e]
    exact hmod
  have hnorm : ‖(z - (a : ℤ_[p]) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(e : ℤ)) :=
    (PadicInt.norm_le_pow_iff_mem_span_pow (z - (a : ℤ_[p])) e).mpr hmem
  by_cases h0 : (z : ℚ_[p]) - ((a : ℤ) : ℚ_[p]) = 0
  · left; exact h0
  · right
    have hnorm' : ‖(z : ℚ_[p]) - ((a : ℤ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(e : ℤ)) := by
      change ‖((z - (a : ℤ_[p]) : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(e : ℤ)) at hnorm
      simpa using hnorm
    rw [Padic.norm_eq_zpow_neg_valuation h0] at hnorm'
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hle := (zpow_le_zpow_iff_right₀ hp1).mp hnorm'
    omega
lemma rational_coeff_choice
    {d : ℕ} (hd : 5 ≤ d)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓS : ℓ ∉ S)
    (N : ℕ → ℕ) (hN_pos : ∀ p ∈ S, 0 < N p) (hN_dvd : ∀ p ∈ S, (ℓ - 1) ∣ N p)
    (cp : ∀ p (hp : p ∈ S), haveI : Fact p.Prime := ⟨hS p hp⟩; Fin (d - 1) → ℚ_[p])
    (kp : ℕ → ℕ)
    (R : Finset (AlgebraicClosure ℚ))
    {ι : Type*} (W : Finset ι) (aOf : ι → ℕ) (Hof : ι → Polynomial ℚ)
    (ha_pos : ∀ w ∈ W, 1 ≤ aOf w)
    (hH_ne : ∀ w ∈ W, ∀ lam ∈ R, Polynomial.aeval lam (Hof w) ≠ 0) :
    let C0 : ℚ := (-1 : ℚ) ^ d * ∏ p ∈ S, ((p : ℚ) ^ (N p))⁻¹
    ∃ P : Polynomial ℚ,
      P.Monic ∧ P.natDegree = d ∧ P.eval 0 = C0 ∧ Irreducible P ∧
      (∀ (p : ℕ) (hp : p.Prime), p ∉ S →
        haveI : Fact p.Prime := ⟨hp⟩
        (∀ j, 0 ≤ ((P.coeff j : ℚ) : ℚ_[p]).valuation) ∧
        ((P.eval 0 : ℚ) : ℚ_[p]).valuation = 0) ∧
      (∀ p (hp : p ∈ S),
        haveI : Fact p.Prime := ⟨hS p hp⟩
        ∀ j : Fin (d - 1),
          ((P.coeff (j.1 + 1) : ℚ) : ℚ_[p]) - cp p hp j = 0 ∨
            (kp p : ℤ) ≤ (((P.coeff (j.1 + 1) : ℚ) : ℚ_[p]) - cp p hp j).valuation) ∧
      (haveI : Fact ℓ.Prime := ⟨hℓ⟩
        ∀ z : ℤ_[ℓ], PadicInt.toZMod z ≠ 1 → (Polynomial.aeval (z : ℚ_[ℓ]) P).valuation = 0) ∧
      (∀ lam ∈ R, Polynomial.aeval lam P ≠ 0) ∧
      (∀ lam ∈ R, ∀ mu ∈ R, lam ≠ mu → ∀ w ∈ W,
        Polynomial.aeval lam (P ^ aOf w) * Polynomial.aeval mu (Hof w) ≠
          Polynomial.aeval mu (P ^ aOf w) * Polynomial.aeval lam (Hof w)) ∧
      (∀ lam ∈ R, ∀ w ∈ W,
        polyDerivNum lam
          ((P ^ aOf w).map (algebraMap ℚ (AlgebraicClosure ℚ)))
          ((Hof w).map (algebraMap ℚ (AlgebraicClosure ℚ))) ≠ 0) := by
  classical
  dsimp only
  let C0 : ℚ := (-1 : ℚ) ^ d * ∏ p ∈ S, ((p : ℚ) ^ (N p))⁻¹
  have hC0_ne : C0 ≠ 0 := by
    apply mul_ne_zero (pow_ne_zero d (by norm_num))
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    exact inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (hS p hp).ne_zero))
  have hex_eb : ∀ p (hp : p ∈ S), ∃ e : ℕ, N p ≤ e ∧
      ∀ j : Fin (d - 1),
        haveI : Fact p.Prime := ⟨hS p hp⟩
        0 ≤ ((p : ℚ_[p]) ^ e * cp p hp j).valuation := by
    intro p hp
    haveI : Fact p.Prime := ⟨hS p hp⟩
    let M : ℕ := Finset.univ.sup fun j : Fin (d - 1) => (-(cp p hp j).valuation).toNat
    refine ⟨max (N p) M, le_max_left _ _, fun j => ?_⟩
    by_cases hcj : cp p hp j = 0
    · simp [hcj]
    · have hp0 : (p : ℚ_[p]) ^ max (N p) M ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (hS p hp).ne_zero)
      rw [Padic.valuation_mul hp0 hcj, padic_val_p_pow]
      have hle : (-(cp p hp j).valuation).toNat ≤ M :=
        Finset.le_sup (f := fun j : Fin (d - 1) => (-(cp p hp j).valuation).toNat) (Finset.mem_univ j)
      omega
  choose eb heb_ge heb_int using hex_eb
  let b : ℕ := ∏ p ∈ S, p ^ (if hp : p ∈ S then eb p hp else 0)
  have hb_pos : 0 < b := Finset.prod_pos fun p hp => pow_pos (hS p hp).pos _
  have hℓb : ¬ (ℓ ∣ b) := by
    intro hdvd
    have hprime := (Nat.Prime.prime hℓ)
    obtain ⟨p, hpS, hp_dvd⟩ := hprime.dvd_finset_prod_iff _ |>.mp hdvd
    have hlp : ℓ ∣ p := hℓ.dvd_of_dvd_pow hp_dvd
    have heq : ℓ = p := ((Nat.dvd_prime (hS p hpS)).mp hlp).resolve_left hℓ.ne_one
    exact hℓS (heq ▸ hpS)
  let bC0 : ℤ := (-1 : ℤ) ^ d * ∏ p ∈ S, (p : ℤ) ^ ((if hp : p ∈ S then eb p hp else 0) - N p)
  have hbC0_eq : (b : ℚ) * C0 = (bC0 : ℚ) := by
    dsimp only [b, C0, bC0]
    push_cast
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    simp only [hp, ↓reduceDIte]
    have hle := heb_ge p hp
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hS p hp).ne_zero
    exact (pow_sub₀ (p : ℚ) hp0 hle).symm
  have hbC0_mod_ℓ : (ℓ : ℤ) ∣ (bC0 - (b : ℤ) * (-1 : ℤ) ^ d) := by
    have hfermat : ∀ p ∈ S, ((p : ZMod ℓ) ^ (N p)) = 1 := by
      intro p hp
      haveI : Fact ℓ.Prime := ⟨hℓ⟩
      have hne : (p : ZMod ℓ) ≠ 0 := by
        intro h0
        have hdvd : ℓ ∣ p := (ZMod.natCast_eq_zero_iff p ℓ).mp h0
        have heq : ℓ = p := ((Nat.dvd_prime (hS p hp)).mp hdvd).resolve_left hℓ.ne_one
        exact hℓS (heq ▸ hp)
      obtain ⟨t, ht⟩ := hN_dvd p hp
      rw [ht, pow_mul, ZMod.pow_card_sub_one_eq_one hne, one_pow]
    have hmod_zmod : (bC0 : ZMod ℓ) = ((b : ℤ) * (-1 : ℤ) ^ d : ZMod ℓ) := by
      dsimp only [bC0, b]
      push_cast
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      simp only [hp, ↓reduceDIte]
      have hle := heb_ge p hp
      have h1 : (p : ZMod ℓ) ^ (eb p hp - N p) * (p : ZMod ℓ) ^ (N p) = (p : ZMod ℓ) ^ (eb p hp) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hfermat p hp, mul_one] at h1
      exact h1
    have hsub0 : ((bC0 - (b : ℤ) * (-1 : ℤ) ^ d : ℤ) : ZMod ℓ) = 0 := by
      rw [Int.cast_sub, hmod_zmod, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_neg,
        Int.cast_one, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp hsub0
  let ybin : ℕ → ℤ := fun j => ((Polynomial.X - Polynomial.C (1 : ℤ)) ^ d).coeff j
  have hybin_sum : (1 : ℤ) + (∑ j : Fin (d - 1), ybin (j.1 + 1)) + (-1 : ℤ) ^ d = 0 := by
    have hdeg : ((Polynomial.X - Polynomial.C (1 : ℤ)) ^ d).natDegree = d := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have hd_coeff : ((Polynomial.X - Polynomial.C (1 : ℤ)) ^ d).coeff d = 1 := by
      have hmon : ((Polynomial.X - Polynomial.C (1 : ℤ)) ^ d).Monic :=
        (Polynomial.monic_X_sub_C 1).pow d
      have h1 := hmon.leadingCoeff
      rw [Polynomial.leadingCoeff, hdeg] at h1
      exact h1
    have h0_coeff : ((Polynomial.X - Polynomial.C (1 : ℤ)) ^ d).coeff 0 = (-1 : ℤ) ^ d := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, zero_sub]
    have hmid : (∑ k ∈ Finset.range (d - 1), ((Polynomial.X - Polynomial.C (1 : ℤ)) ^ d).coeff (k + 1)) =
        ∑ j : Fin (d - 1), ybin (j.1 + 1) := by
      rw [← Fin.sum_univ_eq_sum_range]
    have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
    have hsum_split : (∑ k ∈ Finset.range d, ((Polynomial.X - Polynomial.C (1 : ℤ)) ^ d).coeff k) =
        (-1 : ℤ) ^ d + ∑ j : Fin (d - 1), ybin (j.1 + 1) := by
      have hr : Finset.range d = Finset.range (d - 1 + 1) := by rw [hd_eq]
      rw [hr, Finset.sum_range_succ', h0_coeff, hmid, add_comm]
    have hev2 : ((Polynomial.X - Polynomial.C (1 : ℤ)) ^ d).eval 1 = 0 := by
      simp [zero_pow (by omega : d ≠ 0)]
    rw [Polynomial.eval_eq_sum_range, hdeg] at hev2
    simp only [one_pow, mul_one] at hev2
    rw [Finset.sum_range_succ, hd_coeff, hsum_split] at hev2
    linarith
  have ⟨q0, hq0⟩ := hbC0_mod_ℓ
  let xEll : Fin (d - 1) → ℤ := fun j =>
    if j.1 = 0 then (b : ℤ) * ybin 1 + (ℓ : ℤ) * (1 - q0)
    else (b : ℤ) * ybin (j.1 + 1)
  have hxEll_mod : ∀ j : Fin (d - 1), (ℓ : ℤ) ∣ (xEll j - (b : ℤ) * ybin (j.1 + 1)) := by
    intro j
    by_cases hj0 : j.1 = 0
    · simp only [xEll, hj0, ↓reduceIte, zero_add, add_sub_cancel_left]
      exact dvd_mul_right _ _
    · simp [xEll, hj0]
  have hxEll_sum : (b : ℤ) + (∑ j : Fin (d - 1), xEll j) + bC0 = (ℓ : ℤ) := by
    have h0mem : (⟨0, by omega⟩ : Fin (d - 1)) ∈ Finset.univ := Finset.mem_univ _
    have hsum_diff : (∑ j : Fin (d - 1), xEll j) - (∑ j : Fin (d - 1), (b : ℤ) * ybin (j.1 + 1)) =
        (ℓ : ℤ) * (1 - q0) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (⟨0, by omega⟩ : Fin (d - 1))]
      · simp [xEll]
      · intro j _ hne
        have hj0 : j.1 ≠ 0 := fun h => hne (Fin.ext h)
        simp [xEll, hj0]
      · intro h; exact absurd h0mem h
    have hmul0 : (b : ℤ) * ((1 : ℤ) + (∑ j : Fin (d - 1), ybin (j.1 + 1)) + (-1 : ℤ) ^ d) = 0 := by
      rw [hybin_sum, mul_zero]
    rw [mul_add, mul_add, mul_one, Finset.mul_sum] at hmul0
    linarith
  have hbc_int : ∀ p (hp : p ∈ S) (j : Fin (d - 1)),
      haveI : Fact p.Prime := ⟨hS p hp⟩
      0 ≤ ((b : ℚ_[p]) * cp p hp j).valuation := by
    intro p hp j
    haveI : Fact p.Prime := ⟨hS p hp⟩
    have hdvd : p ^ eb p hp ∣ b := by
      have h := Finset.dvd_prod_of_mem (fun q => q ^ (if hq : q ∈ S then eb q hq else 0)) hp
      simpa [b, hp] using h
    obtain ⟨m, hm⟩ := hdvd
    have hmul : (b : ℚ_[p]) * cp p hp j = (m : ℚ_[p]) * ((p : ℚ_[p]) ^ eb p hp * cp p hp j) := by
      rw [hm]; push_cast; ring
    rw [hmul]
    by_cases h1 : (m : ℚ_[p]) = 0
    · simp [h1]
    by_cases h2 : (p : ℚ_[p]) ^ eb p hp * cp p hp j = 0
    · simp [h2]
    rw [Padic.valuation_mul h1 h2]
    have hm0 : 0 ≤ (m : ℚ_[p]).valuation := by
      have := padic_val_intCast_nonneg (p := p) (m : ℤ); simpa using this
    have hc0 := heb_int p hp j
    omega
  have hex_r : ∀ (j : Fin (d - 1)) (p : ℕ),
      ∃ r : ℤ, ∀ (hp : p ∈ S),
        haveI : Fact p.Prime := ⟨hS p hp⟩
        ((b : ℚ_[p]) * cp p hp j - (r : ℚ_[p])) = 0 ∨
          ((kp p + eb p hp : ℕ) : ℤ) ≤ ((b : ℚ_[p]) * cp p hp j - (r : ℚ_[p])).valuation := by
    intro j p
    by_cases hp : p ∈ S
    · haveI : Fact p.Prime := ⟨hS p hp⟩
      obtain ⟨z, hz⟩ := padic_mem_padicInt_of_val_nonneg (hbc_int p hp j)
      obtain ⟨r, hr⟩ := exists_int_approx_padicInt z (kp p + eb p hp)
      refine ⟨r, fun _ => ?_⟩
      simpa [hz] using hr
    · exact ⟨0, fun h => absurd h hp⟩
  choose rTarget hrTarget using hex_r
  let S' : Finset ℕ := insert ℓ S
  have hS' : ∀ p ∈ S', p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpS
    · exact hℓ
    · exact hS p hpS
  let eMod : ℕ → ℕ := fun p => if hp : p ∈ S then kp p + eb p hp else 2
  let rMod : Fin (d - 1) → ℕ → ℤ := fun j p => if p = ℓ then xEll j else rTarget j p
  have hex_crt : ∀ j : Fin (d - 1), ∃ x0 : ℤ,
      ((ℓ : ℤ) ^ 2) ∣ (x0 - xEll j) ∧
      ∀ p (hp : p ∈ S), ((p : ℤ) ^ (kp p + eb p hp)) ∣ (x0 - rTarget j p) := by
    intro j
    obtain ⟨x0, hx0⟩ := exists_int_crt S' hS' eMod (rMod j)
    refine ⟨x0, ?_, ?_⟩
    · have h1 := hx0 ℓ (Finset.mem_insert_self ℓ S)
      simpa [eMod, rMod, hℓS] using h1
    · intro p hp
      have hpne : p ≠ ℓ := fun h => hℓS (h ▸ hp)
      have h1 := hx0 p (Finset.mem_insert_of_mem hp)
      simpa [eMod, rMod, hp, hpne] using h1
  choose xBase hxBase_ℓ hxBase_S using hex_crt
  let M : ℤ := ((ℓ ^ 2 * ∏ p ∈ S, p ^ (if hp : p ∈ S then kp p + eb p hp else 0) : ℕ) : ℤ)
  have hM_ne : M ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    apply mul_ne_zero (pow_ne_zero 2 hℓ.ne_zero)
    exact Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hS p hp).ne_zero
  let P0 : Polynomial ℚ :=
    Polynomial.X ^ d +
      (∑ j ∈ (Finset.univ : Finset (Fin (d - 1))).filter (fun j => 2 ≤ j.1),
        Polynomial.C ((xBase j : ℚ) / (b : ℚ)) * Polynomial.X ^ (j.1 + 1)) +
      Polynomial.C C0
  have hP0_eval0 : P0.eval 0 = C0 := by
    simp only [P0, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_finset_sum, Polynomial.eval_mul]
    rw [zero_pow (by omega : d ≠ 0), zero_add]
    have hsum0 : (∑ j ∈ Finset.filter (fun j : Fin (d - 1) => 2 ≤ j.1) Finset.univ,
        (xBase j : ℚ) / (b : ℚ) * (0 : ℚ) ^ (j.1 + 1)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [zero_pow (Nat.succ_ne_zero _), mul_zero]
    rw [hsum0, zero_add]
  have hP0_0 : P0.eval 0 ≠ 0 := hP0_eval0.symm ▸ hC0_ne
  obtain ⟨Φ, hΦ_ne, hΦ_prop⟩ := poly_nonvanishing_stage P0 hP0_0 R W aOf Hof ha_pos hH_ne
  let j0 : Fin (d - 1) := ⟨0, by omega⟩
  let j1 : Fin (d - 1) := ⟨1, by omega⟩
  obtain ⟨n1, n2, hn12⟩ := exists_arith_prog_eval2_ne_zero Φ hΦ_ne (xBase j0) (xBase j1) M hM_ne b hb_pos.ne'
  let xFinal : Fin (d - 1) → ℤ := fun j =>
    if j = j0 then xBase j0 + M * n1
    else if j = j1 then xBase j1 + M * n2
    else xBase j
  let c1 : ℚ := (xFinal j0 : ℚ) / (b : ℚ)
  let c2 : ℚ := (xFinal j1 : ℚ) / (b : ℚ)
  let P : Polynomial ℚ := P0 + Polynomial.C c1 * Polynomial.X + Polynomial.C c2 * Polynomial.X ^ 2
  have hc1_eq : c1 = ((xBase j0 + M * n1 : ℤ) : ℚ) / (b : ℚ) := by simp [c1, xFinal]
  have hc2_eq : c2 = ((xBase j1 + M * n2 : ℤ) : ℚ) / (b : ℚ) := by
    have hj10 : j1 ≠ j0 := by intro h; have := congrArg Fin.val h; norm_num [j0, j1] at this
    simp [c2, xFinal, hj10]
  have hP_nonvan := hΦ_prop c1 c2 (by rw [hc1_eq, hc2_eq]; exact hn12)
  have hP_form : P = Polynomial.X ^ d +
      (∑ j : Fin (d - 1), Polynomial.C ((xFinal j : ℚ) / (b : ℚ)) * Polynomial.X ^ (j.1 + 1)) +
      Polynomial.C C0 := by
    have hsplit : (∑ j : Fin (d - 1), Polynomial.C ((xFinal j : ℚ) / (b : ℚ)) * Polynomial.X ^ (j.1 + 1)) =
        Polynomial.C c1 * Polynomial.X + Polynomial.C c2 * Polynomial.X ^ 2 +
        ∑ j ∈ (Finset.univ : Finset (Fin (d - 1))).filter (fun j => 2 ≤ j.1),
          Polynomial.C ((xBase j : ℚ) / (b : ℚ)) * Polynomial.X ^ (j.1 + 1) := by
      have hdisj : (Finset.univ : Finset (Fin (d - 1))) =
          insert j0 (insert j1 ((Finset.univ : Finset (Fin (d - 1))).filter (fun j => 2 ≤ j.1))) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
        by_cases h0 : j.1 = 0
        · left; exact Fin.ext h0
        · by_cases h1 : j.1 = 1
          · right; left; exact Fin.ext h1
          · right; right; omega
      have hj0_not : j0 ∉ insert j1 ((Finset.univ : Finset (Fin (d - 1))).filter (fun j => 2 ≤ j.1)) := by
        simp [j0, j1, Fin.ext_iff]
      have hj1_not : j1 ∉ (Finset.univ : Finset (Fin (d - 1))).filter (fun j => 2 ≤ j.1) := by
        simp [j1]
      conv_lhs => rw [hdisj]
      rw [Finset.sum_insert hj0_not, Finset.sum_insert hj1_not]
      have hrest : (∑ j ∈ Finset.filter (fun j : Fin (d - 1) => 2 ≤ j.1) Finset.univ,
            Polynomial.C ((xFinal j : ℚ) / (b : ℚ)) * Polynomial.X ^ (j.1 + 1)) =
          ∑ j ∈ Finset.filter (fun j : Fin (d - 1) => 2 ≤ j.1) Finset.univ,
            Polynomial.C ((xBase j : ℚ) / (b : ℚ)) * Polynomial.X ^ (j.1 + 1) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj2 : 2 ≤ j.1 := (Finset.mem_filter.mp hj).2
        have hne0 : j ≠ j0 := fun h => by subst h; simp [j0] at hj2
        have hne1 : j ≠ j1 := fun h => by subst h; simp [j1] at hj2
        simp [xFinal, hne0, hne1]
      rw [hrest]
      have hj0v : j0.1 + 1 = 1 := rfl
      have hj1v : j1.1 + 1 = 2 := rfl
      rw [hj0v, hj1v, pow_one, ← add_assoc]
    dsimp only [P, P0]
    rw [hsplit]; ring
  have hP_coeff : ∀ k : ℕ, P.coeff k =
      if k = d then 1
      else if hk : 1 ≤ k ∧ k ≤ d - 1 then (xFinal ⟨k - 1, by omega⟩ : ℚ) / (b : ℚ)
      else if k = 0 then C0
      else 0 := by
    intro k
    rw [hP_form]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hkd : k = d
    · rw [hkd]
      have h0 : d ≠ 0 := by omega
      have hsum0 : (∑ j : Fin (d - 1), if d = j.1 + 1 then (xFinal j : ℚ) / (b : ℚ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => if_neg (by have := j.2; omega)
      simp [h0, hsum0]
    · by_cases hmid : 1 ≤ k ∧ k ≤ d - 1
      · have h0 : k ≠ 0 := by omega
        have hsum : (∑ j : Fin (d - 1), if k = j.1 + 1 then (xFinal j : ℚ) / (b : ℚ) else 0) =
            (xFinal ⟨k - 1, by omega⟩ : ℚ) / (b : ℚ) := by
          rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin (d - 1))]
          · simp [Nat.sub_add_cancel hmid.1]
          · intro j _ hne
            refine if_neg fun heq => hne (Fin.ext (by dsimp only; omega))
          · intro h; exact absurd (Finset.mem_univ _) h
        simp [hkd, hmid, h0, hsum]
      · by_cases hk0 : k = 0
        · rw [hk0]
          have hsum0 : (∑ j : Fin (d - 1), if 0 = j.1 + 1 then (xFinal j : ℚ) / (b : ℚ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ => if_neg (by omega)
          have h1 : (0 : ℕ) ≠ d := by omega
          have h2 : ¬ (1 ≤ (0 : ℕ) ∧ (0 : ℕ) ≤ d - 1) := by omega
          simp [h1, h2, hsum0]
        · have hsum0 : (∑ j : Fin (d - 1), if k = j.1 + 1 then (xFinal j : ℚ) / (b : ℚ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ => if_neg (by have := j.2; omega)
          simp [hkd, hmid, hk0, hsum0]
  have hP_deg : P.natDegree = d := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rw [hP_coeff k]
      have h1 : k ≠ d := by omega
      have h2 : ¬ (1 ≤ k ∧ k ≤ d - 1) := by omega
      have h3 : k ≠ 0 := by omega
      simp [h1, h2, h3]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hP_coeff d]; simp
  have hP_monic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg, hP_coeff d]; simp
  have hP_eval0 : P.eval 0 = C0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hP_coeff 0]
    have h1 : (0 : ℕ) ≠ d := by omega
    have h2 : ¬ (1 ≤ (0 : ℕ) ∧ (0 : ℕ) ≤ d - 1) := by omega
    simp [h1, h2]
  have hxFinal_ℓ : ∀ j : Fin (d - 1), ((ℓ : ℤ) ^ 2) ∣ (xFinal j - xEll j) := by
    intro j
    have hℓM : ((ℓ : ℤ) ^ 2) ∣ M := by
      dsimp only [M]; push_cast; exact dvd_mul_right _ _
    by_cases h0 : j = j0
    · subst h0
      have hsub : xFinal j0 - xEll j0 = (xBase j0 - xEll j0) + M * n1 := by simp [xFinal]; ring
      rw [hsub]; exact dvd_add (hxBase_ℓ j0) (dvd_mul_of_dvd_left hℓM _)
    · by_cases h1 : j = j1
      · subst h1
        have hsub : xFinal j1 - xEll j1 = (xBase j1 - xEll j1) + M * n2 := by simp [xFinal, h0]; ring
        rw [hsub]; exact dvd_add (hxBase_ℓ j1) (dvd_mul_of_dvd_left hℓM _)
      · simpa [xFinal, h0, h1] using hxBase_ℓ j
  have hxFinal_S : ∀ j : Fin (d - 1), ∀ p (hp : p ∈ S),
      ((p : ℤ) ^ (kp p + eb p hp)) ∣ (xFinal j - rTarget j p) := by
    intro j p hp
    have hpM : ((p : ℤ) ^ (kp p + eb p hp)) ∣ M := by
      dsimp only [M]
      have hdvd_prod : p ^ (kp p + eb p hp) ∣ ∏ q ∈ S, q ^ (if hq : q ∈ S then kp q + eb q hq else 0) := by
        have h := Finset.dvd_prod_of_mem (fun q => q ^ (if hq : q ∈ S then kp q + eb q hq else 0)) hp
        simpa [hp] using h
      exact_mod_cast dvd_mul_of_dvd_right hdvd_prod (ℓ ^ 2)
    by_cases h0 : j = j0
    · subst h0
      have hsub : xFinal j0 - rTarget j0 p = (xBase j0 - rTarget j0 p) + M * n1 := by simp [xFinal]; ring
      rw [hsub]; exact dvd_add (hxBase_S j0 p hp) (dvd_mul_of_dvd_left hpM _)
    · by_cases h1 : j = j1
      · subst h1
        have hsub : xFinal j1 - rTarget j1 p = (xBase j1 - rTarget j1 p) + M * n2 := by simp [xFinal, h0]; ring
        rw [hsub]; exact dvd_add (hxBase_S j1 p hp) (dvd_mul_of_dvd_left hpM _)
      · simpa [xFinal, h0, h1] using hxBase_S j p hp
  let Q : Polynomial ℤ :=
    Polynomial.C (b : ℤ) * Polynomial.X ^ d +
      (∑ j : Fin (d - 1), Polynomial.C (xFinal j) * Polynomial.X ^ (j.1 + 1)) +
      Polynomial.C bC0
  have hQ_c : ∀ j : ℕ, Q.coeff j =
      if j = d then (b : ℤ)
      else if hj : 1 ≤ j ∧ j ≤ d - 1 then xFinal ⟨j - 1, by omega⟩
      else if j = 0 then bC0
      else 0 := by
    intro j
    dsimp only [Q]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C,
      Polynomial.finsetSum_coeff]
    by_cases hjd : j = d
    · rw [hjd]
      have h0 : d ≠ 0 := by omega
      have hsum0 : (∑ k : Fin (d - 1), if d = k.1 + 1 then xFinal k else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => if_neg (by have := k.2; omega)
      simp [h0, hsum0]
    · by_cases hmid : 1 ≤ j ∧ j ≤ d - 1
      · have h0 : j ≠ 0 := by omega
        have hsum : (∑ k : Fin (d - 1), if j = k.1 + 1 then xFinal k else 0) =
            xFinal ⟨j - 1, by omega⟩ := by
          rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin (d - 1))]
          · simp [Nat.sub_add_cancel hmid.1]
          · intro k _ hne; exact if_neg fun heq => hne (Fin.ext (by dsimp only; omega))
          · intro h; exact absurd (Finset.mem_univ _) h
        simp [hjd, hmid, h0, hsum]
      · by_cases hj0 : j = 0
        · rw [hj0]
          have hsum0 : (∑ k : Fin (d - 1), if 0 = k.1 + 1 then xFinal k else 0) = 0 :=
            Finset.sum_eq_zero fun k _ => if_neg (by omega)
          have h1 : (0 : ℕ) ≠ d := by omega
          have h2 : ¬ (1 ≤ (0 : ℕ) ∧ (0 : ℕ) ≤ d - 1) := by omega
          simp [h1, h2, hsum0]
        · have hsum0 : (∑ k : Fin (d - 1), if j = k.1 + 1 then xFinal k else 0) = 0 :=
            Finset.sum_eq_zero fun k _ => if_neg (by have := k.2; omega)
          simp [hjd, hmid, hj0, hsum0]
  have hQ_map : (b : ℚ) • P = Q.map (Int.castRingHom ℚ) := by
    have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
    ext j
    rw [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_map, Int.coe_castRingHom,
      hP_coeff j, hQ_c j]
    by_cases hjd : j = d
    · simp [hjd]
    · by_cases hmid : 1 ≤ j ∧ j ≤ d - 1
      · simp [hjd, hmid, mul_div_cancel₀ _ hb0]
      · by_cases hj0 : j = 0
        · simp [hjd, hmid, hj0, hbC0_eq]
        · simp [hjd, hmid, hj0]
  have hQ_sub_bin : ∀ j, (ℓ : ℤ) ∣ (Q - Polynomial.C (b : ℤ) * (Polynomial.X - Polynomial.C (1 : ℤ)) ^ d).coeff j := by
    intro j
    have hcoeff_bin : (Polynomial.C (b : ℤ) * (Polynomial.X - Polynomial.C (1 : ℤ)) ^ d).coeff j =
        (b : ℤ) * ybin j := Polynomial.coeff_C_mul _
    rw [Polynomial.coeff_sub, hcoeff_bin, hQ_c j]
    by_cases hjd : j = d
    · rw [hjd]
      have hy : ybin d = 1 := by
        have hmon : ((Polynomial.X - Polynomial.C (1 : ℤ)) ^ d).Monic := (Polynomial.monic_X_sub_C 1).pow d
        have hdg : ((Polynomial.X - Polynomial.C (1 : ℤ)) ^ d).natDegree = d := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        have h1 := hmon.leadingCoeff
        rw [Polynomial.leadingCoeff, hdg] at h1
        exact h1
      simp [hy]
    · by_cases hmid : 1 ≤ j ∧ j ≤ d - 1
      · rw [if_neg hjd, dif_pos hmid]
        let jf : Fin (d - 1) := ⟨j - 1, by omega⟩
        have hjeq : jf.1 + 1 = j := Nat.sub_add_cancel hmid.1
        have h1 : (ℓ : ℤ) ∣ (xFinal jf - xEll jf) :=
          dvd_trans (dvd_pow_self (ℓ : ℤ) (by norm_num : 2 ≠ 0)) (hxFinal_ℓ jf)
        have h2 : (ℓ : ℤ) ∣ (xEll jf - (b : ℤ) * ybin j) := by
          simpa [hjeq] using hxEll_mod jf
        have hsum : xFinal jf - (b : ℤ) * ybin j = (xFinal jf - xEll jf) + (xEll jf - (b : ℤ) * ybin j) := by ring
        change (ℓ : ℤ) ∣ (xFinal jf - (b : ℤ) * ybin j)
        rw [hsum]; exact dvd_add h1 h2
      · by_cases hj0 : j = 0
        · rw [hj0]
          have hy : ybin 0 = (-1 : ℤ) ^ d := by
            rw [show ybin 0 = ((Polynomial.X - Polynomial.C (1 : ℤ)) ^ d).coeff 0 from rfl,
              Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C, zero_sub]
          have h1 : (0 : ℕ) ≠ d := by omega
          have h2 : ¬ (1 ≤ (0 : ℕ) ∧ (0 : ℕ) ≤ d - 1) := by omega
          rw [if_neg h1, dif_neg h2, if_pos rfl, hy]
          exact hbC0_mod_ℓ
        · have hy : ybin j = 0 := by
            refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]; omega
          simp [hjd, hmid, hj0, hy]
  have hQ_mod : ∀ j, (ℓ : ℤ) ∣
      ((Q.comp (Polynomial.X + Polynomial.C 1)).coeff j -
        (b : ℤ) * (Polynomial.X ^ d : Polynomial ℤ).coeff j) := by
    intro j
    have hcomp_bin : (Polynomial.C (b : ℤ) * (Polynomial.X - Polynomial.C (1 : ℤ)) ^ d).comp
        (Polynomial.X + Polynomial.C 1) = Polynomial.C (b : ℤ) * Polynomial.X ^ d := by
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    have hsub_map : ((Q - Polynomial.C (b : ℤ) * (Polynomial.X - Polynomial.C (1 : ℤ)) ^ d).map
        (Int.castRingHom (ZMod ℓ))) = 0 := by
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_zero, Int.coe_castRingHom]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr (hQ_sub_bin k)
    have hcomp_zero : (((Q.comp (Polynomial.X + Polynomial.C 1)) -
        Polynomial.C (b : ℤ) * Polynomial.X ^ d).map (Int.castRingHom (ZMod ℓ))) = 0 := by
      rw [← hcomp_bin, ← Polynomial.sub_comp, Polynomial.map_comp, hsub_map, Polynomial.zero_comp]
    have hcoeff0 := congrArg (fun f : Polynomial (ZMod ℓ) => f.coeff j) hcomp_zero
    simp only [Polynomial.coeff_map, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_zero, Int.coe_castRingHom] at hcoeff0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp (by simpa using hcoeff0)
  have hQ_eval1_mod : ((ℓ : ℤ) ^ 2) ∣ (Q.eval 1 - (ℓ : ℤ)) := by
    have hev : Q.eval 1 = (b : ℤ) + (∑ j : Fin (d - 1), xFinal j) + bC0 := by
      simp [Q, Polynomial.eval_finsetSum]
    conv_rhs => rw [hev, ← hxEll_sum]
    have hsub : ((b : ℤ) + (∑ j : Fin (d - 1), xFinal j) + bC0) -
        ((b : ℤ) + (∑ j : Fin (d - 1), xEll j) + bC0) =
        ∑ j : Fin (d - 1), (xFinal j - xEll j) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hsub]
    exact Finset.dvd_sum fun j _ => hxFinal_ℓ j
  have hQ_1_ndvd : ¬ (((ℓ : ℤ) ^ 2) ∣ Q.eval 1) := by
    intro hdvd
    have hℓ_dvd : ((ℓ : ℤ) ^ 2) ∣ (ℓ : ℤ) := by
      have hsub := dvd_sub hdvd hQ_eval1_mod
      simpa using hsub
    have hnat : ℓ ^ 2 ∣ ℓ := Int.natCast_dvd_natCast.mp (by simpa using hℓ_dvd)
    have hle := Nat.le_of_dvd hℓ.pos hnat
    have hgt : ℓ < ℓ ^ 2 := by nlinarith [hℓ.two_le]
    omega
  have hP_irred : Irreducible P :=
    irreducible_of_eisenstein_shift (by omega) hℓ hb_pos hℓb hP_monic hP_deg hQ_map hQ_mod hQ_1_ndvd
  refine ⟨P, hP_monic, hP_deg, hP_eval0, hP_irred, ?_, ?_, ?_, hP_nonvan.1, hP_nonvan.2.1, hP_nonvan.2.2⟩
  ·
    intro p hp_prime hpS
    haveI : Fact p.Prime := ⟨hp_prime⟩
    have hpb : ¬ (p ∣ b) := by
      intro hdvd
      obtain ⟨q, hqS, hq_dvd⟩ := (Nat.Prime.prime hp_prime).dvd_finset_prod_iff _ |>.mp hdvd
      have hpq : p ∣ q := hp_prime.dvd_of_dvd_pow hq_dvd
      have heq : p = q := ((Nat.dvd_prime (hS q hqS)).mp hpq).resolve_left hp_prime.ne_one
      exact hpS (heq ▸ hqS)
    have hvb : (b : ℚ_[p]).valuation = 0 := padic_val_natCast_of_not_dvd hpb
    have hP_int : ∀ j, 0 ≤ ((P.coeff j : ℚ) : ℚ_[p]).valuation := by
      intro j
      have hmul : (b : ℚ_[p]) * ((P.coeff j : ℚ) : ℚ_[p]) = ((Q.coeff j : ℤ) : ℚ_[p]) := by
        have h := congrArg (fun f : Polynomial ℚ => ((f.coeff j : ℚ) : ℚ_[p])) hQ_map
        simpa [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_map] using h
      by_cases hPj : ((P.coeff j : ℚ) : ℚ_[p]) = 0
      · simp [hPj]
      · have hv := congrArg Padic.valuation hmul
        rw [Padic.valuation_mul (Nat.cast_ne_zero.mpr hb_pos.ne') hPj, hvb, zero_add] at hv
        rw [hv]
        exact padic_val_intCast_nonneg _
    have hP0_unit : ((P.eval 0 : ℚ) : ℚ_[p]).valuation = 0 := by
      rw [hP_eval0]
      have hcast : (C0 : ℚ_[p]) = ((-1 : ℚ_[p]) ^ d) * ∏ q ∈ S, ((q : ℚ_[p]) ^ (N q))⁻¹ := by
        dsimp only [C0]; push_cast; rfl
      rw [hcast]
      have hsign_ne : (-1 : ℚ_[p]) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
      have hprod_ne : (∏ q ∈ S, ((q : ℚ_[p]) ^ (N q))⁻¹) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q hq =>
          inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (hS q hq).ne_zero))
      rw [Padic.valuation_mul hsign_ne hprod_ne, padic_val_pow (by norm_num : (-1 : ℚ_[p]) ≠ 0),
        padic_val_neg, Padic.valuation_one, mul_zero, zero_add]
      have hprod_val : ∀ (T : Finset ℕ), (∀ q ∈ T, q.Prime ∧ q ≠ p) →
          (∏ q ∈ T, ((q : ℚ_[p]) ^ (N q))⁻¹).valuation = 0 := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | insert q T hqT ih =>
          intro hT
          rw [Finset.prod_insert hqT]
          have hq_pr := (hT q (Finset.mem_insert_self q T)).1
          have hq_ne := (hT q (Finset.mem_insert_self q T)).2
          have h1_ne : ((q : ℚ_[p]) ^ (N q))⁻¹ ≠ 0 :=
            inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq_pr.ne_zero))
          have h2_ne : (∏ r ∈ T, ((r : ℚ_[p]) ^ (N r))⁻¹) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun r hr =>
              inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (hT r (Finset.mem_insert_of_mem hr)).1.ne_zero))
          rw [Padic.valuation_mul h1_ne h2_ne, padic_val_inv,
            padic_val_pow (Nat.cast_ne_zero.mpr hq_pr.ne_zero),
            padic_val_natCast_of_not_dvd (by
              intro hdvd
              have heq := ((Nat.dvd_prime hq_pr).mp hdvd).resolve_left hp_prime.ne_one
              exact hq_ne heq.symm),
            ih (fun r hr => hT r (Finset.mem_insert_of_mem hr))]
          simp
      exact hprod_val S fun q hq => ⟨hS q hq, fun heq => hpS (heq ▸ hq)⟩
    exact ⟨hP_int, hP0_unit⟩
  ·
    intro p hp j
    haveI : Fact p.Prime := ⟨hS p hp⟩
    have hPj : P.coeff (j.1 + 1) = (xFinal j : ℚ) / (b : ℚ) := by
      rw [hP_coeff (j.1 + 1)]
      have h1 : j.1 + 1 ≠ d := by have := j.2; omega
      have h2 : 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ d - 1 := by have := j.2; omega
      rw [if_neg h1, dif_pos h2]
      have hj : (⟨j.1 + 1 - 1, by omega⟩ : Fin (d - 1)) = j := Fin.ext (by simp)
      rw [hj]
    rw [hPj]
    have hdiff_eq : (((xFinal j : ℚ) / (b : ℚ) : ℚ) : ℚ_[p]) - cp p hp j =
        (((xFinal j - rTarget j p : ℤ) : ℚ_[p]) - ((b : ℚ_[p]) * cp p hp j - (rTarget j p : ℚ_[p]))) /
          (b : ℚ_[p]) := by
      have hb0 : (b : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
      push_cast
      field_simp
      ring
    rw [hdiff_eq]
    by_cases hnum0 : (((xFinal j - rTarget j p : ℤ) : ℚ_[p]) -
        ((b : ℚ_[p]) * cp p hp j - (rTarget j p : ℚ_[p]))) = 0
    · left; rw [hnum0, zero_div]
    · right
      have hb0 : (b : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
      rw [padic_val_div hnum0 hb0]
      have hvb : (b : ℚ_[p]).valuation = (eb p hp : ℤ) := by
        have hsplit : b = p ^ eb p hp * ∏ q ∈ S.erase p, q ^ (if hq : q ∈ S then eb q hq else 0) := by
          dsimp only [b]
          rw [← Finset.mul_prod_erase S _ hp]
          simp [hp]
        rw [hsplit, Nat.cast_mul, Nat.cast_pow]
        have h1 : (p : ℚ_[p]) ^ eb p hp ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (hS p hp).ne_zero)
        have hrest_pos : 0 < ∏ q ∈ S.erase p, q ^ (if hq : q ∈ S then eb q hq else 0) :=
          Finset.prod_pos fun q hq => pow_pos (hS q (Finset.mem_of_mem_erase hq)).pos _
        have h2 : ((∏ q ∈ S.erase p, q ^ (if hq : q ∈ S then eb q hq else 0) : ℕ) : ℚ_[p]) ≠ 0 :=
          Nat.cast_ne_zero.mpr hrest_pos.ne'
        have hp_ndvd : ¬ (p ∣ ∏ q ∈ S.erase p, q ^ (if hq : q ∈ S then eb q hq else 0)) := by
          intro hdvd
          obtain ⟨q, hq, hqdvd⟩ := (Nat.Prime.prime (hS p hp)).dvd_finset_prod_iff _ |>.mp hdvd
          have hpq := (hS p hp).dvd_of_dvd_pow hqdvd
          have heq := ((Nat.dvd_prime (hS q (Finset.mem_of_mem_erase hq))).mp hpq).resolve_left (hS p hp).ne_one
          exact (Finset.ne_of_mem_erase hq) heq.symm
        rw [Padic.valuation_mul h1 h2, padic_val_p_pow, padic_val_natCast_of_not_dvd hp_ndvd, add_zero]
      rw [hvb]
      have hA : ((xFinal j - rTarget j p : ℤ) : ℚ_[p]) = 0 ∨
          ((kp p + eb p hp : ℕ) : ℤ) ≤ ((xFinal j - rTarget j p : ℤ) : ℚ_[p]).valuation := by
        obtain ⟨u, hu⟩ := hxFinal_S j p hp
        rw [hu]; push_cast
        by_cases hu0 : (u : ℚ_[p]) = 0
        · left; simp [hu0]
        · right
          have hp0 : (p : ℚ_[p]) ^ (kp p + eb p hp) ≠ 0 :=
            pow_ne_zero _ (Nat.cast_ne_zero.mpr (hS p hp).ne_zero)
          rw [Padic.valuation_mul hp0 hu0, padic_val_p_pow]
          have hu_nn := padic_val_intCast_nonneg (p := p) u
          omega
      have hB := hrTarget j p hp
      have hnum_ge : ((kp p + eb p hp : ℕ) : ℤ) ≤
          (((xFinal j - rTarget j p : ℤ) : ℚ_[p]) -
            ((b : ℚ_[p]) * cp p hp j - (rTarget j p : ℚ_[p]))).valuation := by
        rw [sub_eq_add_neg] at hnum0 ⊢
        rcases hA with hA0 | hA1
        · rw [hA0, zero_add] at hnum0 ⊢
          rw [padic_val_neg]
          exact hB.resolve_left (neg_ne_zero.mp hnum0)
        · rcases hB with hB0 | hB1
          · rw [hB0, neg_zero, add_zero]; exact hA1
          · have hmin := Padic.le_valuation_add hnum0
            rw [padic_val_neg] at hmin
            exact le_trans (le_min hA1 hB1) hmin
      omega
  ·
    haveI : Fact ℓ.Prime := ⟨hℓ⟩
    intro z hz
    have hvb : (b : ℚ_[ℓ]).valuation = 0 := padic_val_natCast_of_not_dvd hℓb
    have hmul : (b : ℚ_[ℓ]) * Polynomial.aeval (z : ℚ_[ℓ]) P =
        Polynomial.aeval (z : ℚ_[ℓ]) (Q.map (Int.castRingHom ℚ)) := by
      rw [← hQ_map, map_smul, Algebra.smul_def]; simp
    have hQz : Polynomial.aeval (z : ℚ_[ℓ]) (Q.map (Int.castRingHom ℚ)) =
        ((Polynomial.aeval z Q : ℤ_[ℓ]) : ℚ_[ℓ]) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      simp [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    have hQmod : PadicInt.toZMod (Polynomial.aeval z Q) =
        (b : ZMod ℓ) * (PadicInt.toZMod z - 1) ^ d := by
      have h1 : PadicInt.toZMod (Polynomial.aeval z Q) =
          (Q.map (Int.castRingHom (ZMod ℓ))).eval (PadicInt.toZMod z) := by
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂, ← Polynomial.eval_map]
        have hcomp : PadicInt.toZMod.comp (algebraMap ℤ ℤ_[ℓ]) = Int.castRingHom (ZMod ℓ) :=
          RingHom.ext_int _ _
        rw [hcomp]
      rw [h1]
      have hmap_eq : Q.map (Int.castRingHom (ZMod ℓ)) =
          Polynomial.C (b : ZMod ℓ) * (Polynomial.X - Polynomial.C 1) ^ d := by
        ext j
        have hdvd := hQ_sub_bin j
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr hdvd
        have hsub : (Q.map (Int.castRingHom (ZMod ℓ)) -
            Polynomial.C (b : ZMod ℓ) * (Polynomial.X - Polynomial.C 1) ^ d).coeff j = 0 := by
          have := h0
          simp only [Polynomial.coeff_sub, Polynomial.coeff_map, Int.coe_castRingHom] at this ⊢
          have heq : ((Polynomial.C (b : ℤ) * (Polynomial.X - Polynomial.C (1 : ℤ)) ^ d).map
              (Int.castRingHom (ZMod ℓ))) =
              Polynomial.C (b : ZMod ℓ) * (Polynomial.X - Polynomial.C 1) ^ d := by
            simp
          rw [← heq, Polynomial.coeff_map, Int.coe_castRingHom]
          simpa using this
        rw [Polynomial.coeff_sub, sub_eq_zero] at hsub
        exact hsub
      rw [hmap_eq]
      simp
    have hQmod_ne : PadicInt.toZMod (Polynomial.aeval z Q) ≠ 0 := by
      rw [hQmod]
      have hb_zmod : (b : ZMod ℓ) ≠ 0 := by
        intro h0; exact hℓb ((ZMod.natCast_eq_zero_iff b ℓ).mp h0)
      exact mul_ne_zero hb_zmod (pow_ne_zero d (sub_ne_zero.mpr hz))
    have hQval := padicInt_val_zero_of_toZMod_ne_zero hQmod_ne
    rw [hQz] at hmul
    have hPne : Polynomial.aeval (z : ℚ_[ℓ]) P ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul; exact hQval.1 hmul.symm
    have hvm := congrArg Padic.valuation hmul
    rw [Padic.valuation_mul (Nat.cast_ne_zero.mpr hb_pos.ne') hPne, hvb, zero_add, hQval.2] at hvm
    exact hvm
end B
end OMA.P_arxiv_2611_31549

namespace OMA.P_arxiv_2611_31549
namespace B
open Polynomial RatFunc
lemma mem_AsRing_of_poly_coeff_bounds {p : ℕ} [Fact p.Prime] (s m : ℕ) (Q : Polynomial ℚ_[p])
    (hQ : ∀ j ≤ Q.natDegree, Q.coeff j = 0 ∨ ((m + s * j : ℕ) : ℤ) ≤ (Q.coeff j).valuation) :
    ∃ u : RatFunc ℚ_[p], u ∈ AsRing p s ∧
      algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) Q = (p : RatFunc ℚ_[p]) ^ m * u := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpR0 : (p : RatFunc ℚ_[p]) ≠ 0 := by
    have : (p : RatFunc ℚ_[p]) = RatFunc.C (p : ℚ_[p]) := by simp
    rw [this]; exact (_root_.map_ne_zero _).mpr hp0
  let u : RatFunc ℚ_[p] := ∑ j ∈ Finset.range (Q.natDegree + 1),
    RatFunc.C (Q.coeff j / (p : ℚ_[p]) ^ (m + s * j)) * ((p : RatFunc ℚ_[p]) ^ s * RatFunc.X) ^ j
  have hu_mem : u ∈ AsRing p s := by
    refine Subring.sum_mem (AsRing p s) fun j hj => ?_
    have hjle : j ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcoeff_mem : RatFunc.C (Q.coeff j / (p : ℚ_[p]) ^ (m + s * j)) ∈ AsRing p s := by
      have hv : 0 ≤ (Q.coeff j / (p : ℚ_[p]) ^ (m + s * j)).valuation := by
        rcases hQ j hjle with h0 | hv
        · simp [h0]
        · by_cases hqj : Q.coeff j = 0
          · simp [hqj]
          · rw [padic_val_div hqj (pow_ne_zero _ hp0), padic_val_p_pow]; omega
      obtain ⟨z, hz⟩ := padic_mem_padicInt_of_val_nonneg hv
      rw [← hz]
      exact Subring.subset_closure (Or.inl ⟨z, rfl⟩)
    have hX_mem : ((p : RatFunc ℚ_[p]) ^ s * RatFunc.X) ^ j ∈ AsRing p s :=
      Subring.pow_mem (AsRing p s) (Subring.subset_closure (Or.inr rfl)) j
    exact Subring.mul_mem (AsRing p s) hcoeff_mem hX_mem
  refine ⟨u, hu_mem, ?_⟩
  rw [Polynomial.as_sum_range Q, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmon : algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (Polynomial.monomial j (Q.coeff j)) =
      RatFunc.C (Q.coeff j) * (RatFunc.X : RatFunc ℚ_[p]) ^ j := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    rfl
  rw [hmon, mul_pow, ← pow_mul]
  have hC : RatFunc.C (Q.coeff j / (p : ℚ_[p]) ^ (m + s * j)) =
      RatFunc.C (Q.coeff j) / (p : RatFunc ℚ_[p]) ^ (m + s * j) := by
    rw [map_div₀, map_pow]; simp
  rw [hC, pow_add]
  have hp1 : (p : RatFunc ℚ_[p]) ^ m ≠ 0 := pow_ne_zero m hpR0
  have hp2 : (p : RatFunc ℚ_[p]) ^ (s * j) ≠ 0 := pow_ne_zero (s * j) hpR0
  field_simp
lemma div_est_of_poly_approx {p : ℕ} [Fact p.Prime] {s i a : ℕ} (ha : 1 ≤ a)
    {αp βp : ℤ_[p]} (hα : (αp : ℚ_[p]) ≠ 0) (hβ : (βp : ℚ_[p]) ≠ 0)
    {C0 : ℚ_[p]} (hC0 : C0 ≠ 0) (hC0_neg : C0.valuation < 0)
    {F_i H : Polynomial ℚ} {J : Polynomial ℚ_[p]}
    (hH_ne : H ≠ 0)
    (hdiff : ∃ d1 ∈ AsRing p s,
      algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p])
        (F_i.map (algebraMap ℚ ℚ_[p]) -
          (J + Polynomial.C (C0 / (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).eval 0) * Lpoly (αp : ℚ_[p]) (βp : ℚ_[p]))) =
        RatFunc.C C0 * (p : RatFunc ℚ_[p]) ^ (i + 1) * d1)
    (hJ : ∃ d2 ∈ AsRing p s,
      algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) J =
        RatFunc.C C0 * (p : RatFunc ℚ_[p]) ^ (i + 1) * d2)
    (hH : ∃ d3 ∈ AsRing p s,
      algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (H.map (algebraMap ℚ ℚ_[p])) =
        RatFunc.C C0 * (p : RatFunc ℚ_[p]) ^ (i + 1) * d3) :
    ∃ u v : RatFunc ℚ_[p], u ∈ AsRing p s ∧ v ∈ AsRing p s ∧
      (gPoly p s (αp : ℚ_[p]) (βp : ℚ_[p])) ^ a / (p : RatFunc ℚ_[p]) ^ (i + 1) =
        u + v * ratFuncMap ℚ_[p]
          (algebraMap (Polynomial ℚ) (RatFunc ℚ) (F_i ^ a) /
            algebraMap (Polynomial ℚ) (RatFunc ℚ) H) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpR0 : (p : RatFunc ℚ_[p]) ≠ 0 := by
    have : (p : RatFunc ℚ_[p]) = RatFunc.C (p : ℚ_[p]) := by simp
    rw [this]; exact (_root_.map_ne_zero _).mpr hp0
  have hC0R : RatFunc.C C0 ≠ 0 := (_root_.map_ne_zero _).mpr hC0
  have hL0_ne : (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).eval 0 ≠ 0 := by
    rw [Lpoly_eval_zero]; exact mul_ne_zero hα hβ
  let cz : ℤ_[p] := (p : ℤ_[p]) ^ (2 * s) * (αp * βp)
  have hcz : (cz : ℚ_[p]) = (p : ℚ_[p]) ^ (2 * s) * (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).eval 0 := by
    rw [Lpoly_eval_zero]; simp [cz]
  have hc_mem : RatFunc.C (cz : ℚ_[p]) ∈ AsRing p s :=
    Subring.subset_closure (Or.inl ⟨cz, rfl⟩)
  let g : RatFunc ℚ_[p] := gPoly p s (αp : ℚ_[p]) (βp : ℚ_[p])
  have hg_mem : g ∈ AsRing p s := by
    unfold g gPoly
    have hX : (p : RatFunc ℚ_[p]) ^ s * RatFunc.X ∈ AsRing p s :=
      Subring.subset_closure (Or.inr rfl)
    have hαm : RatFunc.C ((p : ℚ_[p]) ^ s * (αp : ℚ_[p])) ∈ AsRing p s := by
      have : ((p : ℚ_[p]) ^ s * (αp : ℚ_[p])) = (((p : ℤ_[p]) ^ s * αp : ℤ_[p]) : ℚ_[p]) := by simp
      rw [this]; exact Subring.subset_closure (Or.inl ⟨_, rfl⟩)
    have hβm : RatFunc.C ((p : ℚ_[p]) ^ s * (βp : ℚ_[p])) ∈ AsRing p s := by
      have : ((p : ℚ_[p]) ^ s * (βp : ℚ_[p])) = (((p : ℤ_[p]) ^ s * βp : ℤ_[p]) : ℚ_[p]) := by simp
      rw [this]; exact Subring.subset_closure (Or.inl ⟨_, rfl⟩)
    exact Subring.mul_mem _ (Subring.sub_mem _ hX hαm) (Subring.sub_mem _ hX hβm)
  have hg_eq : g = RatFunc.C ((p : ℚ_[p]) ^ (2 * s)) *
      algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])) := by
    unfold g gPoly Lpoly
    have hX : algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) Polynomial.X = RatFunc.X := rfl
    have hC : ∀ x : ℚ_[p], algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (Polynomial.C x) = RatFunc.C x :=
      fun _ => rfl
    simp only [map_mul, map_sub, hX, hC, two_mul, pow_add, map_pow]
    have hpC : RatFunc.C (p : ℚ_[p]) = (p : RatFunc ℚ_[p]) := by simp
    rw [hpC]
    ring
  let fi : RatFunc ℚ_[p] :=
    RatFunc.C ((cz : ℚ_[p]) / C0) *
      algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (F_i.map (algebraMap ℚ ℚ_[p]))
  obtain ⟨d1, hd1_mem, hd1⟩ := hdiff
  obtain ⟨d2, hd2_mem, hd2⟩ := hJ
  obtain ⟨d3, hd3_mem, hd3⟩ := hH
  let δ : RatFunc ℚ_[p] := RatFunc.C (cz : ℚ_[p]) * (d1 + d2)
  have hδ_mem : δ ∈ AsRing p s := Subring.mul_mem _ hc_mem (Subring.add_mem _ hd1_mem hd2_mem)
  have hfi_sub_g : fi - g = (p : RatFunc ℚ_[p]) ^ (i + 1) * δ := by
    have hF_split : algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (F_i.map (algebraMap ℚ ℚ_[p])) =
        RatFunc.C C0 * (p : RatFunc ℚ_[p]) ^ (i + 1) * (d1 + d2) +
          RatFunc.C (C0 / (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).eval 0) *
            algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])) := by
      have hsub := hd1
      rw [map_sub, map_add, map_mul, hd2] at hsub
      have hCeq : algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p])
          (Polynomial.C (C0 / (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).eval 0)) =
          RatFunc.C (C0 / (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).eval 0) := rfl
      rw [hCeq] at hsub
      calc algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (F_i.map (algebraMap ℚ ℚ_[p]))
          = (algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (F_i.map (algebraMap ℚ ℚ_[p])) -
              (RatFunc.C C0 * (p : RatFunc ℚ_[p]) ^ (i + 1) * d2 +
                RatFunc.C (C0 / (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).eval 0) *
                  algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])))) +
            (RatFunc.C C0 * (p : RatFunc ℚ_[p]) ^ (i + 1) * d2 +
              RatFunc.C (C0 / (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).eval 0) *
                algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p]))) := by ring
        _ = RatFunc.C C0 * (p : RatFunc ℚ_[p]) ^ (i + 1) * d1 +
            (RatFunc.C C0 * (p : RatFunc ℚ_[p]) ^ (i + 1) * d2 +
              RatFunc.C (C0 / (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).eval 0) *
                algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p]))) := by rw [hsub]
        _ = _ := by ring
    dsimp only [fi, δ]
    rw [hF_split, hg_eq, mul_add]
    have h1 : RatFunc.C ((cz : ℚ_[p]) / C0) * (RatFunc.C C0 * (p : RatFunc ℚ_[p]) ^ (i + 1) * (d1 + d2)) =
        (p : RatFunc ℚ_[p]) ^ (i + 1) * (RatFunc.C (cz : ℚ_[p]) * (d1 + d2)) := by
      rw [map_div₀]
      field_simp [hC0R]
    have h2 : RatFunc.C ((cz : ℚ_[p]) / C0) *
        (RatFunc.C (C0 / (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).eval 0) *
          algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p]))) =
        RatFunc.C ((p : ℚ_[p]) ^ (2 * s)) *
          algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])) := by
      rw [← mul_assoc, ← map_mul]
      congr 2
      rw [hcz]
      field_simp [hC0, hL0_ne]
    rw [h1, h2, add_sub_cancel_right]
  have hfi_mem : fi ∈ AsRing p s := by
    have heq : fi = g + (p : RatFunc ℚ_[p]) ^ (i + 1) * δ := by
      rw [← hfi_sub_g]; ring
    rw [heq]
    have hp_mem : (p : RatFunc ℚ_[p]) ^ (i + 1) ∈ AsRing p s :=
      Subring.pow_mem _ (natCast_mem (AsRing p s) p) _
    exact Subring.add_mem _ hg_mem (Subring.mul_mem _ hp_mem hδ_mem)
  let u : RatFunc ℚ_[p] := -δ * ∑ j ∈ Finset.range a, g ^ j * fi ^ (a - 1 - j)
  have hu_mem : u ∈ AsRing p s := by
    refine Subring.mul_mem _ (Subring.neg_mem _ hδ_mem) ?_
    refine Subring.sum_mem _ fun j _ => Subring.mul_mem _ (Subring.pow_mem _ hg_mem j)
      (Subring.pow_mem _ hfi_mem _)
  have hpow_diff : g ^ a - fi ^ a = (p : RatFunc ℚ_[p]) ^ (i + 1) * u := by
    have hgeom : (g - fi) * ∑ j ∈ Finset.range a, g ^ j * fi ^ (a - 1 - j) = g ^ a - fi ^ a := by
      simpa [mul_comm] using (geom_sum₂_mul g fi a)
    rw [← hgeom]
    have hneg : g - fi = -((p : RatFunc ℚ_[p]) ^ (i + 1) * δ) := by
      rw [← hfi_sub_g]; ring
    rw [hneg]
    dsimp only [u]; ring
  have hinvC0_val : 0 ≤ C0⁻¹.valuation := by rw [padic_val_inv]; omega
  obtain ⟨invC0z, hinvC0z⟩ := padic_mem_padicInt_of_val_nonneg hinvC0_val
  have hinvC0_mem : RatFunc.C C0⁻¹ ∈ AsRing p s := by
    rw [← hinvC0z]; exact Subring.subset_closure (Or.inl ⟨invC0z, rfl⟩)
  let v : RatFunc ℚ_[p] := RatFunc.C (cz : ℚ_[p]) ^ a * (RatFunc.C C0⁻¹) ^ (a - 1) * d3
  have hv_mem : v ∈ AsRing p s :=
    Subring.mul_mem _ (Subring.mul_mem _ (Subring.pow_mem _ hc_mem a) (Subring.pow_mem _ hinvC0_mem _)) hd3_mem
  refine ⟨u, v, hu_mem, hv_mem, ?_⟩
  have hHmap_ne : algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (H.map (algebraMap ℚ ℚ_[p])) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℚ_[p]) (RatFunc ℚ_[p]))]
    intro h0
    exact hH_ne (Polynomial.map_injective (algebraMap ℚ ℚ_[p]) (algebraMap ℚ ℚ_[p]).injective
      (by simpa using h0))
  have hrmap : ratFuncMap ℚ_[p] (algebraMap (Polynomial ℚ) (RatFunc ℚ) (F_i ^ a) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) H) =
      (algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (F_i.map (algebraMap ℚ ℚ_[p]))) ^ a /
        algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (H.map (algebraMap ℚ ℚ_[p])) := by
    rw [map_div₀, ratFuncMap_algebraMap, ratFuncMap_algebraMap, Polynomial.map_pow, map_pow]
  rw [hrmap]
  have hp_pow_ne : (p : RatFunc ℚ_[p]) ^ (i + 1) ≠ 0 := pow_ne_zero _ hpR0
  have hga : g ^ a = (p : RatFunc ℚ_[p]) ^ (i + 1) * u + fi ^ a := by
    rw [← hpow_diff]; ring
  rw [hga, add_div, mul_div_cancel_left₀ _ hp_pow_ne]
  congr 1
  dsimp only [fi, v]
  rw [mul_pow, map_div₀, div_pow, div_eq_mul_inv (RatFunc.C (cz : ℚ_[p]) ^ a),
    ← inv_pow, ← map_inv₀]
  have hpow_C0 : (RatFunc.C C0⁻¹) ^ a = (RatFunc.C C0⁻¹) ^ (a - 1) * RatFunc.C C0⁻¹ := by
    rw [← pow_succ, Nat.sub_add_cancel ha]
  rw [hpow_C0]
  have hd3_eq : d3 / algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (H.map (algebraMap ℚ ℚ_[p])) =
      RatFunc.C C0⁻¹ / (p : RatFunc ℚ_[p]) ^ (i + 1) := by
    rw [hd3, map_inv₀]
    have hmul_ne : RatFunc.C C0 * (p : RatFunc ℚ_[p]) ^ (i + 1) * d3 ≠ 0 := hd3 ▸ hHmap_ne
    have hd3_ne : d3 ≠ 0 := fun h => hmul_ne (by simp [h])
    field_simp [hC0R, hp_pow_ne, hd3_ne]
  calc (RatFunc.C (cz : ℚ_[p]) ^ a * ((RatFunc.C C0⁻¹) ^ (a - 1) * RatFunc.C C0⁻¹) *
          algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (F_i.map (algebraMap ℚ ℚ_[p])) ^ a) /
        (p : RatFunc ℚ_[p]) ^ (i + 1)
      = RatFunc.C (cz : ℚ_[p]) ^ a * (RatFunc.C C0⁻¹) ^ (a - 1) *
          (RatFunc.C C0⁻¹ / (p : RatFunc ℚ_[p]) ^ (i + 1)) *
          algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (F_i.map (algebraMap ℚ ℚ_[p])) ^ a := by ring
    _ = RatFunc.C (cz : ℚ_[p]) ^ a * (RatFunc.C C0⁻¹) ^ (a - 1) *
          (d3 / algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (H.map (algebraMap ℚ ℚ_[p]))) *
          algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (F_i.map (algebraMap ℚ ℚ_[p])) ^ a := by
          rw [← hd3_eq]
    _ = RatFunc.C (cz : ℚ_[p]) ^ a * (RatFunc.C C0⁻¹) ^ (a - 1) * d3 *
          (algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (F_i.map (algebraMap ℚ ℚ_[p])) ^ a /
            algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (H.map (algebraMap ℚ ℚ_[p]))) := by ring
lemma exists_kp_for_local_approx {p : ℕ} [Fact p.Prime] {d i : ℕ} (hd : 5 ≤ d)
    {αp βp : ℤ_[p]} {C0 ηα ηβ : ℚ_[p]} (hC0 : C0 ≠ 0) (hC0_neg : C0.valuation < 0)
    (hηα : ηα ≠ 0) (hηβ : ηβ ≠ 0) (rα rβ : ℕ)
    {Fp : Polynomial ℚ_[p]} (hFp_mon : Fp.Monic) (hFp_deg : Fp.natDegree = d)
    (hFp_0 : Fp.eval 0 = C0) (hFp_α : Fp.eval (αp : ℚ_[p]) = ηα) (hFp_β : Fp.eval (βp : ℚ_[p]) = ηβ)
    {ι : Type*} (W : Finset ι) (aOf : ι → ℕ) (Hof : ι → Polynomial ℚ)
    (hHα : ∀ w ∈ W, ((Hof w).map (algebraMap ℚ ℚ_[p])).eval (αp : ℚ_[p]) ≠ 0)
    (hHβ : ∀ w ∈ W, ((Hof w).map (algebraMap ℚ ℚ_[p])).eval (βp : ℚ_[p]) ≠ 0)
    (hDα : ∀ w ∈ W,
      let v := polyDerivVal (αp : ℚ_[p]) (Fp ^ aOf w) ((Hof w).map (algebraMap ℚ ℚ_[p]))
      v ≠ 0 ∧ v.valuation ≤ -((i + 1 : ℕ) : ℤ))
    (hDβ : ∀ w ∈ W,
      let v := polyDerivVal (βp : ℚ_[p]) (Fp ^ aOf w) ((Hof w).map (algebraMap ℚ ℚ_[p]))
      v ≠ 0 ∧ v.valuation ≤ -((i + 1 : ℕ) : ℤ)) :
    ∃ kp : ℕ, ∀ P : Polynomial ℚ,
      P.Monic → P.natDegree = d → ((P.eval 0 : ℚ) : ℚ_[p]) = C0 →
      (∀ j : Fin (d - 1),
        ((P.coeff (j.1 + 1) : ℚ) : ℚ_[p]) - Fp.coeff (j.1 + 1) = 0 ∨
          (kp : ℤ) ≤ (((P.coeff (j.1 + 1) : ℚ) : ℚ_[p]) - Fp.coeff (j.1 + 1)).valuation) →
      let Pp := P.map (algebraMap ℚ ℚ_[p])
      ((Pp.eval (αp : ℚ_[p]) / ηα - 1 = 0 ∨ (rα : ℤ) ≤ (Pp.eval (αp : ℚ_[p]) / ηα - 1).valuation) ∧
       (Pp.eval (βp : ℚ_[p]) / ηβ - 1 = 0 ∨ (rβ : ℤ) ≤ (Pp.eval (βp : ℚ_[p]) / ηβ - 1).valuation)) ∧
      (∀ w ∈ W,
        let vα := polyDerivVal (αp : ℚ_[p]) (Pp ^ aOf w) ((Hof w).map (algebraMap ℚ ℚ_[p]))
        let vβ := polyDerivVal (βp : ℚ_[p]) (Pp ^ aOf w) ((Hof w).map (algebraMap ℚ ℚ_[p]))
        (vα ≠ 0 ∧ vα.valuation ≤ -((i + 1 : ℕ) : ℤ)) ∧
        (vβ ≠ 0 ∧ vβ.valuation ≤ -((i + 1 : ℕ) : ℤ))) ∧
      (∀ s ≤ i, ∃ d1 ∈ AsRing p s,
        algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (Pp - Fp) =
          RatFunc.C C0 * (p : RatFunc ℚ_[p]) ^ (i + 1) * d1) := by
  classical
  let mkP : (Fin (d - 1) → ℚ_[p]) → Polynomial ℚ_[p] := fun c =>
    Polynomial.X ^ d +
      (∑ j : Fin (d - 1), Polynomial.C (c j) * Polynomial.X ^ (j.1 + 1)) +
      Polynomial.C C0
  let c0 : Fin (d - 1) → ℚ_[p] := fun j => Fp.coeff (j.1 + 1)
  have hmkP_c0 : mkP c0 = Fp := by
    ext k
    simp only [mkP, c0, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hkd : k = d
    · rw [hkd]
      have hsum0 : (∑ j : Fin (d - 1), if d = j.1 + 1 then Fp.coeff (j.1 + 1) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => if_neg (by have := j.2; omega)
      have h0 : d ≠ 0 := by omega
      have hlc : Fp.coeff d = 1 := by
        simpa [Polynomial.Monic, Polynomial.leadingCoeff, hFp_deg] using hFp_mon
      simp [hsum0, h0, hlc]
    · by_cases hmid : 1 ≤ k ∧ k ≤ d - 1
      · have h0 : k ≠ 0 := by omega
        have hsum : (∑ j : Fin (d - 1), if k = j.1 + 1 then Fp.coeff (j.1 + 1) else 0) = Fp.coeff k := by
          rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin (d - 1))]
          · simp [Nat.sub_add_cancel hmid.1]
          · intro j _ hne; exact if_neg fun heq => hne (Fin.ext (by dsimp only; omega))
          · intro h; exact absurd (Finset.mem_univ _) h
        simp [hkd, h0, hsum]
      · by_cases hk0 : k = 0
        · rw [hk0]
          have hsum0 : (∑ j : Fin (d - 1), if 0 = j.1 + 1 then Fp.coeff (j.1 + 1) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => if_neg (by omega)
          have h0c : Fp.coeff 0 = C0 := by rw [Polynomial.coeff_zero_eq_eval_zero, hFp_0]
          have h1 : (0 : ℕ) ≠ d := by omega
          simp [h1, hsum0, h0c]
        · have hsum0 : (∑ j : Fin (d - 1), if k = j.1 + 1 then Fp.coeff (j.1 + 1) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => if_neg (by have := j.2; omega)
          have hgt : Fp.natDegree < k := by omega
          simp [hkd, hk0, hsum0, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hcont_ev : ∀ γ : ℚ_[p], Continuous (fun c : Fin (d - 1) → ℚ_[p] => (mkP c).eval γ) := by
    intro γ
    have heq : (fun c : Fin (d - 1) → ℚ_[p] => (mkP c).eval γ) =
        fun c => γ ^ d + (∑ j : Fin (d - 1), c j * γ ^ (j.1 + 1)) + C0 := by
      ext c
      simp [mkP, Polynomial.eval_finset_sum]
    rw [heq]
    fun_prop
  have hcont_deriv : ∀ γ : ℚ_[p], Continuous (fun c : Fin (d - 1) → ℚ_[p] => (mkP c).derivative.eval γ) := by
    intro γ
    have heq : (fun c : Fin (d - 1) → ℚ_[p] => (mkP c).derivative.eval γ) =
        fun c => (d : ℚ_[p]) * γ ^ (d - 1) +
          ∑ j : Fin (d - 1), ((j.1 + 1 : ℕ) : ℚ_[p]) * c j * γ ^ j.1 := by
      ext c
      simp only [mkP, Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_C,
        add_zero, Polynomial.derivative_sum, Polynomial.derivative_C_mul_X_pow,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_finset_sum, Polynomial.eval_C]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [heq]
    fun_prop
  have hcont_D : ∀ (γ : ℚ_[p]) (a : ℕ) (H : Polynomial ℚ_[p]),
      Continuous (fun c : Fin (d - 1) → ℚ_[p] => polyDerivVal γ ((mkP c) ^ a) H) := by
    intro γ a H
    have heq : (fun c : Fin (d - 1) → ℚ_[p] => polyDerivVal γ ((mkP c) ^ a) H) =
        fun c => ((a : ℚ_[p]) * ((mkP c).eval γ) ^ (a - 1) * (mkP c).derivative.eval γ * H.eval γ -
          ((mkP c).eval γ) ^ a * H.derivative.eval γ) / (H.eval γ) ^ 2 := by
      ext c
      unfold polyDerivVal polyDerivNum
      rw [Polynomial.derivative_pow]
      simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast]
    rw [heq]
    have h1 := hcont_ev γ
    have h2 := hcont_deriv γ
    fun_prop
  have hpres_val : ∀ (f : (Fin (d - 1) → ℚ_[p]) → ℚ_[p]), Continuous f → f c0 ≠ 0 →
      ∃ k : ℕ, ∀ c : Fin (d - 1) → ℚ_[p],
        (∀ j, c j - c0 j = 0 ∨ (k : ℤ) ≤ (c j - c0 j).valuation) →
        f c ≠ 0 ∧ (f c).valuation = (f c0).valuation := by
    intro f hf hfc0
    have hpos : 0 < ‖f c0‖ := norm_pos_iff.mpr hfc0
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf.continuousAt ‖f c0‖ hpos
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hlim : Filter.Tendsto (fun k : ℕ => ((p : ℝ) ^ k)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hp1)
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hlim) δ hδ
    have hk_lt : ((p : ℝ) ^ k)⁻¹ < δ := by
      have hspec := hk k le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hspec
      exact hspec
    refine ⟨k, fun c hc => ?_⟩
    have hdist : dist c c0 < δ := by
      rw [dist_pi_lt_iff hδ]
      intro j
      rw [dist_eq_norm]
      rcases hc j with h0 | hv
      · rw [h0, norm_zero]; exact hδ
      · by_cases h0 : c j - c0 j = 0
        · rw [h0, norm_zero]; exact hδ
        · rw [Padic.norm_eq_zpow_neg_valuation h0]
          have hle : (p : ℝ) ^ (-(c j - c0 j).valuation) ≤ ((p : ℝ) ^ k)⁻¹ := by
            rw [← zpow_natCast, ← zpow_neg]
            exact (zpow_le_zpow_iff_right₀ hp1).mpr (by omega)
          exact lt_of_le_of_lt hle hk_lt
    have hfdist : ‖f c - f c0‖ < ‖f c0‖ := by
      simpa [dist_eq_norm] using hball hdist
    have hfc_ne : f c ≠ 0 := by
      intro h0; rw [h0, zero_sub, norm_neg] at hfdist; exact lt_irrefl _ hfdist
    have hsub_val : f c - f c0 = 0 ∨ (f c0).valuation < (f c - f c0).valuation := by
      by_cases h0 : f c - f c0 = 0
      · left; exact h0
      · right
        rw [Padic.norm_eq_zpow_neg_valuation h0, Padic.norm_eq_zpow_neg_valuation hfc0] at hfdist
        have hlt := (zpow_lt_zpow_iff_right₀ hp1).mp hfdist
        omega
    have heq : f c = f c0 + (f c - f c0) := by ring
    rw [heq]
    exact padic_val_add_eq_left hfc0 hsub_val
  have hex_kα : ∀ w ∈ W, ∃ k : ℕ, ∀ c : Fin (d - 1) → ℚ_[p],
      (∀ j, c j - c0 j = 0 ∨ (k : ℤ) ≤ (c j - c0 j).valuation) →
      let v := polyDerivVal (αp : ℚ_[p]) ((mkP c) ^ aOf w) ((Hof w).map (algebraMap ℚ ℚ_[p]))
      v ≠ 0 ∧ v.valuation ≤ -((i + 1 : ℕ) : ℤ) := by
    intro w hw
    have h0 := hDα w hw
    obtain ⟨k, hk⟩ := hpres_val (fun c => polyDerivVal (αp : ℚ_[p]) ((mkP c) ^ aOf w)
        ((Hof w).map (algebraMap ℚ ℚ_[p])))
      (hcont_D (αp : ℚ_[p]) (aOf w) ((Hof w).map (algebraMap ℚ ℚ_[p])))
      (by rw [hmkP_c0]; exact h0.1)
    refine ⟨k, fun c hc => ?_⟩
    have h1 := hk c hc
    rw [hmkP_c0] at h1
    exact ⟨h1.1, h1.2.le.trans h0.2⟩
  have hex_kβ : ∀ w ∈ W, ∃ k : ℕ, ∀ c : Fin (d - 1) → ℚ_[p],
      (∀ j, c j - c0 j = 0 ∨ (k : ℤ) ≤ (c j - c0 j).valuation) →
      let v := polyDerivVal (βp : ℚ_[p]) ((mkP c) ^ aOf w) ((Hof w).map (algebraMap ℚ ℚ_[p]))
      v ≠ 0 ∧ v.valuation ≤ -((i + 1 : ℕ) : ℤ) := by
    intro w hw
    have h0 := hDβ w hw
    obtain ⟨k, hk⟩ := hpres_val (fun c => polyDerivVal (βp : ℚ_[p]) ((mkP c) ^ aOf w)
        ((Hof w).map (algebraMap ℚ ℚ_[p])))
      (hcont_D (βp : ℚ_[p]) (aOf w) ((Hof w).map (algebraMap ℚ ℚ_[p])))
      (by rw [hmkP_c0]; exact h0.1)
    refine ⟨k, fun c hc => ?_⟩
    have h1 := hk c hc
    rw [hmkP_c0] at h1
    exact ⟨h1.1, h1.2.le.trans h0.2⟩
  choose kα hkα using hex_kα
  choose kβ hkβ using hex_kβ
  let kDeriv : ℕ := max
    (W.sup fun w => if hw : w ∈ W then kα w hw else 0)
    (W.sup fun w => if hw : w ∈ W then kβ w hw else 0)
  let kTarg : ℕ := max ((rα : ℤ) + ηα.valuation).toNat ((rβ : ℤ) + ηβ.valuation).toNat
  let kAs : ℕ := i + 1 + i * d
  let kp : ℕ := max (max kDeriv kTarg) kAs
  refine ⟨kp, fun P hP_mon hP_deg hP_0 hP_close => ?_⟩
  let Pp : Polynomial ℚ_[p] := P.map (algebraMap ℚ ℚ_[p])
  let cP : Fin (d - 1) → ℚ_[p] := fun j => ((P.coeff (j.1 + 1) : ℚ) : ℚ_[p])
  have hPp_eq : Pp = mkP cP := by
    ext k
    simp only [Pp, mkP, cP, Polynomial.coeff_map, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    by_cases hkd : k = d
    · rw [hkd]
      have hsum0 : (∑ j : Fin (d - 1), if d = j.1 + 1 then ((P.coeff (j.1 + 1) : ℚ) : ℚ_[p]) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => if_neg (by have := j.2; omega)
      have h0 : d ≠ 0 := by omega
      have hlc : P.coeff d = 1 := by
        simpa [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg] using hP_mon
      simp [hsum0, h0, hlc]
    · by_cases hmid : 1 ≤ k ∧ k ≤ d - 1
      · have h0 : k ≠ 0 := by omega
        have hsum : (∑ j : Fin (d - 1), if k = j.1 + 1 then ((P.coeff (j.1 + 1) : ℚ) : ℚ_[p]) else 0) =
            ((P.coeff k : ℚ) : ℚ_[p]) := by
          rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin (d - 1))]
          · simp [Nat.sub_add_cancel hmid.1]
          · intro j _ hne; exact if_neg fun heq => hne (Fin.ext (by dsimp only; omega))
          · intro h; exact absurd (Finset.mem_univ _) h
        simp [hkd, h0, hsum]
      · by_cases hk0 : k = 0
        · rw [hk0]
          have hsum0 : (∑ j : Fin (d - 1), if 0 = j.1 + 1 then ((P.coeff (j.1 + 1) : ℚ) : ℚ_[p]) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => if_neg (by omega)
          have h0c : ((P.coeff 0 : ℚ) : ℚ_[p]) = C0 := by
            rw [Polynomial.coeff_zero_eq_eval_zero]; exact hP_0
          have h1 : (0 : ℕ) ≠ d := by omega
          simp [h1, hsum0, h0c]
        · have hsum0 : (∑ j : Fin (d - 1), if k = j.1 + 1 then ((P.coeff (j.1 + 1) : ℚ) : ℚ_[p]) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => if_neg (by have := j.2; omega)
          have hgt : P.natDegree < k := by omega
          simp [hkd, hk0, hsum0, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hPp_sub : Pp - Fp = ∑ j : Fin (d - 1), Polynomial.C (cP j - c0 j) * Polynomial.X ^ (j.1 + 1) := by
    rw [hPp_eq, ← hmkP_c0]
    simp only [mkP]
    have h1 : (Polynomial.X ^ d + (∑ j : Fin (d - 1), Polynomial.C (cP j) * Polynomial.X ^ (j.1 + 1)) + Polynomial.C C0) -
        (Polynomial.X ^ d + (∑ j : Fin (d - 1), Polynomial.C (c0 j) * Polynomial.X ^ (j.1 + 1)) + Polynomial.C C0) =
        (∑ j : Fin (d - 1), Polynomial.C (cP j) * Polynomial.X ^ (j.1 + 1)) -
        (∑ j : Fin (d - 1), Polynomial.C (c0 j) * Polynomial.X ^ (j.1 + 1)) := by ring
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sub_mul, ← map_sub]
  have hev_diff : ∀ z : ℤ_[p],
      Pp.eval (z : ℚ_[p]) - Fp.eval (z : ℚ_[p]) = 0 ∨
        (kp : ℤ) ≤ (Pp.eval (z : ℚ_[p]) - Fp.eval (z : ℚ_[p])).valuation := by
    intro z
    rw [← Polynomial.eval_sub, hPp_sub, Polynomial.eval_finset_sum]
    apply padic_val_sum_ge
    intro j _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rcases hP_close j with h0 | hv
    · left; simp [cP, c0, h0]
    · by_cases hz : (z : ℚ_[p]) = 0
      · left; simp [hz]
      · by_cases hcj : cP j - c0 j = 0
        · left; simp [hcj]
        · right
          rw [Padic.valuation_mul hcj (pow_ne_zero _ hz), padic_val_pow hz]
          have hz0 : 0 ≤ (z : ℚ_[p]).valuation :=
            (Padic.norm_le_one_iff_val_nonneg _).mp (PadicInt.norm_le_one z)
          have hpow0 : (0 : ℤ) ≤ ((j.1 + 1 : ℕ) : ℤ) * (z : ℚ_[p]).valuation :=
            mul_nonneg (Nat.cast_nonneg _) hz0
          have hv' : (kp : ℤ) ≤ (cP j - c0 j).valuation := hv
          linarith
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  ·
    have heq : Pp.eval (αp : ℚ_[p]) / ηα - 1 = (Pp.eval (αp : ℚ_[p]) - Fp.eval (αp : ℚ_[p])) / ηα := by
      rw [hFp_α, sub_div, div_self hηα]
    rw [heq]
    rcases hev_diff αp with h0 | hv
    · left; simp [h0]
    · by_cases h0 : Pp.eval (αp : ℚ_[p]) - Fp.eval (αp : ℚ_[p]) = 0
      · left; simp [h0]
      · right
        rw [padic_val_div h0 hηα]
        have hle : ((rα : ℤ) + ηα.valuation).toNat ≤ kp := by omega
        omega
  ·
    have heq : Pp.eval (βp : ℚ_[p]) / ηβ - 1 = (Pp.eval (βp : ℚ_[p]) - Fp.eval (βp : ℚ_[p])) / ηβ := by
      rw [hFp_β, sub_div, div_self hηβ]
    rw [heq]
    rcases hev_diff βp with h0 | hv
    · left; simp [h0]
    · by_cases h0 : Pp.eval (βp : ℚ_[p]) - Fp.eval (βp : ℚ_[p]) = 0
      · left; simp [h0]
      · right
        rw [padic_val_div h0 hηβ]
        have hle : ((rβ : ℤ) + ηβ.valuation).toNat ≤ kp := by omega
        omega
  ·
    intro w hw
    have hPpmk : P.map (algebraMap ℚ ℚ_[p]) = mkP cP := hPp_eq
    rw [hPpmk]
    have hα_le : kα w hw ≤ kp := by
      have h1 : kα w hw ≤ W.sup (fun u => if hu : u ∈ W then kα u hu else 0) := by
        have := Finset.le_sup (f := fun u => if hu : u ∈ W then kα u hu else 0) hw
        simpa [hw] using this
      omega
    have hβ_le : kβ w hw ≤ kp := by
      have h1 : kβ w hw ≤ W.sup (fun u => if hu : u ∈ W then kβ u hu else 0) := by
        have := Finset.le_sup (f := fun u => if hu : u ∈ W then kβ u hu else 0) hw
        simpa [hw] using this
      omega
    refine ⟨hkα w hw cP (fun j => ?_), hkβ w hw cP (fun j => ?_)⟩
    · rcases hP_close j with h0 | hv
      · left; exact h0
      · right; have hv' : (kp : ℤ) ≤ (cP j - c0 j).valuation := hv; omega
    · rcases hP_close j with h0 | hv
      · left; exact h0
      · right; have hv' : (kp : ℤ) ≤ (cP j - c0 j).valuation := hv; omega
  ·
    intro s hs
    let Qdiff : Polynomial ℚ_[p] := Polynomial.C C0⁻¹ * (Pp - Fp)
    have hQdiff_deg : Qdiff.natDegree ≤ d := by
      dsimp only [Qdiff]
      refine le_trans Polynomial.natDegree_mul_le ?_
      simp only [Polynomial.natDegree_C, zero_add]
      rw [hPp_sub]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      refine le_trans Polynomial.natDegree_mul_le ?_
      simp only [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
      have := j.2; omega
    have hQdiff_bd : ∀ j ≤ Qdiff.natDegree,
        Qdiff.coeff j = 0 ∨ (((i + 1) + s * j : ℕ) : ℤ) ≤ (Qdiff.coeff j).valuation := by
      intro j hj
      dsimp only [Qdiff]
      rw [Polynomial.coeff_C_mul, hPp_sub, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      by_cases hmid : 1 ≤ j ∧ j ≤ d - 1
      · have hsum : (∑ k : Fin (d - 1), if j = k.1 + 1 then cP k - c0 k else 0) =
            cP ⟨j - 1, by omega⟩ - c0 ⟨j - 1, by omega⟩ := by
          rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin (d - 1))]
          · simp [Nat.sub_add_cancel hmid.1]
          · intro k _ hne; exact if_neg fun heq => hne (Fin.ext (by dsimp only; omega))
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum]
        rcases hP_close ⟨j - 1, by omega⟩ with h0 | hv
        · left; simp [cP, c0, h0]
        · by_cases hc0 : cP ⟨j - 1, by omega⟩ - c0 ⟨j - 1, by omega⟩ = 0
          · left; simp [hc0]
          · right
            rw [Padic.valuation_mul (inv_ne_zero hC0) hc0, padic_val_inv]
            have hv' : (kp : ℤ) ≤ (cP ⟨j - 1, by omega⟩ - c0 ⟨j - 1, by omega⟩).valuation := hv
            have hsj : s * j ≤ i * d := Nat.mul_le_mul hs (by omega)
            have hkp_ge : i + 1 + i * d ≤ kp := le_max_right _ _
            omega
      · left
        have hsum0 : (∑ k : Fin (d - 1), if j = k.1 + 1 then cP k - c0 k else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => if_neg (by omega)
        rw [hsum0, mul_zero]
    obtain ⟨d1, hd1_mem, hd1⟩ := mem_AsRing_of_poly_coeff_bounds s (i + 1) Qdiff hQdiff_bd
    refine ⟨d1, hd1_mem, ?_⟩
    have hC0R : RatFunc.C C0 ≠ 0 := (_root_.map_ne_zero _).mpr hC0
    have hmul : algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) Qdiff =
        RatFunc.C C0⁻¹ * algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (Pp - Fp) := by
      dsimp only [Qdiff]; rw [map_mul]; rfl
    rw [hmul, map_inv₀] at hd1
    calc algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (Pp - Fp)
        = RatFunc.C C0 * ((RatFunc.C C0)⁻¹ * algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (Pp - Fp)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hC0R, one_mul]
      _ = RatFunc.C C0 * ((p : RatFunc ℚ_[p]) ^ (i + 1) * d1) := by rw [hd1]
      _ = RatFunc.C C0 * (p : RatFunc ℚ_[p]) ^ (i + 1) * d1 := by ring
end B
end OMA.P_arxiv_2611_31549

namespace OMA.P_arxiv_2611_31549
namespace B
open Polynomial RatFunc
noncomputable def prescribedVal (i : ℕ) (p : ℕ) : ℕ :=
  if i = 0 then
    if p = nthPrime 0 then 3 else 0
  else if i % 2 = 1 then
    if p = nthPrime (i + 1) then 3 else 0
  else
    if p = nthPrime (i - 2) then 2
    else if p = nthPrime (i - 1) then 1
    else if p = nthPrime i then 2
    else 0
noncomputable def prescribedSupport (i : ℕ) : Finset ℕ :=
  if i = 0 then {nthPrime 0}
  else if i % 2 = 1 then {nthPrime (i + 1)}
  else {nthPrime (i - 2), nthPrime (i - 1), nthPrime i}
lemma prescribedSupport_prime (i : ℕ) : ∀ p ∈ prescribedSupport i, p.Prime := by
  intro p hp
  unfold prescribedSupport at hp
  split_ifs at hp
  · simp only [Finset.mem_singleton] at hp; rw [hp]; exact nthPrime_prime 0
  · simp only [Finset.mem_singleton] at hp; rw [hp]; exact nthPrime_prime (i + 1)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact nthPrime_prime (i - 2)
    · exact nthPrime_prime (i - 1)
    · exact nthPrime_prime i
lemma prescribedVal_eq_zero_of_not_mem (i p : ℕ) (hp : p ∉ prescribedSupport i) :
    prescribedVal i p = 0 := by
  unfold prescribedVal
  unfold prescribedSupport at hp
  split_ifs at hp ⊢ <;> simp_all
lemma prescribedVal_stageB (n j : ℕ) :
    prescribedVal (stageB n) (nthPrime j) = if j = 2 * n then 3 else 0 := by
  cases n with
  | zero =>
    simp [stageB, prescribedVal, nthPrime_injective.eq_iff]
  | succ n =>
    have h1 : 2 * n + 1 ≠ 0 := by omega
    have h2 : (2 * n + 1) % 2 = 1 := by omega
    have h3 : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
    simp [stageB, prescribedVal, h1, h2, h3, nthPrime_injective.eq_iff]
lemma prescribedVal_stageQ (n j : ℕ) :
    prescribedVal (stageQ n) (nthPrime j) =
      if j = 2 * n then 2 else if j = 2 * n + 1 then 1 else if j = 2 * n + 2 then 2 else 0 := by
  have h1 : 2 * n + 2 ≠ 0 := by omega
  have h2 : (2 * n + 2) % 2 ≠ 1 := by omega
  have h3 : 2 * n + 2 - 2 = 2 * n := by omega
  have h4 : 2 * n + 2 - 1 = 2 * n + 1 := by omega
  simp [stageQ, prescribedVal, h1, h2, h3, h4, nthPrime_injective.eq_iff]
noncomputable def Wfin (i : ℕ) : Finset (WParam i) := by
  classical
  let Aset : Finset ℕ := Finset.Icc 1 (i + 1)
  let Kset : Finset (Fin i → ℤ) :=
    Fintype.piFinset (fun _ : Fin i => Finset.Icc (-(i + 1 : ℤ)) (i + 1 : ℤ))
  exact (Aset ×ˢ Kset).attach.image fun x =>
    have hx := Finset.mem_product.mp x.2
    have ha := Finset.mem_Icc.mp hx.1
    have hk := Fintype.mem_piFinset.mp hx.2
    { a := x.1.1
      ha_pos := ha.1
      ha_le := ha.2
      k := x.1.2
      hk_abs := fun h => abs_le.mpr (Finset.mem_Icc.mp (hk h)) }
lemma mem_Wfin (i : ℕ) (wp : WParam i) : wp ∈ Wfin i := by
  classical
  unfold Wfin
  rw [Finset.mem_image]
  have hmem : (wp.a, wp.k) ∈
      Finset.Icc 1 (i + 1) ×ˢ
        Fintype.piFinset (fun _ : Fin i => Finset.Icc (-(i + 1 : ℤ)) (i + 1 : ℤ)) := by
    rw [Finset.mem_product]
    refine ⟨Finset.mem_Icc.mpr ⟨wp.ha_pos, wp.ha_le⟩, Fintype.mem_piFinset.mpr fun h => ?_⟩
    exact Finset.mem_Icc.mpr (abs_le.mp (wp.hk_abs h))
  refine ⟨⟨(wp.a, wp.k), hmem⟩, Finset.mem_attach _ _, ?_⟩
  cases wp
  rfl
lemma exists_N_for_local_poly {p : ℕ} [Fact p.Prime] {ℓ i : ℕ} (hℓ : ℓ.Prime)
    {αp βp : ℤ_[p]} (hα : (αp : ℚ_[p]) ≠ 0) (hβ : (βp : ℚ_[p]) ≠ 0)
    (hαβ : (αp : ℚ_[p]) ≠ (βp : ℚ_[p]))
    {ηα ηβ : ℚ_[p]} (hηα : ηα ≠ 0) (hηβ : ηβ ≠ 0)
    {J : Polynomial ℚ_[p]} (hJα : J.eval (αp : ℚ_[p]) = ηα) (hJβ : J.eval (βp : ℚ_[p]) = ηβ)
    {ι : Type*} (W : Finset ι) (aOf : ι → ℕ) (Hof : ι → Polynomial ℚ)
    (ha_pos : ∀ w ∈ W, 1 ≤ aOf w)
    (hHα : ∀ w ∈ W, ((Hof w).map (algebraMap ℚ ℚ_[p])).eval (αp : ℚ_[p]) ≠ 0)
    (hHβ : ∀ w ∈ W, ((Hof w).map (algebraMap ℚ ℚ_[p])).eval (βp : ℚ_[p]) ≠ 0) :
    ∃ Np : ℕ, 0 < Np ∧ (ℓ - 1) ∣ Np ∧
      ∀ C0 : ℚ_[p], C0 ≠ 0 → C0.valuation = -(Np : ℤ) →
        let Fp := J + Polynomial.C (C0 / (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).eval 0) *
          Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])
        (∀ s ≤ i,
          (∃ d2 ∈ AsRing p s,
            algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) J =
              RatFunc.C C0 * (p : RatFunc ℚ_[p]) ^ (i + 1) * d2) ∧
          (∀ w ∈ W, ∃ d3 ∈ AsRing p s,
            algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) ((Hof w).map (algebraMap ℚ ℚ_[p])) =
              RatFunc.C C0 * (p : RatFunc ℚ_[p]) ^ (i + 1) * d3)) ∧
        (∀ w ∈ W,
          let vα := polyDerivVal (αp : ℚ_[p]) (Fp ^ aOf w) ((Hof w).map (algebraMap ℚ ℚ_[p]))
          let vβ := polyDerivVal (βp : ℚ_[p]) (Fp ^ aOf w) ((Hof w).map (algebraMap ℚ ℚ_[p]))
          (vα ≠ 0 ∧ vα.valuation ≤ -((i + 1 : ℕ) : ℤ)) ∧
          (vβ ≠ 0 ∧ vβ.valuation ≤ -((i + 1 : ℕ) : ℤ))) := by
  classical
  have hL0 : (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).eval 0 ≠ 0 := by
    rw [Lpoly_eval_zero]; exact mul_ne_zero hα hβ
  have hL'α : (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).derivative.eval (αp : ℚ_[p]) ≠ 0 := by
    rw [Lpoly_deriv_left]; exact sub_ne_zero.mpr hαβ
  have hL'β : (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).derivative.eval (βp : ℚ_[p]) ≠ 0 := by
    rw [Lpoly_deriv_right]; exact sub_ne_zero.mpr hαβ.symm
  let polyNeed : Polynomial ℚ_[p] → ℕ := fun Q =>
    (Finset.range (Q.natDegree + 1)).sup fun j : ℕ =>
      (((i + 1 + i * j : ℕ) : ℤ) - (Q.coeff j).valuation).toNat
  let N_As : ℕ := max (polyNeed J) (W.sup fun w => polyNeed ((Hof w).map (algebraMap ℚ ℚ_[p])))
  let Aα : ι → ℚ_[p] := fun w => polyDerivVal (αp : ℚ_[p]) (J ^ aOf w) ((Hof w).map (algebraMap ℚ ℚ_[p]))
  let Bα : ι → ℚ_[p] := fun w =>
    (aOf w : ℚ_[p]) * ηα ^ (aOf w - 1) * (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).derivative.eval (αp : ℚ_[p]) /
      ((Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).eval 0 * ((Hof w).map (algebraMap ℚ ℚ_[p])).eval (αp : ℚ_[p]))
  let Aβ : ι → ℚ_[p] := fun w => polyDerivVal (βp : ℚ_[p]) (J ^ aOf w) ((Hof w).map (algebraMap ℚ ℚ_[p]))
  let Bβ : ι → ℚ_[p] := fun w =>
    (aOf w : ℚ_[p]) * ηβ ^ (aOf w - 1) * (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).derivative.eval (βp : ℚ_[p]) /
      ((Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).eval 0 * ((Hof w).map (algebraMap ℚ ℚ_[p])).eval (βp : ℚ_[p]))
  let needD : ℚ_[p] → ℚ_[p] → ℕ := fun A B =>
    max ((B.valuation + (i + 1 : ℤ)).toNat + 1) ((B.valuation - A.valuation).toNat + 1)
  let N_D : ℕ := max (W.sup fun w => needD (Aα w) (Bα w)) (W.sup fun w => needD (Aβ w) (Bβ w))
  let N0 : ℕ := max N_As N_D + 1
  have hℓ1 : 0 < ℓ - 1 := Nat.sub_pos_of_lt hℓ.one_lt
  let Np : ℕ := (ℓ - 1) * N0
  have hNp_pos : 0 < Np := Nat.mul_pos hℓ1 (Nat.succ_pos _)
  have hNp_ge : N0 ≤ Np := Nat.le_mul_of_pos_left N0 hℓ1
  refine ⟨Np, hNp_pos, dvd_mul_right _ _, fun C0 hC0 hC0_val => ?_⟩
  have hC0R : RatFunc.C C0 ≠ 0 := (_root_.map_ne_zero _).mpr hC0
  have hAs_of_need : ∀ (Q : Polynomial ℚ_[p]) (s : ℕ), s ≤ i → polyNeed Q ≤ Np →
      ∃ d ∈ AsRing p s,
        algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) Q =
          RatFunc.C C0 * (p : RatFunc ℚ_[p]) ^ (i + 1) * d := by
    intro Q s hs hQneed
    let Q' : Polynomial ℚ_[p] := Polynomial.C C0⁻¹ * Q
    have hQ'_deg : Q'.natDegree ≤ Q.natDegree := by
      dsimp only [Q']; exact le_trans Polynomial.natDegree_mul_le (by simp)
    have hbd : ∀ j ≤ Q'.natDegree,
        Q'.coeff j = 0 ∨ (((i + 1) + s * j : ℕ) : ℤ) ≤ (Q'.coeff j).valuation := by
      intro j hj
      dsimp only [Q']
      rw [Polynomial.coeff_C_mul]
      by_cases hqj : Q.coeff j = 0
      · left; simp [hqj]
      · right
        rw [Padic.valuation_mul (inv_ne_zero hC0) hqj, padic_val_inv, hC0_val, neg_neg]
        have hjmem : j ∈ Finset.range (Q.natDegree + 1) := Finset.mem_range.mpr (by omega)
        have hle : (((i + 1 + i * j : ℕ) : ℤ) - (Q.coeff j).valuation).toNat ≤ polyNeed Q :=
          Finset.le_sup (f := fun j : ℕ => (((i + 1 + i * j : ℕ) : ℤ) - (Q.coeff j).valuation).toNat) hjmem
        have hsj : s * j ≤ i * j := Nat.mul_le_mul_right j hs
        push_cast
        omega
    obtain ⟨d, hd_mem, hd⟩ := mem_AsRing_of_poly_coeff_bounds s (i + 1) Q' hbd
    refine ⟨d, hd_mem, ?_⟩
    have hmul : algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) Q' =
        (RatFunc.C C0)⁻¹ * algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) Q := by
      dsimp only [Q']; rw [map_mul]; exact congrArg (· * _) (map_inv₀ RatFunc.C C0)
    rw [hmul] at hd
    calc algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) Q
        = RatFunc.C C0 * ((RatFunc.C C0)⁻¹ * algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) Q) := by
            rw [← mul_assoc, mul_inv_cancel₀ hC0R, one_mul]
      _ = RatFunc.C C0 * ((p : RatFunc ℚ_[p]) ^ (i + 1) * d) := by rw [hd]
      _ = RatFunc.C C0 * (p : RatFunc ℚ_[p]) ^ (i + 1) * d := by ring
  have hderiv_split : ∀ (γ η : ℚ_[p]) (a : ℕ) (H : Polynomial ℚ_[p]),
      1 ≤ a → J.eval γ = η → (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).eval γ = 0 → H.eval γ ≠ 0 →
      polyDerivVal γ ((J + Polynomial.C (C0 / (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).eval 0) *
          Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])) ^ a) H =
        C0 * ((a : ℚ_[p]) * η ^ (a - 1) * (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).derivative.eval γ /
            ((Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).eval 0 * H.eval γ)) +
          polyDerivVal γ (J ^ a) H := by
    intro γ η a H ha hJγ hLγ hHγ
    unfold polyDerivVal polyDerivNum
    rw [Polynomial.derivative_pow, Polynomial.derivative_pow]
    have hFp_ev : (J + Polynomial.C (C0 / (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).eval 0) *
        Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).eval γ = η := by
      simp [hJγ, hLγ]
    have hFp_d : (J + Polynomial.C (C0 / (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).eval 0) *
        Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).derivative.eval γ =
        J.derivative.eval γ + C0 / (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).eval 0 *
          (Lpoly (αp : ℚ_[p]) (βp : ℚ_[p])).derivative.eval γ := by
      simp [Polynomial.derivative_add, Polynomial.derivative_mul]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      hFp_ev, hFp_d, hJγ]
    field_simp [hL0, hHγ]
    ring
  dsimp only
  refine ⟨fun s hs => ⟨?_, fun w hw => ?_⟩, fun w hw => ⟨?_, ?_⟩⟩
  · exact hAs_of_need J s hs (by omega)
  · have hle : polyNeed ((Hof w).map (algebraMap ℚ ℚ_[p])) ≤ N_As :=
      le_trans (Finset.le_sup (f := fun u => polyNeed ((Hof u).map (algebraMap ℚ ℚ_[p]))) hw)
        (le_max_right _ _)
    exact hAs_of_need _ s hs (by omega)
  ·
    rw [hderiv_split (αp : ℚ_[p]) ηα (aOf w) ((Hof w).map (algebraMap ℚ ℚ_[p]))
      (ha_pos w hw) hJα (Lpoly_eval_left _ _) (hHα w hw)]
    have hBne : Bα w ≠ 0 := by
      dsimp only [Bα]
      have ha_ne : (aOf w : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ha_pos w hw; omega)
      exact div_ne_zero (mul_ne_zero (mul_ne_zero ha_ne (pow_ne_zero _ hηα)) hL'α)
        (mul_ne_zero hL0 (hHα w hw))
    have hCB_ne : C0 * Bα w ≠ 0 := mul_ne_zero hC0 hBne
    have hCB_val : (C0 * Bα w).valuation = -(Np : ℤ) + (Bα w).valuation := by
      rw [Padic.valuation_mul hC0 hBne, hC0_val]
    have hneed_le : needD (Aα w) (Bα w) ≤ Np := by
      have h1 : needD (Aα w) (Bα w) ≤ W.sup (fun u => needD (Aα u) (Bα u)) :=
        Finset.le_sup (f := fun u => needD (Aα u) (Bα u)) hw
      omega
    have hadd := padic_val_add_eq_left (p := p) hCB_ne (y := Aα w) (by
      right; rw [hCB_val]; dsimp only [needD] at hneed_le; omega)
    refine ⟨hadd.1, ?_⟩
    rw [hadd.2, hCB_val]
    dsimp only [needD] at hneed_le
    omega
  ·
    rw [hderiv_split (βp : ℚ_[p]) ηβ (aOf w) ((Hof w).map (algebraMap ℚ ℚ_[p]))
      (ha_pos w hw) hJβ (Lpoly_eval_right _ _) (hHβ w hw)]
    have hBne : Bβ w ≠ 0 := by
      dsimp only [Bβ]
      have ha_ne : (aOf w : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ha_pos w hw; omega)
      exact div_ne_zero (mul_ne_zero (mul_ne_zero ha_ne (pow_ne_zero _ hηβ)) hL'β)
        (mul_ne_zero hL0 (hHβ w hw))
    have hCB_ne : C0 * Bβ w ≠ 0 := mul_ne_zero hC0 hBne
    have hCB_val : (C0 * Bβ w).valuation = -(Np : ℤ) + (Bβ w).valuation := by
      rw [Padic.valuation_mul hC0 hBne, hC0_val]
    have hneed_le : needD (Aβ w) (Bβ w) ≤ Np := by
      have h1 : needD (Aβ w) (Bβ w) ≤ W.sup (fun u => needD (Aβ u) (Bβ u)) :=
        Finset.le_sup (f := fun u => needD (Aβ u) (Bβ u)) hw
      omega
    have hadd := padic_val_add_eq_left (p := p) hCB_ne (y := Aβ w) (by
      right; rw [hCB_val]; dsimp only [needD] at hneed_le; omega)
    refine ⟨hadd.1, ?_⟩
    rw [hadd.2, hCB_val]
    dsimp only [needD] at hneed_le
    omega
end B
end OMA.P_arxiv_2611_31549

namespace OMA.P_arxiv_2611_31549
namespace B
open Polynomial RatFunc
lemma Bpoly_congr {F1 F2 : ℕ → Polynomial ℚ} {K1 K2 : ℕ → ℕ} {h : ℕ}
    (hF : ∀ j < h, F1 j = F2 j) (hK : K1 h = K2 h) :
    Bpoly F1 K1 h = Bpoly F2 K2 h := by
  unfold Bpoly
  rw [hK]
  congr 1
  exact Finset.prod_congr rfl fun j hj => hF j (Finset.mem_range.mp hj)
lemma Ufunc_congr {F1 F2 : ℕ → Polynomial ℚ} {K1 K2 : ℕ → ℕ} {h : ℕ}
    (hF : ∀ j ≤ h, F1 j = F2 j) (hK : K1 h = K2 h) :
    Ufunc F1 K1 h = Ufunc F2 K2 h := by
  unfold Ufunc
  rw [hF h le_rfl, Bpoly_congr (fun j hj => hF j hj.le) hK]
lemma uExponents_congr {K1 K2 : ℕ → ℕ} :
    ∀ {h : ℕ}, (∀ j < h, K1 j = K2 j) → ∀ k : Fin h → ℤ, uExponents K1 h k = uExponents K2 h k
  | 0, _, _ => by funext j; exact j.elim0
  | h + 1, hK, k => by
    funext j
    simp only [uExponents]
    by_cases hj : j.1 < h
    · simp only [hj, ↓reduceDIte]
      rw [uExponents_congr (fun m hm => hK m (Nat.lt_succ_of_lt hm)), hK h (Nat.lt_succ_self h)]
    · simp only [hj, ↓reduceDIte]
lemma Hpoly_congr {F1 F2 : ℕ → Polynomial ℚ} {K1 K2 : ℕ → ℕ} {h : ℕ}
    (hF : ∀ j < h, F1 j = F2 j) (hK : ∀ j ≤ h, K1 j = K2 j) (wp : WParam h) :
    Hpoly F1 K1 h wp = Hpoly F2 K2 h wp := by
  unfold Hpoly
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [hF j.1 j.2, hK h le_rfl, uExponents_congr (fun m hm => hK m hm.le)]
lemma wFunc_congr {F1 F2 : ℕ → Polynomial ℚ} {K1 K2 : ℕ → ℕ} {h : ℕ}
    (hF : ∀ j ≤ h, F1 j = F2 j) (hK : ∀ j ≤ h, K1 j = K2 j) (wp : WParam h) :
    wFunc F1 K1 h wp = wFunc F2 K2 h wp := by
  unfold wFunc
  rw [Ufunc_congr hF (hK h le_rfl)]
  congr 1
  exact Finset.prod_congr rfl fun j _ =>
    congrArg (· ^ wp.k j) (Ufunc_congr (fun m hm => hF m (le_trans hm j.2.le)) (hK j.1 j.2.le))
lemma aFunc_congr {F1 F2 : ℕ → Polynomial ℚ} {K1 K2 : ℕ → ℕ} :
    ∀ {n : ℕ}, (∀ j ≤ 2 * n, F1 j = F2 j) → (∀ j ≤ 2 * n, K1 j = K2 j) →
      aFunc F1 K1 n = aFunc F2 K2 n
  | 0, _, _ => rfl
  | n + 1, hF, hK => by
    simp only [aFunc, bFunc, qFunc]
    rw [aFunc_congr (fun j hj => hF j (by omega)) (fun j hj => hK j (by omega)),
      Ufunc_congr (fun j hj => hF j (by simp only [stageB] at hj; omega))
        (hK (stageB (n + 1)) (by simp only [stageB]; omega)),
      Ufunc_congr (fun j hj => hF j (by simp only [stageQ] at hj; omega))
        (hK (stageQ n) (by simp only [stageQ]; omega))]
lemma wFunc_eq_div_Hpoly_of_monic {F : ℕ → Polynomial ℚ} {K : ℕ → ℕ} {i : ℕ}
    (hmon : ∀ j ≤ i, (F j).Monic) (wp : WParam i)
    (hpos : ∀ h : Fin i, 1 ≤ (wp.a : ℤ) * (K i : ℤ) - uExponents K i wp.k h) :
    wFunc F K i wp =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (F i ^ wp.a) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Hpoly F K i wp) := by
  have hFne : ∀ j ≤ i, algebraMap (Polynomial ℚ) (RatFunc ℚ) (F j) ≠ 0 := by
    intro j hj
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ))]
    exact (hmon j hj).ne_zero
  have hprod : ∀ m ≤ i, ∀ (k : Fin m → ℤ),
      (∏ h : Fin m, (Ufunc F K h.1) ^ (k h)) =
        ∏ h : Fin m, (algebraMap (Polynomial ℚ) (RatFunc ℚ) (F h.1)) ^ (uExponents K m k h) := by
    intro m hm
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hm) (fun h => k h.castSucc)]
      have hUm : Ufunc F K m =
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (F m) /
            (∏ h : Fin m, algebraMap (Polynomial ℚ) (RatFunc ℚ) (F h.1)) ^ (K m) := by
        simp [Ufunc, Bpoly, map_pow, map_prod, ← Fin.prod_univ_eq_prod_range]
      rw [hUm, div_zpow, ← zpow_natCast, ← zpow_mul, ← Finset.prod_zpow]
      rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
      have hinv : (∏ x : Fin m, (algebraMap (Polynomial ℚ) (RatFunc ℚ) (F x.1) ^ ((K m : ℤ) * k (Fin.last m)))⁻¹) =
          ∏ x : Fin m, algebraMap (Polynomial ℚ) (RatFunc ℚ) (F x.1) ^ (-((K m : ℤ) * k (Fin.last m))) :=
        Finset.prod_congr rfl fun x _ => (zpow_neg _ _).symm
      rw [hinv, ← mul_assoc, mul_right_comm, ← Finset.prod_mul_distrib]
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun x _ => ?_
        rw [← zpow_add₀ (hFne x.1 (by omega))]
        congr 1
        simp only [uExponents, Fin.val_castSucc, x.2, ↓reduceDIte, Fin.eta, Fin.last, sub_eq_add_neg]
      · simp [uExponents, Fin.last]
  unfold wFunc
  rw [hprod i le_rfl wp.k]
  have hUi : Ufunc F K i =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (F i) /
        (∏ h : Fin i, algebraMap (Polynomial ℚ) (RatFunc ℚ) (F h.1)) ^ (K i) := by
    simp [Ufunc, Bpoly, map_pow, map_prod, ← Fin.prod_univ_eq_prod_range]
  rw [hUi, div_pow, ← pow_mul, ← Finset.prod_pow, div_mul_eq_mul_div, ← map_pow]
  rw [eq_div_iff (by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ))]
    unfold Hpoly
    exact Finset.prod_ne_zero_iff.mpr fun h _ => pow_ne_zero _ (hmon h.1 h.2.le).ne_zero)]
  rw [div_mul_eq_mul_div, div_eq_iff (Finset.prod_ne_zero_iff.mpr fun h _ => pow_ne_zero _ (hFne h.1 h.2.le))]
  rw [mul_assoc]
  congr 1
  simp only [Hpoly, map_prod, map_pow]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun h _ => ?_
  have hp := hpos h
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hFne h.1 h.2.le)]
  congr 1
  have hcomm : ((K i * wp.a : ℕ) : ℤ) = (wp.a : ℤ) * (K i : ℤ) := by push_cast; ring
  rw [hcomm]
  omega
structure StageState
    (enum : ℕ → AlgebraicClosure ℚ)
    (α : ∀ (p : ℕ) [Fact p.Prime], ℤ_[p])
    (hα_trans : ∀ (p : ℕ) [Fact p.Prime], ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval (α p : ℚ_[p]) P ≠ 0)
    (hα_val : ∀ (p : ℕ) [Fact p.Prime], ((α p : ℚ_[p])).valuation = if p = 2 then 2 else 1)
    (i : ℕ) where
  F : ℕ → Polynomial ℚ
  K : ℕ → ℕ
  M : ℕ → ℕ
  S : ℕ → Finset ℕ
  assigned : Finset ℕ
  assigned_prime : ∀ p ∈ assigned, p.Prime
  assigned_zero : i = 0 → assigned = ∅
  β : ∀ (p : ℕ) [Fact p.Prime], ℤ_[p]
  w : ℕ → ℕ
  β_trans : ∀ (p : ℕ) [Fact p.Prime], ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval (β p : ℚ_[p]) P ≠ 0
  β_val : ∀ (p : ℕ) [Fact p.Prime], ((β p : ℚ_[p])).valuation = 0
  F_monic : ∀ h < i, (F h).Monic
  F_irred : ∀ h < i, Irreducible (F h)
  F_deg_ge : ∀ h < i, 5 ≤ (F h).natDegree
  F_deg_mono : ∀ h1 < i, ∀ h2 < i, h1 < h2 → (F h1).natDegree < (F h2).natDegree
  F_eval0 : ∀ h < i, (F h).eval 0 ≠ 0
  M_big : ∀ h < i, 2 ^ (4 + ∑ j ∈ Finset.range (h + 1), (F j).natDegree) < M h
  M_mono : ∀ h1 < i, ∀ h2 < i, h1 < h2 → M h1 < M h2
  S_prime : ∀ h < i, ∀ p ∈ S h, p.Prime
  S_le_M : ∀ h < i, ∀ p, p.Prime → p ≤ M h → p ∈ S h
  S_supp : ∀ h < i, ∀ p ∈ prescribedSupport h, p ∈ S h
  S_sub_assigned : ∀ h < i, S h ⊆ assigned
  w_prop : ∀ p ∈ assigned, ∀ [Fact p.Prime],
    (∃ t : ℤ_[p], β p = (w p : ℤ_[p]) + (p : ℤ_[p]) * t) ∧
    (0 < i → M 0 < p → Nat.log 2 p ≤ w p ∧ w p ≤ 2 * Nat.log 2 p)
  F_outside_S : ∀ h < i, ∀ (p : ℕ) [Fact p.Prime], p ∉ S h →
    (∀ j, 0 ≤ (((F h).coeff j : ℚ) : ℚ_[p]).valuation) ∧
    (((F h).eval 0 : ℚ) : ℚ_[p]).valuation = 0
  U_val_α : ∀ h < i, ∀ p ∈ assigned, ∀ [Fact p.Prime],
    valTrans (hα_trans p) (Ufunc F K h) = (prescribedVal h p : ℤ)
  U_val_β : ∀ h < i, ∀ p ∈ assigned, ∀ [Fact p.Prime],
    valTrans (β_trans p) (Ufunc F K h) = 0
  H_exp_pos : ∀ h < i, ∀ wp : WParam h, ∀ j : Fin h,
    1 ≤ (wp.a : ℤ) * (K h : ℤ) - uExponents K h wp.k j
  H_deg_lt : ∀ h < i, ∀ wp : WParam h,
    (Hpoly F K h wp).natDegree < wp.a * (F h).natDegree
  a_congr_stage : ∀ n, stageQ n < i → ∀ p ∈ S (stageQ n), ∀ [Fact p.Prime],
    prescribedVal (stageQ n) p = 0 →
      (valTrans (hα_trans p) (aFunc F K n * bFunc F K (n + 1)) = 0 →
        evalTrans (hα_trans p) (aFunc F K (n + 1)) - 1 = 0 ∨
          (max 1 n : ℤ) ≤ (evalTrans (hα_trans p) (aFunc F K (n + 1)) - 1).valuation) ∧
      (valTrans (β_trans p) (aFunc F K n * bFunc F K (n + 1)) = 0 →
        evalTrans (β_trans p) (aFunc F K (n + 1)) - 1 = 0 ∨
          (max 1 n : ℤ) ≤ (evalTrans (β_trans p) (aFunc F K (n + 1)) - 1).valuation)
  sep_stage : ∀ h < i, ∀ t1 < h, ∀ t2 < h, enum t1 ≠ enum t2 →
    (∀ j < h, Polynomial.aeval (enum t1) (F j) ≠ 0) →
    (∀ j < h, Polynomial.aeval (enum t2) (F j) ≠ 0) →
    ∀ wp : WParam h,
      Polynomial.aeval (enum t1) (F h ^ wp.a) * Polynomial.aeval (enum t2) (Hpoly F K h wp) ≠
        Polynomial.aeval (enum t2) (F h ^ wp.a) * Polynomial.aeval (enum t1) (Hpoly F K h wp)
  deriv_stage : ∀ h < i, ∀ t < h,
    (∀ j < h, Polynomial.aeval (enum t) (F j) ≠ 0) →
    ∀ wp : WParam h,
      polyDerivNum (enum t)
        ((F h ^ wp.a).map (algebraMap ℚ (AlgebraicClosure ℚ)))
        ((Hpoly F K h wp).map (algebraMap ℚ (AlgebraicClosure ℚ))) ≠ 0
  deriv_padic_stage : ∀ h < i, ∀ p ∈ S h, ∀ [Fact p.Prime], ∀ wp : WParam h,
    let P := (F h ^ wp.a).map (algebraMap ℚ ℚ_[p])
    let Q := (Hpoly F K h wp).map (algebraMap ℚ ℚ_[p])
    (polyDerivVal (α p : ℚ_[p]) P Q ≠ 0 ∧ (polyDerivVal (α p : ℚ_[p]) P Q).valuation ≤ -((h + 1 : ℕ) : ℤ)) ∧
    (polyDerivVal (β p : ℚ_[p]) P Q ≠ 0 ∧ (polyDerivVal (β p : ℚ_[p]) P Q).valuation ≤ -((h + 1 : ℕ) : ℤ))
  div_est_stage : ∀ h < i, ∀ p ∈ S h, ∀ [Fact p.Prime], ∀ s ≤ h, ∀ wp : WParam h,
    ∃ u v : RatFunc ℚ_[p], u ∈ AsRing p s ∧ v ∈ AsRing p s ∧
      (gPoly p s (α p : ℚ_[p]) (β p : ℚ_[p])) ^ wp.a / (p : RatFunc ℚ_[p]) ^ (h + 1) =
        u + v * ratFuncMap ℚ_[p] (wFunc F K h wp)
def StageExtends
    {enum : ℕ → AlgebraicClosure ℚ}
    {α : ∀ (p : ℕ) [Fact p.Prime], ℤ_[p]}
    {hα_trans : ∀ (p : ℕ) [Fact p.Prime], ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval (α p : ℚ_[p]) P ≠ 0}
    {hα_val : ∀ (p : ℕ) [Fact p.Prime], ((α p : ℚ_[p])).valuation = if p = 2 then 2 else 1}
    {i : ℕ} (st : StageState enum α hα_trans hα_val i)
    (st' : StageState enum α hα_trans hα_val (i + 1)) : Prop :=
  (∀ h < i, st'.F h = st.F h ∧ st'.K h = st.K h ∧ st'.M h = st.M h ∧ st'.S h = st.S h) ∧
  st.assigned ⊆ st'.assigned ∧
  (∀ p ∈ st.assigned, ∀ [Fact p.Prime], st'.β p = st.β p ∧ st'.w p = st.w p)
lemma exists_stageZero
    (enum : ℕ → AlgebraicClosure ℚ)
    (α : ∀ (p : ℕ) [Fact p.Prime], ℤ_[p])
    (hα_trans : ∀ (p : ℕ) [Fact p.Prime], ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval (α p : ℚ_[p]) P ≠ 0)
    (hα_val : ∀ (p : ℕ) [Fact p.Prime], ((α p : ℚ_[p])).valuation = if p = 2 then 2 else 1) :
    Nonempty (StageState enum α hα_trans hα_val 0) := by
  have hex : ∀ (p : ℕ) [Fact p.Prime], ∃ z : ℤ_[p],
      (∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval (z : ℚ_[p]) P ≠ 0) ∧
      ((z : ℚ_[p])).valuation = 0 := by
    intro p _
    have hnd : ¬ (p ∣ 1) := by
      intro h; exact (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp h)
    obtain ⟨z, ht, hv, _⟩ := exists_beta p 1 hnd
    exact ⟨z, ht, hv⟩
  choose β0 hβ0_trans hβ0_val using hex
  refine ⟨{
    F := fun _ => Polynomial.X
    K := fun _ => 1
    M := fun _ => 0
    S := fun _ => ∅
    assigned := ∅
    assigned_prime := by intro p hp; simp at hp
    assigned_zero := fun _ => rfl
    β := β0
    w := fun _ => 1
    β_trans := hβ0_trans
    β_val := hβ0_val
    F_monic := by intro h hh; omega
    F_irred := by intro h hh; omega
    F_deg_ge := by intro h hh; omega
    F_deg_mono := by intro h1 h1i; omega
    F_eval0 := by intro h hh; omega
    M_big := by intro h hh; omega
    M_mono := by intro h1 h1i; omega
    S_prime := by intro h hh; omega
    S_le_M := by intro h hh; omega
    S_supp := by intro h hh; omega
    S_sub_assigned := by intro h hh; omega
    w_prop := by intro p hp; simp at hp
    F_outside_S := by intro h hh; omega
    U_val_α := by intro h hh; omega
    U_val_β := by intro h hh; omega
    H_exp_pos := by intro h hh; omega
    H_deg_lt := by intro h hh; omega
    a_congr_stage := by intro n hn; simp only [stageQ] at hn; omega
    sep_stage := by intro h hh; omega
    deriv_stage := by intro h hh; omega
    deriv_padic_stage := by intro h hh; omega
    div_est_stage := by intro h hh; omega
  }⟩
set_option maxHeartbeats 800000 in
lemma exists_stageStep
    {enum : ℕ → AlgebraicClosure ℚ}
    {α : ∀ (p : ℕ) [Fact p.Prime], ℤ_[p]}
    {hα_trans : ∀ (p : ℕ) [Fact p.Prime], ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval (α p : ℚ_[p]) P ≠ 0}
    {hα_val : ∀ (p : ℕ) [Fact p.Prime], ((α p : ℚ_[p])).valuation = if p = 2 then 2 else 1}
    {i : ℕ} (st : StageState enum α hα_trans hα_val i) :
    ∃ st' : StageState enum α hα_trans hα_val (i + 1), StageExtends st st' := by
  classical
  let maxExp : ℕ := (Wfin i).sup fun wp => Finset.univ.sup fun h : Fin i =>
    (uExponents st.K i wp.k h).natAbs
  let Ki : ℕ := maxExp + 1
  let K' : ℕ → ℕ := fun j => if j = i then Ki else st.K j
  have hK'_lt : ∀ j < i, K' j = st.K j := fun j hj => if_neg hj.ne
  have hK'_i : K' i = Ki := if_pos rfl
  have hH_exp_i : ∀ (wp : WParam i) (h : Fin i),
      1 ≤ (wp.a : ℤ) * (K' i : ℤ) - uExponents K' i wp.k h := by
    intro wp h
    rw [hK'_i, uExponents_congr hK'_lt]
    have hle : (uExponents st.K i wp.k h).natAbs ≤ maxExp := by
      have h1 : (uExponents st.K i wp.k h).natAbs ≤
          Finset.univ.sup (fun h' : Fin i => (uExponents st.K i wp.k h').natAbs) :=
        Finset.le_sup (f := fun h' : Fin i => (uExponents st.K i wp.k h').natAbs) (Finset.mem_univ h)
      exact le_trans h1 (Finset.le_sup (f := fun wp' => Finset.univ.sup fun h' : Fin i =>
        (uExponents st.K i wp'.k h').natAbs) (mem_Wfin i wp))
    have ha1 : 1 ≤ wp.a := wp.ha_pos
    have hmul : (Ki : ℤ) ≤ (wp.a : ℤ) * (Ki : ℤ) := by nlinarith
    have habs : uExponents st.K i wp.k h ≤ (maxExp : ℤ) := by
      have := Int.le_natAbs (a := uExponents st.K i wp.k h); omega
    omega
  let H_i : WParam i → Polynomial ℚ := fun wp => Hpoly st.F K' i wp
  let maxPrevDeg : ℕ := (Finset.range i).sup fun h => (st.F h).natDegree
  let maxHdeg : ℕ := (Wfin i).sup fun wp => (H_i wp).natDegree
  let di : ℕ := max (max maxPrevDeg maxHdeg + 1) 5
  have hdi_ge5 : 5 ≤ di := le_max_right _ _
  have hdi_prev : ∀ h < i, (st.F h).natDegree < di := by
    intro h hh
    have hle : (st.F h).natDegree ≤ maxPrevDeg :=
      Finset.le_sup (f := fun j => (st.F j).natDegree) (Finset.mem_range.mpr hh)
    omega
  have hdi_H : ∀ wp : WParam i, (H_i wp).natDegree < wp.a * di := by
    intro wp
    have hle : (H_i wp).natDegree ≤ maxHdeg :=
      Finset.le_sup (f := fun u => (H_i u).natDegree) (mem_Wfin i wp)
    have ha1 : 1 ≤ wp.a := wp.ha_pos
    have h1 : di ≤ wp.a * di := Nat.le_mul_of_pos_left di ha1
    omega
  let sumPrevDeg : ℕ := ∑ j ∈ Finset.range i, (st.F j).natDegree
  let prevM : ℕ := if hi : 0 < i then st.M (i - 1) else 0
  let Mi : ℕ := max (2 ^ (4 + (sumPrevDeg + di)) + 1) (prevM + 1)
  have hMi_big : 2 ^ (4 + (sumPrevDeg + di)) < Mi := by omega
  have hMi_mono : ∀ h < i, st.M h < Mi := by
    intro h hh
    have hi : 0 < i := by omega
    have hprevM : prevM = st.M (i - 1) := dif_pos hi
    by_cases heq : h = i - 1
    · rw [heq]; omega
    · have hlt := st.M_mono h hh (i - 1) (by omega) (by omega)
      omega
  let Si : Finset ℕ :=
    ((Finset.range (Mi + 1)).filter Nat.Prime) ∪ st.assigned ∪ prescribedSupport i
  have hSi_prime : ∀ p ∈ Si, p.Prime := by
    intro p hp
    simp only [Si, Finset.mem_union, Finset.mem_filter] at hp
    rcases hp with (⟨_, hp⟩ | hp) | hp
    · exact hp
    · exact st.assigned_prime p hp
    · exact prescribedSupport_prime i p hp
  have hSi_le_M : ∀ p, p.Prime → p ≤ Mi → p ∈ Si := by
    intro p hp hle
    simp only [Si, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    left; left; exact ⟨by omega, hp⟩
  have hSi_supp : ∀ p ∈ prescribedSupport i, p ∈ Si := by
    intro p hp; simp only [Si, Finset.mem_union]; right; exact hp
  have hst_sub_Si : st.assigned ⊆ Si := by
    intro p hp; simp only [Si, Finset.mem_union]; left; right; exact hp
  obtain ⟨ℓ, hℓ_ge, hℓ_prime⟩ := Nat.exists_infinite_primes (max Mi (Si.sup id) + 1)
  have hℓ_gt_Mi : Mi < ℓ := by omega
  have hℓ_not_Si : ℓ ∉ Si := by
    intro hmem
    have hle : ℓ ≤ Si.sup id := Finset.le_sup (f := id) hmem
    omega
  have hℓ_not_assigned : ℓ ∉ st.assigned := fun h => hℓ_not_Si (hst_sub_Si h)
  let assigned' : Finset ℕ := insert ℓ Si
  have hassigned'_prime : ∀ p ∈ assigned', p.Prime := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpS
    · exact hℓ_prime
    · exact hSi_prime p hpS
  have hnew_big : ∀ p, p.Prime → p ∉ st.assigned → (0 < i ∨ p = ℓ) →
      2 ^ (4 + ∑ h : Fin i, (st.F h.1).natDegree) < p := by
    intro p hp hnot hcase
    have hsum_eq : (∑ h : Fin i, (st.F h.1).natDegree) = sumPrevDeg :=
      Fin.sum_univ_eq_sum_range (fun j => (st.F j).natDegree) i
    rw [hsum_eq]
    rcases hcase with hi | rfl
    · have hgt : st.M (i - 1) < p := by
        by_contra hle
        push Not at hle
        exact hnot (st.S_sub_assigned (i - 1) (by omega) (st.S_le_M (i - 1) (by omega) p hp hle))
      have hMbig := st.M_big (i - 1) (by omega)
      have hidx : i - 1 + 1 = i := Nat.sub_add_cancel hi
      rw [hidx] at hMbig
      exact lt_trans hMbig hgt
    · have hpow_le : 2 ^ (4 + sumPrevDeg) ≤ 2 ^ (4 + (sumPrevDeg + di)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have hex_new_β : ∀ (p : ℕ) [Fact p.Prime],
      ∃ (z : ℤ_[p]) (wp : ℕ),
        (∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval (z : ℚ_[p]) P ≠ 0) ∧
        ((z : ℚ_[p])).valuation = 0 ∧
        (p ∈ st.assigned → z = st.β p ∧ wp = st.w p) ∧
        (p ∈ assigned' → p ∉ st.assigned →
          (∃ t : ℤ_[p], z = (wp : ℤ_[p]) + (p : ℤ_[p]) * t) ∧
          (∀ h < i, (Polynomial.aeval (z : ℚ_[p]) (st.F h)).valuation = 0) ∧
          ((0 < i ∨ p = ℓ) → Nat.log 2 p ≤ wp ∧ wp ≤ 2 * Nat.log 2 p ∧ 1 < wp ∧ wp < p)) := by
    intro p _
    by_cases hmem : p ∈ st.assigned
    · exact ⟨st.β p, st.w p, st.β_trans p, st.β_val p, fun _ => ⟨rfl, rfl⟩,
        fun _ hnot => absurd hmem hnot⟩
    · by_cases hmem' : p ∈ assigned'
      · by_cases hbig_case : 0 < i ∨ p = ℓ
        · have hbig := hnew_big p Fact.out hmem hbig_case
          have hmon_prev : ∀ h : Fin i, (st.F h.1).Monic := fun h => st.F_monic h.1 h.2
          have hint_prev : ∀ h : Fin i, ∀ j, 0 ≤ (((st.F h.1).coeff j : ℚ) : ℚ_[p]).valuation := by
            intro h j
            have hpnotS : p ∉ st.S h.1 := fun hs => hmem (st.S_sub_assigned h.1 h.2 hs)
            exact (st.F_outside_S h.1 h.2 p hpnotS).1 j
          obtain ⟨wp, hw_lo, hw_hi, hw_gt1, hw_ltp, hw_avoid⟩ :=
            exists_guard_residue (fun h : Fin i => st.F h.1) p hmon_prev hint_prev hbig
          have hnd : ¬ (p ∣ wp) := Nat.not_dvd_of_pos_of_lt (by omega) hw_ltp
          obtain ⟨z, hz_trans, hz_val, t, ht⟩ := exists_beta p wp hnd
          refine ⟨z, wp, hz_trans, hz_val, fun h => absurd h hmem, fun _ _ => ?_⟩
          refine ⟨⟨t, ht⟩, fun h hh => hw_avoid z ⟨t, ht⟩ ⟨h, hh⟩,
            fun _ => ⟨hw_lo, hw_hi, hw_gt1, hw_ltp⟩⟩
        ·
          have hi0 : i = 0 := by omega
          have hnd : ¬ (p ∣ 1) := fun hd => (Fact.out : p.Prime).ne_one (Nat.dvd_one.mp hd)
          obtain ⟨z, hz_trans, hz_val, t, ht⟩ := exists_beta p 1 hnd
          refine ⟨z, 1, hz_trans, hz_val, fun h => absurd h hmem, fun _ _ => ?_⟩
          exact ⟨⟨t, ht⟩, fun h hh => by omega, fun h => absurd h hbig_case⟩
      · exact ⟨st.β p, st.w p, st.β_trans p, st.β_val p, fun _ => ⟨rfl, rfl⟩,
          fun h => absurd h hmem'⟩
  choose β' w' hβ'_trans hβ'_val hβ'_old hβ'_new using hex_new_β
  let wNat : ℕ → ℕ := fun p =>
    if hp : p.Prime then
      haveI : Fact p.Prime := ⟨hp⟩
      w' p
    else 1
  have hwNat_eq : ∀ (p : ℕ) [Fact p.Prime], wNat p = w' p := by
    intro p hp
    have hpr : p.Prime := Fact.out
    simp only [wNat, hpr, ↓reduceDIte]
  have hF_prev_val_α_new : ∀ h < i, ∀ p ∈ assigned', p ∉ st.assigned → ∀ [Fact p.Prime],
      (Polynomial.aeval (α p : ℚ_[p]) (st.F h)).valuation = 0 := by
    intro h hh p _ hpnot _
    have hpnotS : p ∉ st.S h := fun hs => hpnot (st.S_sub_assigned h hh hs)
    have hout := st.F_outside_S h hh p hpnotS
    have hα_pos : 1 ≤ (α p : ℚ_[p]).valuation := by
      rw [hα_val p]; split_ifs <;> omega
    exact p_integral_eval_alpha_unit (st.F h) hout.1 (st.F_eval0 h hh) hout.2 (α p) hα_pos
  have hF_prev_val_β_new : ∀ h < i, ∀ p ∈ assigned', p ∉ st.assigned → ∀ [Fact p.Prime],
      (Polynomial.aeval (β' p : ℚ_[p]) (st.F h)).valuation = 0 :=
    fun h hh p hp hpnot _ => (hβ'_new p hp hpnot).2.1 h hh
  have hBpoly_val_zero : ∀ {m : ℕ} (hm : m ≤ i) (p : ℕ) [Fact p.Prime] {γ : ℚ_[p]}
      (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0),
      (∀ j < m, (Polynomial.aeval γ (st.F j)).valuation = 0) →
      (Polynomial.aeval γ (Bpoly st.F K' m)).valuation = 0 := by
    intro m hm p _ γ hγ hFv
    unfold Bpoly
    rw [map_pow, map_prod]
    have hprod_ne : (∏ j ∈ Finset.range m, Polynomial.aeval γ (st.F j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj =>
        hγ (st.F j) (st.F_monic j (lt_of_lt_of_le (Finset.mem_range.mp hj) hm)).ne_zero
    rw [padic_val_pow hprod_ne]
    have hprod_v : ∀ (T : Finset ℕ), (∀ j ∈ T, j < m) →
        (∏ j ∈ T, Polynomial.aeval γ (st.F j)).valuation = 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert j T hjT ih =>
        intro hT
        rw [Finset.prod_insert hjT]
        have hj := hT j (Finset.mem_insert_self j T)
        have h1 : Polynomial.aeval γ (st.F j) ≠ 0 :=
          hγ (st.F j) (st.F_monic j (lt_of_lt_of_le hj hm)).ne_zero
        have h2 : (∏ r ∈ T, Polynomial.aeval γ (st.F r)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun r hr =>
            hγ (st.F r) (st.F_monic r (lt_of_lt_of_le (hT r (Finset.mem_insert_of_mem hr)) hm)).ne_zero
        rw [Padic.valuation_mul h1 h2, hFv j hj, ih (fun r hr => hT r (Finset.mem_insert_of_mem hr)), add_zero]
    rw [hprod_v (Finset.range m) (fun j hj => Finset.mem_range.mp hj), mul_zero]
  have hU_prev_α : ∀ h < i, ∀ p ∈ assigned', ∀ [Fact p.Prime],
      valTrans (hα_trans p) (Ufunc st.F K' h) = (prescribedVal h p : ℤ) := by
    intro h hh p hp _
    rw [Ufunc_congr (fun _ _ => rfl) (hK'_lt h hh)]
    by_cases hold : p ∈ st.assigned
    · exact st.U_val_α h hh p hold
    · have hpnotS : p ∉ st.S h := fun hs => hold (st.S_sub_assigned h hh hs)
      have hpres0 : prescribedVal h p = 0 :=
        prescribedVal_eq_zero_of_not_mem h p (fun hmem => hpnotS (st.S_supp h hh p hmem))
      rw [hpres0]
      unfold valTrans Ufunc
      rw [map_div₀, evalTrans_algebraMap, evalTrans_algebraMap]
      have h1 : Polynomial.aeval (α p : ℚ_[p]) (st.F h) ≠ 0 :=
        hα_trans p (st.F h) (st.F_monic h hh).ne_zero
      have hBne : Bpoly st.F st.K h ≠ 0 :=
        pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun j hj =>
          (st.F_monic j (lt_trans (Finset.mem_range.mp hj) hh)).ne_zero)
      have h2 : Polynomial.aeval (α p : ℚ_[p]) (Bpoly st.F st.K h) ≠ 0 :=
        hα_trans p (Bpoly st.F st.K h) hBne
      rw [padic_val_div h1 h2, hF_prev_val_α_new h hh p hp hold,
        Bpoly_congr (F1 := st.F) (F2 := st.F) (K1 := st.K) (K2 := K') (fun _ _ => rfl) (hK'_lt h hh).symm,
        hBpoly_val_zero hh.le p (hα_trans p) (fun j hj => hF_prev_val_α_new j (lt_trans hj hh) p hp hold)]
      simp
  have hU_prev_β : ∀ h < i, ∀ p ∈ assigned', ∀ [Fact p.Prime],
      valTrans (hβ'_trans p) (Ufunc st.F K' h) = 0 := by
    intro h hh p hp _
    rw [Ufunc_congr (fun _ _ => rfl) (hK'_lt h hh)]
    by_cases hold : p ∈ st.assigned
    · have heq_β : β' p = st.β p := (hβ'_old p hold).1
      have hfeq : evalTrans (hβ'_trans p) = evalTrans (st.β_trans p) := by
        apply IsFractionRing.lift_unique
        intro P; simp [evalTrans_algebraMap, heq_β]
      unfold valTrans; rw [hfeq]; exact st.U_val_β h hh p hold
    · unfold valTrans Ufunc
      rw [map_div₀, evalTrans_algebraMap, evalTrans_algebraMap]
      have h1 : Polynomial.aeval (β' p : ℚ_[p]) (st.F h) ≠ 0 :=
        hβ'_trans p (st.F h) (st.F_monic h hh).ne_zero
      have hBne : Bpoly st.F st.K h ≠ 0 :=
        pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun j hj =>
          (st.F_monic j (lt_trans (Finset.mem_range.mp hj) hh)).ne_zero)
      have h2 : Polynomial.aeval (β' p : ℚ_[p]) (Bpoly st.F st.K h) ≠ 0 :=
        hβ'_trans p (Bpoly st.F st.K h) hBne
      rw [padic_val_div h1 h2, hF_prev_val_β_new h hh p hp hold,
        Bpoly_congr (F1 := st.F) (F2 := st.F) (K1 := st.K) (K2 := K') (fun _ _ => rfl) (hK'_lt h hh).symm,
        hBpoly_val_zero hh.le p (hβ'_trans p) (fun j hj => hF_prev_val_β_new j (lt_trans hj hh) p hp hold)]
      simp
  let isQStage : Prop := 2 ≤ i ∧ i % 2 = 0
  let nQ : ℕ := (i - 2) / 2
  have hisQ_eq : isQStage → stageQ nQ = i := by
    intro ⟨h2, hev⟩; unfold stageQ nQ; omega
  let Bi : Polynomial ℚ := Bpoly st.F K' i
  have hBi_ne : Bi ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun j hj => (st.F_monic j (Finset.mem_range.mp hj)).ne_zero)
  have hH_i_ne : ∀ wp : WParam i, H_i wp ≠ 0 := fun wp =>
    Finset.prod_ne_zero_iff.mpr fun h _ => pow_ne_zero _ (st.F_monic h.1 h.2).ne_zero
  let targOf : ∀ {p : ℕ} [Fact p.Prime] {γ : ℚ_[p]}
      (_hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0) (hpres : ℕ), ℚ_[p] × ℕ :=
    fun {p} _ {γ} hγ hpres =>
      if isQStage ∧ hpres = 0 ∧
          valTrans hγ (aFunc st.F K' nQ * bFunc st.F K' (nQ + 1)) = 0 then
        (Polynomial.aeval γ Bi * evalTrans hγ (aFunc st.F K' nQ * bFunc st.F K' (nQ + 1)), max 1 nQ)
      else
        ((p : ℚ_[p]) ^ hpres * Polynomial.aeval γ Bi, 1)
  have htarg_prop : ∀ {p : ℕ} [Fact p.Prime] {γ : ℚ_[p]}
      (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0) (hpres : ℕ),
      (targOf hγ hpres).1 ≠ 0 ∧
      ((targOf hγ hpres).1 / Polynomial.aeval γ Bi).valuation = (hpres : ℤ) ∧
      1 ≤ (targOf hγ hpres).2 := by
    intro p _ γ hγ hpres
    have hBi_ev : Polynomial.aeval γ Bi ≠ 0 := hγ Bi hBi_ne
    have hU_ne : ∀ j < i, Ufunc st.F K' j ≠ 0 := fun j hj => by
      unfold Ufunc
      apply div_ne_zero
      · rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ))]
        exact (st.F_monic j hj).ne_zero
      · rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ))]
        exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun m hm =>
          (st.F_monic m (lt_trans (Finset.mem_range.mp hm) hj)).ne_zero)
    have ha_ne : ∀ m, 2 * m < i → aFunc st.F K' m ≠ 0 := by
      intro m
      induction m with
      | zero => intro _; exact RatFunc.X_ne_zero
      | succ m ih =>
        intro hm
        simp only [aFunc, bFunc, qFunc]
        exact div_ne_zero (mul_ne_zero (ih (by omega)) (hU_ne (stageB (m + 1)) (by simp [stageB]; omega)))
          (hU_ne (stageQ m) (by simp [stageQ]; omega))
    unfold targOf
    split_ifs with hcond
    · rcases hcond with ⟨hq, hpres0, hval0⟩
      have h2nQ : 2 * nQ < i := by have := hisQ_eq hq; unfold stageQ at this; omega
      have hb_ne : bFunc st.F K' (nQ + 1) ≠ 0 :=
        hU_ne (stageB (nQ + 1)) (by have := hisQ_eq hq; simp only [stageB, stageQ] at *; omega)
      have hab_ne : aFunc st.F K' nQ * bFunc st.F K' (nQ + 1) ≠ 0 :=
        mul_ne_zero (ha_ne nQ h2nQ) hb_ne
      have hev_ne : evalTrans hγ (aFunc st.F K' nQ * bFunc st.F K' (nQ + 1)) ≠ 0 :=
        (_root_.map_ne_zero _).mpr hab_ne
      refine ⟨mul_ne_zero hBi_ev hev_ne, ?_, le_max_left 1 nQ⟩
      rw [mul_div_cancel_left₀ _ hBi_ev, hpres0]
      exact hval0
    · have hp_ne : (p : ℚ_[p]) ^ hpres ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      refine ⟨mul_ne_zero hp_ne hBi_ev, ?_, le_rfl⟩
      rw [mul_div_cancel_right₀ _ hBi_ev, padic_val_p_pow]
  have hex_JN : ∀ p (hp : p ∈ Si),
      haveI : Fact p.Prime := ⟨hSi_prime p hp⟩
      let ηα := (targOf (hα_trans p) (prescribedVal i p)).1
      let ηβ := (targOf (hβ'_trans p) 0).1
      ∃ (Jp : Polynomial ℚ_[p]) (Np : ℕ),
        Jp.Monic ∧ Jp.natDegree = di ∧ Jp.eval 0 = 0 ∧
        Jp.eval (α p : ℚ_[p]) = ηα ∧ Jp.eval (β' p : ℚ_[p]) = ηβ ∧
        0 < Np ∧ (ℓ - 1) ∣ Np ∧
        (∀ C0 : ℚ_[p], C0 ≠ 0 → C0.valuation = -(Np : ℤ) →
          let Fp := Jp + Polynomial.C (C0 / (Lpoly (α p : ℚ_[p]) (β' p : ℚ_[p])).eval 0) *
            Lpoly (α p : ℚ_[p]) (β' p : ℚ_[p])
          Fp.Monic ∧ Fp.natDegree = di ∧ Fp.eval 0 = C0 ∧
          Fp.eval (α p : ℚ_[p]) = ηα ∧ Fp.eval (β' p : ℚ_[p]) = ηβ ∧
          (∀ s ≤ i,
            (∃ d2 ∈ AsRing p s,
              algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) Jp =
                RatFunc.C C0 * (p : RatFunc ℚ_[p]) ^ (i + 1) * d2) ∧
            (∀ wp ∈ Wfin i, ∃ d3 ∈ AsRing p s,
              algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) ((H_i wp).map (algebraMap ℚ ℚ_[p])) =
                RatFunc.C C0 * (p : RatFunc ℚ_[p]) ^ (i + 1) * d3)) ∧
          (∀ wp ∈ Wfin i,
            let vα := polyDerivVal (α p : ℚ_[p]) (Fp ^ wp.a) ((H_i wp).map (algebraMap ℚ ℚ_[p]))
            let vβ := polyDerivVal (β' p : ℚ_[p]) (Fp ^ wp.a) ((H_i wp).map (algebraMap ℚ ℚ_[p]))
            (vα ≠ 0 ∧ vα.valuation ≤ -((i + 1 : ℕ) : ℤ)) ∧
            (vβ ≠ 0 ∧ vβ.valuation ≤ -((i + 1 : ℕ) : ℤ)))) := by
    intro p hp
    haveI : Fact p.Prime := ⟨hSi_prime p hp⟩
    have hα0 : (α p : ℚ_[p]) ≠ 0 := by simpa using hα_trans p Polynomial.X Polynomial.X_ne_zero
    have hβ0 : (β' p : ℚ_[p]) ≠ 0 := by simpa using hβ'_trans p Polynomial.X Polynomial.X_ne_zero
    have hαβ : (α p : ℚ_[p]) ≠ (β' p : ℚ_[p]) := by
      intro heq
      have h1 := hα_val p
      have h2 := hβ'_val p
      rw [heq] at h1
      split_ifs at h1 <;> omega
    have hηα := (htarg_prop (hα_trans p) (prescribedVal i p)).1
    have hηβ := (htarg_prop (hβ'_trans p) 0).1
    obtain ⟨Jp, hJmon, hJdeg, hJ0, hJα, hJβ, hJPC⟩ :=
      local_interpolation hα0 hβ0 hαβ
        (targOf (hα_trans p) (prescribedVal i p)).1 (targOf (hβ'_trans p) 0).1 (by omega : 3 ≤ di)
    have hHα : ∀ wp ∈ Wfin i, ((H_i wp).map (algebraMap ℚ ℚ_[p])).eval (α p : ℚ_[p]) ≠ 0 := by
      intro wp _
      rw [Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hα_trans p (H_i wp) (hH_i_ne wp)
    have hHβ : ∀ wp ∈ Wfin i, ((H_i wp).map (algebraMap ℚ ℚ_[p])).eval (β' p : ℚ_[p]) ≠ 0 := by
      intro wp _
      rw [Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hβ'_trans p (H_i wp) (hH_i_ne wp)
    obtain ⟨Np, hNp_pos, hNp_dvd, hNp_prop⟩ :=
      exists_N_for_local_poly (p := p) hℓ_prime hα0 hβ0 hαβ hηα hηβ hJα hJβ
        (Wfin i) (fun wp => wp.a) H_i (fun wp _ => wp.ha_pos) hHα hHβ
    refine ⟨Jp, Np, hJmon, hJdeg, hJ0, hJα, hJβ, hNp_pos, hNp_dvd, fun C0 hC0 hC0_val => ?_⟩
    have h1 := hJPC C0
    have h2 := hNp_prop C0 hC0 hC0_val
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h2.1, h2.2⟩
  choose Jp Np hJp_mon hJp_deg hJp_0 hJp_α hJp_β hNp_pos hNp_dvd hNp_prop using hex_JN
  let Nnat : ℕ → ℕ := fun p => if hp : p ∈ Si then Np p hp else 1
  let C0 : ℚ := (-1 : ℚ) ^ di * ∏ p ∈ Si, ((p : ℚ) ^ (Nnat p))⁻¹
  have hC0_ne : C0 ≠ 0 := by
    apply mul_ne_zero (pow_ne_zero di (by norm_num))
    exact Finset.prod_ne_zero_iff.mpr fun p hp =>
      inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (hSi_prime p hp).ne_zero))
  have hC0_val : ∀ p (hp : p ∈ Si),
      haveI : Fact p.Prime := ⟨hSi_prime p hp⟩
      ((C0 : ℚ) : ℚ_[p]).valuation = -((Np p hp : ℕ) : ℤ) := by
    intro p hp
    haveI : Fact p.Prime := ⟨hSi_prime p hp⟩
    have hcast : (C0 : ℚ_[p]) =
        ((-1 : ℚ_[p]) ^ di) * (((p : ℚ_[p]) ^ (Np p hp))⁻¹ * ∏ q ∈ Si.erase p, ((q : ℚ_[p]) ^ (Nnat q))⁻¹) := by
      dsimp only [C0]
      rw [← Finset.mul_prod_erase Si (fun q => ((q : ℚ) ^ (Nnat q))⁻¹) hp]
      simp only [Nnat, hp, ↓reduceDIte]
      push_cast; rfl
    rw [hcast]
    have h1 : (-1 : ℚ_[p]) ^ di ≠ 0 := pow_ne_zero di (by norm_num)
    have h2 : ((p : ℚ_[p]) ^ (Np p hp))⁻¹ ≠ 0 :=
      inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (hSi_prime p hp).ne_zero))
    have h3 : (∏ q ∈ Si.erase p, ((q : ℚ_[p]) ^ (Nnat q))⁻¹) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq =>
        inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (hSi_prime q (Finset.mem_of_mem_erase hq)).ne_zero))
    rw [Padic.valuation_mul h1 (mul_ne_zero h2 h3), Padic.valuation_mul h2 h3,
      padic_val_pow (by norm_num : (-1 : ℚ_[p]) ≠ 0), padic_val_neg, Padic.valuation_one, mul_zero, zero_add,
      padic_val_inv, padic_val_p_pow]
    have hrest_v : ∀ (T : Finset ℕ), (∀ q ∈ T, q.Prime ∧ q ≠ p) →
        (∏ q ∈ T, ((q : ℚ_[p]) ^ (Nnat q))⁻¹).valuation = 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert q T hqT ih =>
        intro hT
        rw [Finset.prod_insert hqT]
        have hq_pr := (hT q (Finset.mem_insert_self q T)).1
        have hq_ne := (hT q (Finset.mem_insert_self q T)).2
        have ha : ((q : ℚ_[p]) ^ (Nnat q))⁻¹ ≠ 0 :=
          inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq_pr.ne_zero))
        have hb : (∏ r ∈ T, ((r : ℚ_[p]) ^ (Nnat r))⁻¹) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun r hr =>
            inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (hT r (Finset.mem_insert_of_mem hr)).1.ne_zero))
        rw [Padic.valuation_mul ha hb, padic_val_inv,
          padic_val_pow (Nat.cast_ne_zero.mpr hq_pr.ne_zero),
          padic_val_natCast_of_not_dvd (fun hdvd =>
            hq_ne (((Nat.dvd_prime hq_pr).mp hdvd).resolve_left (hSi_prime p hp).ne_one).symm),
          ih (fun r hr => hT r (Finset.mem_insert_of_mem hr))]
        simp
    rw [hrest_v (Si.erase p) (fun q hq => ⟨hSi_prime q (Finset.mem_of_mem_erase hq), Finset.ne_of_mem_erase hq⟩),
      add_zero]
  let Fp : ∀ p (hp : p ∈ Si), haveI : Fact p.Prime := ⟨hSi_prime p hp⟩; Polynomial ℚ_[p] :=
    fun p hp =>
      haveI : Fact p.Prime := ⟨hSi_prime p hp⟩
      Jp p hp + Polynomial.C ((C0 : ℚ_[p]) / (Lpoly (α p : ℚ_[p]) (β' p : ℚ_[p])).eval 0) *
        Lpoly (α p : ℚ_[p]) (β' p : ℚ_[p])
  have hex_kp : ∀ p (hp : p ∈ Si),
      haveI : Fact p.Prime := ⟨hSi_prime p hp⟩
      ∃ kp : ℕ, ∀ P : Polynomial ℚ,
        P.Monic → P.natDegree = di → ((P.eval 0 : ℚ) : ℚ_[p]) = (C0 : ℚ_[p]) →
        (∀ j : Fin (di - 1),
          ((P.coeff (j.1 + 1) : ℚ) : ℚ_[p]) - (Fp p hp).coeff (j.1 + 1) = 0 ∨
            (kp : ℤ) ≤ (((P.coeff (j.1 + 1) : ℚ) : ℚ_[p]) - (Fp p hp).coeff (j.1 + 1)).valuation) →
        let Pp := P.map (algebraMap ℚ ℚ_[p])
        let tα := targOf (hα_trans p) (prescribedVal i p)
        let tβ := targOf (hβ'_trans p) 0
        ((Pp.eval (α p : ℚ_[p]) / tα.1 - 1 = 0 ∨ (tα.2 : ℤ) ≤ (Pp.eval (α p : ℚ_[p]) / tα.1 - 1).valuation) ∧
         (Pp.eval (β' p : ℚ_[p]) / tβ.1 - 1 = 0 ∨ (tβ.2 : ℤ) ≤ (Pp.eval (β' p : ℚ_[p]) / tβ.1 - 1).valuation)) ∧
        (∀ wp ∈ Wfin i,
          let vα := polyDerivVal (α p : ℚ_[p]) (Pp ^ wp.a) ((H_i wp).map (algebraMap ℚ ℚ_[p]))
          let vβ := polyDerivVal (β' p : ℚ_[p]) (Pp ^ wp.a) ((H_i wp).map (algebraMap ℚ ℚ_[p]))
          (vα ≠ 0 ∧ vα.valuation ≤ -((i + 1 : ℕ) : ℤ)) ∧
          (vβ ≠ 0 ∧ vβ.valuation ≤ -((i + 1 : ℕ) : ℤ))) ∧
        (∀ s ≤ i, ∃ d1 ∈ AsRing p s,
          algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (Pp - Fp p hp) =
            RatFunc.C (C0 : ℚ_[p]) * (p : RatFunc ℚ_[p]) ^ (i + 1) * d1) := by
    intro p hp
    haveI : Fact p.Prime := ⟨hSi_prime p hp⟩
    have hC0p : (C0 : ℚ_[p]) ≠ 0 := by exact_mod_cast hC0_ne
    have hC0v := hC0_val p hp
    have hC0neg : (C0 : ℚ_[p]).valuation < 0 := by have := hNp_pos p hp; omega
    have hspec := hNp_prop p hp (C0 : ℚ_[p]) hC0p hC0v
    have hHα : ∀ wp ∈ Wfin i, ((H_i wp).map (algebraMap ℚ ℚ_[p])).eval (α p : ℚ_[p]) ≠ 0 := by
      intro wp _; rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact hα_trans p (H_i wp) (hH_i_ne wp)
    have hHβ : ∀ wp ∈ Wfin i, ((H_i wp).map (algebraMap ℚ ℚ_[p])).eval (β' p : ℚ_[p]) ≠ 0 := by
      intro wp _; rw [Polynomial.eval_map, ← Polynomial.aeval_def]; exact hβ'_trans p (H_i wp) (hH_i_ne wp)
    exact exists_kp_for_local_approx (p := p) hdi_ge5 hC0p hC0neg
      (htarg_prop (hα_trans p) (prescribedVal i p)).1 (htarg_prop (hβ'_trans p) 0).1
      (targOf (hα_trans p) (prescribedVal i p)).2 (targOf (hβ'_trans p) 0).2
      hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2.1
      (Wfin i) (fun wp => wp.a) H_i hHα hHβ
      (fun wp hw => (hspec.2.2.2.2.2.2 wp hw).1) (fun wp hw => (hspec.2.2.2.2.2.2 wp hw).2)
  choose kp hkp_prop using hex_kp
  let kpNat : ℕ → ℕ := fun p => if hp : p ∈ Si then kp p hp else 1
  let Ri : Finset (AlgebraicClosure ℚ) :=
    ((Finset.range i).image enum).filter (fun z => ∀ j < i, Polynomial.aeval z (st.F j) ≠ 0)
  have hH_ne_Ri : ∀ wp ∈ Wfin i, ∀ lam ∈ Ri, Polynomial.aeval lam (H_i wp) ≠ 0 := by
    intro wp _ lam hlam
    have hret := (Finset.mem_filter.mp hlam).2
    dsimp only [H_i, Hpoly]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun h _ => by
      rw [map_pow]; exact pow_ne_zero _ (hret h.1 h.2)
  obtain ⟨Fi, hFi_mon, hFi_deg, hFi_0, hFi_irred, hFi_out, hFi_close, hFi_ℓ, _, hFi_sep, hFi_deriv⟩ :=
    rational_coeff_choice hdi_ge5 Si hSi_prime hℓ_prime hℓ_not_Si Nnat
      (fun p hp => by simp only [Nnat, hp, ↓reduceDIte]; exact hNp_pos p hp)
      (fun p hp => by simp only [Nnat, hp, ↓reduceDIte]; exact hNp_dvd p hp)
      (fun p hp => by
        haveI : Fact p.Prime := ⟨hSi_prime p hp⟩
        exact fun j => (Fp p hp).coeff (j.1 + 1))
      kpNat Ri (Wfin i) (fun wp => wp.a) H_i (fun wp _ => wp.ha_pos) hH_ne_Ri
  let F' : ℕ → Polynomial ℚ := fun j => if j = i then Fi else st.F j
  let M' : ℕ → ℕ := fun j => if j = i then Mi else st.M j
  let S' : ℕ → Finset ℕ := fun j => if j = i then Si else st.S j
  have hF'_lt : ∀ j < i, F' j = st.F j := fun j hj => if_neg hj.ne
  have hF'_i : F' i = Fi := if_pos rfl
  have hFi_eval0_ne : Fi.eval 0 ≠ 0 := hFi_0.symm ▸ hC0_ne
  have hval_from_close : ∀ {p : ℕ} [Fact p.Prime] {γ : ℚ_[p]}
      (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0) {hpres : ℕ},
      let t := targOf hγ hpres
      (Polynomial.aeval γ Fi / t.1 - 1 = 0 ∨ (t.2 : ℤ) ≤ (Polynomial.aeval γ Fi / t.1 - 1).valuation) →
      valTrans hγ (Ufunc F' K' i) = (hpres : ℤ) ∧
      (∀ (hq : isQStage), hpres = 0 →
        valTrans hγ (aFunc st.F K' nQ * bFunc st.F K' (nQ + 1)) = 0 →
        evalTrans hγ (aFunc F' K' (nQ + 1)) - 1 = 0 ∨
          (max 1 nQ : ℤ) ≤ (evalTrans hγ (aFunc F' K' (nQ + 1)) - 1).valuation) := by
    intro p _ γ hγ hpres t hcl
    have ht_prop := htarg_prop hγ hpres
    have ht1_ne : t.1 ≠ 0 := ht_prop.1
    have ht2_ge : 1 ≤ t.2 := ht_prop.2.2
    have hFev_ne : Polynomial.aeval γ Fi ≠ 0 := hγ Fi hFi_mon.ne_zero
    have hBi_ev : Polynomial.aeval γ Bi ≠ 0 := hγ Bi hBi_ne
    have hratio_v : (Polynomial.aeval γ Fi / t.1).valuation = 0 := by
      have heq : Polynomial.aeval γ Fi / t.1 = 1 + (Polynomial.aeval γ Fi / t.1 - 1) := by ring
      rw [heq]
      have hadd := padic_val_add_eq_left (p := p) (one_ne_zero : (1 : ℚ_[p]) ≠ 0) (by
        rcases hcl with h0 | hv
        · left; exact h0
        · right; rw [Padic.valuation_one]; omega)
      rw [hadd.2, Padic.valuation_one]
    have hBi_eq : Bpoly F' K' i = Bi := Bpoly_congr hF'_lt rfl
    refine ⟨?_, ?_⟩
    · unfold valTrans Ufunc
      rw [hF'_i, hBi_eq, map_div₀, evalTrans_algebraMap, evalTrans_algebraMap]
      have hsplit : Polynomial.aeval γ Fi / Polynomial.aeval γ Bi =
          (Polynomial.aeval γ Fi / t.1) * (t.1 / Polynomial.aeval γ Bi) := by
        field_simp [ht1_ne, hBi_ev]
      rw [hsplit, Padic.valuation_mul (div_ne_zero hFev_ne ht1_ne) (div_ne_zero ht1_ne hBi_ev),
        hratio_v, zero_add, ht_prop.2.1]
    · intro hq hpres0 hval0
      have hiq : stageQ nQ = i := hisQ_eq hq
      have h2nQ : 2 * nQ < i := by unfold stageQ at hiq; omega
      have hcond : isQStage ∧ hpres = 0 ∧ valTrans hγ (aFunc st.F K' nQ * bFunc st.F K' (nQ + 1)) = 0 :=
        ⟨hq, hpres0, hval0⟩
      have ht1 : t.1 = Polynomial.aeval γ Bi * evalTrans hγ (aFunc st.F K' nQ * bFunc st.F K' (nQ + 1)) := by
        dsimp only [t, targOf]; rw [if_pos hcond]
      have ht2 : t.2 = max 1 nQ := by
        dsimp only [t, targOf]; rw [if_pos hcond]
      have ha_eq : evalTrans hγ (aFunc F' K' (nQ + 1)) = t.1 / Polynomial.aeval γ Fi := by
        have ha_prev : aFunc F' K' nQ = aFunc st.F K' nQ :=
          aFunc_congr (fun j hj => hF'_lt j (by omega)) (fun _ _ => rfl)
        have hb_prev : bFunc F' K' (nQ + 1) = bFunc st.F K' (nQ + 1) := by
          unfold bFunc
          exact Ufunc_congr (fun j hj => hF'_lt j (by simp only [stageB, stageQ] at *; omega)) rfl
        have hq_eq : qFunc F' K' nQ = Ufunc F' K' i := by unfold qFunc; rw [hiq]
        simp only [aFunc]
        rw [ha_prev, hb_prev, hq_eq, map_div₀]
        unfold Ufunc
        rw [hF'_i, hBi_eq, map_div₀, evalTrans_algebraMap, evalTrans_algebraMap, ht1]
        field_simp [hBi_ev, hFev_ne]
      rw [ha_eq]
      have hsub_eq : t.1 / Polynomial.aeval γ Fi - 1 =
          -(Polynomial.aeval γ Fi / t.1 - 1) / (Polynomial.aeval γ Fi / t.1) := by
        field_simp [hFev_ne, ht1_ne]
        ring
      rw [hsub_eq]
      rcases hcl with h0 | hv
      · left; rw [h0]; simp
      · by_cases h0 : Polynomial.aeval γ Fi / t.1 - 1 = 0
        · left; rw [h0]; simp
        · right
          rw [padic_val_div (neg_ne_zero.mpr h0) (div_ne_zero hFev_ne ht1_ne),
            padic_val_neg, hratio_v, sub_zero,
            show (max 1 (nQ : ℤ)) = (t.2 : ℤ) by rw [ht2]; push_cast; rfl]
          exact hv
  have hSi_approx : ∀ p (hp : p ∈ Si),
      haveI : Fact p.Prime := ⟨hSi_prime p hp⟩
      let Pp := Fi.map (algebraMap ℚ ℚ_[p])
      let tα := targOf (hα_trans p) (prescribedVal i p)
      let tβ := targOf (hβ'_trans p) 0
      ((Pp.eval (α p : ℚ_[p]) / tα.1 - 1 = 0 ∨ (tα.2 : ℤ) ≤ (Pp.eval (α p : ℚ_[p]) / tα.1 - 1).valuation) ∧
       (Pp.eval (β' p : ℚ_[p]) / tβ.1 - 1 = 0 ∨ (tβ.2 : ℤ) ≤ (Pp.eval (β' p : ℚ_[p]) / tβ.1 - 1).valuation)) ∧
      (∀ wp ∈ Wfin i,
        let vα := polyDerivVal (α p : ℚ_[p]) (Pp ^ wp.a) ((H_i wp).map (algebraMap ℚ ℚ_[p]))
        let vβ := polyDerivVal (β' p : ℚ_[p]) (Pp ^ wp.a) ((H_i wp).map (algebraMap ℚ ℚ_[p]))
        (vα ≠ 0 ∧ vα.valuation ≤ -((i + 1 : ℕ) : ℤ)) ∧
        (vβ ≠ 0 ∧ vβ.valuation ≤ -((i + 1 : ℕ) : ℤ))) ∧
      (∀ s ≤ i, ∃ d1 ∈ AsRing p s,
        algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (Pp - Fp p hp) =
          RatFunc.C (C0 : ℚ_[p]) * (p : RatFunc ℚ_[p]) ^ (i + 1) * d1) := by
    intro p hp
    haveI : Fact p.Prime := ⟨hSi_prime p hp⟩
    refine hkp_prop p hp Fi hFi_mon hFi_deg (by rw [hFi_0]) (fun j => ?_)
    have hc := hFi_close p hp j
    simpa [kpNat, hp] using hc
  have hUi_val_α : ∀ p ∈ assigned', ∀ [Fact p.Prime],
      valTrans (hα_trans p) (Ufunc F' K' i) = (prescribedVal i p : ℤ) := by
    intro p hp _
    rcases Finset.mem_insert.mp hp with rfl | hpS
    ·
      have hpres0 : prescribedVal i p = 0 :=
        prescribedVal_eq_zero_of_not_mem i p (fun h => hℓ_not_Si (hSi_supp p h))
      rw [hpres0]
      have hα_toZ : PadicInt.toZMod (α p) ≠ 1 := by
        have hpos : 1 ≤ (α p : ℚ_[p]).valuation := by rw [hα_val p]; split_ifs <;> omega
        rw [toZMod_eq_zero_of_val_pos hpos]
        exact zero_ne_one
      have hFi_v : (Polynomial.aeval (α p : ℚ_[p]) Fi).valuation = 0 := by
        have h := hFi_ℓ (α p) hα_toZ
        exact h
      have hBi_v : (Polynomial.aeval (α p : ℚ_[p]) (Bpoly F' K' i)).valuation = 0 := by
        rw [Bpoly_congr hF'_lt rfl]
        exact hBpoly_val_zero le_rfl p (hα_trans p) (fun j hj =>
          hF_prev_val_α_new j hj p (Finset.mem_insert_self p Si) hℓ_not_assigned)
      unfold valTrans Ufunc
      rw [hF'_i, map_div₀, evalTrans_algebraMap, evalTrans_algebraMap,
        padic_val_div (hα_trans p Fi hFi_mon.ne_zero)
          (hα_trans p (Bpoly F' K' i) (by rw [Bpoly_congr hF'_lt rfl]; exact hBi_ne)),
        hFi_v, hBi_v]
      simp
    · have ha := (hSi_approx p hpS).1.1
      have ha' : Polynomial.aeval (α p : ℚ_[p]) Fi / (targOf (hα_trans p) (prescribedVal i p)).1 - 1 = 0 ∨
          ((targOf (hα_trans p) (prescribedVal i p)).2 : ℤ) ≤
            (Polynomial.aeval (α p : ℚ_[p]) Fi / (targOf (hα_trans p) (prescribedVal i p)).1 - 1).valuation := by
        simpa only [Polynomial.eval_map, ← Polynomial.aeval_def] using ha
      exact (hval_from_close (hα_trans p) ha').1
  have hUi_val_β : ∀ p ∈ assigned', ∀ [Fact p.Prime],
      valTrans (hβ'_trans p) (Ufunc F' K' i) = 0 := by
    intro p hp _
    rcases Finset.mem_insert.mp hp with rfl | hpS
    · have hnew := hβ'_new p (Finset.mem_insert_self p Si) hℓ_not_assigned
      obtain ⟨t, ht⟩ := hnew.1
      have hw_bounds := hnew.2.2 (Or.inr rfl)
      have hβ_toZ : PadicInt.toZMod (β' p) ≠ 1 := by
        have hmod : PadicInt.toZMod (β' p) = (w' p : ZMod p) := by
          rw [ht, map_add, map_mul, map_natCast, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
        rw [hmod]
        intro h1
        have hv := congrArg ZMod.val h1
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hw_bounds.2.2.2, ZMod.val_one] at hv
        omega
      have hFi_v : (Polynomial.aeval (β' p : ℚ_[p]) Fi).valuation = 0 := hFi_ℓ (β' p) hβ_toZ
      have hBi_v : (Polynomial.aeval (β' p : ℚ_[p]) (Bpoly F' K' i)).valuation = 0 := by
        rw [Bpoly_congr hF'_lt rfl]
        exact hBpoly_val_zero le_rfl p (hβ'_trans p) (fun j hj =>
          hF_prev_val_β_new j hj p (Finset.mem_insert_self p Si) hℓ_not_assigned)
      unfold valTrans Ufunc
      rw [hF'_i, map_div₀, evalTrans_algebraMap, evalTrans_algebraMap,
        padic_val_div (hβ'_trans p Fi hFi_mon.ne_zero)
          (hβ'_trans p (Bpoly F' K' i) (by rw [Bpoly_congr hF'_lt rfl]; exact hBi_ne)),
        hFi_v, hBi_v, sub_zero]
    · have hb := (hSi_approx p hpS).1.2
      have hb' : Polynomial.aeval (β' p : ℚ_[p]) Fi / (targOf (hβ'_trans p) 0).1 - 1 = 0 ∨
          ((targOf (hβ'_trans p) 0).2 : ℤ) ≤
            (Polynomial.aeval (β' p : ℚ_[p]) Fi / (targOf (hβ'_trans p) 0).1 - 1).valuation := by
        simpa only [Polynomial.eval_map, ← Polynomial.aeval_def] using hb
      simpa using (hval_from_close (hβ'_trans p) hb').1
  have hM'_i : M' i = Mi := if_pos rfl
  have hS'_i : S' i = Si := if_pos rfl
  let st' : StageState enum α hα_trans hα_val (i + 1) := {
    F := F'
    K := K'
    M := M'
    S := S'
    assigned := assigned'
    assigned_prime := hassigned'_prime
    assigned_zero := by intro h; omega
    β := β'
    w := wNat
    β_trans := hβ'_trans
    β_val := hβ'_val
    F_monic := fun h hh => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [hF'_lt h hlt]; exact st.F_monic h hlt
      · rw [hF'_i]; exact hFi_mon
    F_irred := fun h hh => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [hF'_lt h hlt]; exact st.F_irred h hlt
      · rw [hF'_i]; exact hFi_irred
    F_deg_ge := fun h hh => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [hF'_lt h hlt]; exact st.F_deg_ge h hlt
      · rw [hF'_i, hFi_deg]; exact hdi_ge5
    F_deg_mono := fun h1 hh1 h2 hh2 h12 => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh2 with h2lt | rfl
      · rw [hF'_lt h1 (lt_trans h12 h2lt), hF'_lt h2 h2lt]
        exact st.F_deg_mono h1 (lt_trans h12 h2lt) h2 h2lt h12
      · rw [hF'_lt h1 h12, hF'_i, hFi_deg]; exact hdi_prev h1 h12
    F_eval0 := fun h hh => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [hF'_lt h hlt]; exact st.F_eval0 h hlt
      · rw [hF'_i]; exact hFi_eval0_ne
    M_big := fun h hh => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · have hsum : ∑ j ∈ Finset.range (h + 1), (F' j).natDegree =
            ∑ j ∈ Finset.range (h + 1), (st.F j).natDegree :=
          Finset.sum_congr rfl fun j hj => by
            rw [hF'_lt j (lt_of_lt_of_le (Finset.mem_range.mp hj) hlt)]
        rw [hsum, show M' h = st.M h from if_neg hlt.ne]
        exact st.M_big h hlt
      · rw [hM'_i, Finset.sum_range_succ, hF'_i, hFi_deg]
        have hsum : ∑ j ∈ Finset.range h, (F' j).natDegree = sumPrevDeg :=
          Finset.sum_congr rfl fun j hj => by rw [hF'_lt j (Finset.mem_range.mp hj)]
        rw [hsum]; exact hMi_big
    M_mono := fun h1 hh1 h2 hh2 h12 => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh2 with h2lt | rfl
      · rw [show M' h1 = st.M h1 from if_neg (lt_trans h12 h2lt).ne,
          show M' h2 = st.M h2 from if_neg h2lt.ne]
        exact st.M_mono h1 (lt_trans h12 h2lt) h2 h2lt h12
      · rw [show M' h1 = st.M h1 from if_neg h12.ne, hM'_i]
        exact hMi_mono h1 h12
    S_prime := fun h hh => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [show S' h = st.S h from if_neg hlt.ne]; exact st.S_prime h hlt
      · rw [hS'_i]; exact hSi_prime
    S_le_M := fun h hh => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [show S' h = st.S h from if_neg hlt.ne, show M' h = st.M h from if_neg hlt.ne]
        exact st.S_le_M h hlt
      · rw [hS'_i, hM'_i]
        exact hSi_le_M
    S_supp := fun h hh => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [show S' h = st.S h from if_neg hlt.ne]; exact st.S_supp h hlt
      · rw [hS'_i]; exact hSi_supp
    S_sub_assigned := fun h hh => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [show S' h = st.S h from if_neg hlt.ne]
        exact Finset.Subset.trans (st.S_sub_assigned h hlt)
          (Finset.Subset.trans hst_sub_Si (Finset.subset_insert ℓ Si))
      · rw [hS'_i]; exact Finset.subset_insert ℓ Si
    w_prop := fun p hp _ => by
      rw [hwNat_eq p]
      by_cases hold : p ∈ st.assigned
      · have hprev := st.w_prop p hold
        have heq := hβ'_old p hold
        rw [heq.1, heq.2]
        refine ⟨hprev.1, fun _ hM0 => ?_⟩
        by_cases hi0 : i = 0
        · subst hi0; rw [st.assigned_zero rfl] at hold; simp at hold
        · have hM0eq : M' 0 = st.M 0 := if_neg (by omega)
          rw [hM0eq] at hM0
          exact hprev.2 (by omega) hM0
      · have hnew := hβ'_new p hp hold
        refine ⟨hnew.1, fun _ hM0 => ?_⟩
        by_cases hi0 : i = 0
        · subst hi0
          have hM0eq : M' 0 = Mi := if_pos rfl
          rw [hM0eq] at hM0
          have hp_eq_ℓ : p = ℓ := by
            rcases Finset.mem_insert.mp hp with rfl | hpS
            · rfl
            · exfalso
              simp only [Si, Finset.mem_union, Finset.mem_filter, Finset.mem_range] at hpS
              rcases hpS with (⟨hlt, _⟩ | h) | h
              · omega
              · exact hold h
              · unfold prescribedSupport at h
                simp only [↓reduceIte, Finset.mem_singleton, nthPrime_zero] at h
                have : 16 < Mi := by
                  have h1 : 2 ^ 4 ≤ 2 ^ (4 + (sumPrevDeg + di)) :=
                    Nat.pow_le_pow_right (by norm_num) (by omega)
                  omega
                omega
          have hb := hnew.2.2 (Or.inr hp_eq_ℓ)
          exact ⟨hb.1, hb.2.1⟩
        · have hb := hnew.2.2 (Or.inl (by omega))
          exact ⟨hb.1, hb.2.1⟩
    F_outside_S := fun h hh p _ hpnot => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [hF'_lt h hlt]
        rw [show S' h = st.S h from if_neg hlt.ne] at hpnot
        exact st.F_outside_S h hlt p hpnot
      · rw [hF'_i]
        rw [hS'_i] at hpnot
        exact hFi_out p Fact.out hpnot
    U_val_α := fun h hh p hp _ => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [Ufunc_congr (fun j hj => hF'_lt j (lt_of_le_of_lt hj hlt)) rfl]
        exact hU_prev_α h hlt p hp
      · exact hUi_val_α p hp
    U_val_β := fun h hh p hp _ => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [Ufunc_congr (fun j hj => hF'_lt j (lt_of_le_of_lt hj hlt)) rfl]
        exact hU_prev_β h hlt p hp
      · exact hUi_val_β p hp
    H_exp_pos := fun h hh wp j => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [hK'_lt h hlt, uExponents_congr (fun m hm => hK'_lt m (lt_trans hm hlt))]
        exact st.H_exp_pos h hlt wp j
      · exact hH_exp_i wp j
    H_deg_lt := fun h hh wp => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [Hpoly_congr (fun j hj => hF'_lt j (lt_trans hj hlt))
          (fun j hj => hK'_lt j (lt_of_le_of_lt hj hlt)) wp, hF'_lt h hlt]
        exact st.H_deg_lt h hlt wp
      · rw [Hpoly_congr hF'_lt (fun _ _ => rfl) wp, hF'_i, hFi_deg]
        exact hdi_H wp
    a_congr_stage := fun n hn p hp _ hpres0 => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | heq
      · rw [show S' (stageQ n) = st.S (stageQ n) from if_neg hlt.ne] at hp
        have h2n1 : 2 * (n + 1) < i := by unfold stageQ at hlt; omega
        have h2n : 2 * n < i := by omega
        rw [aFunc_congr (fun j hj => hF'_lt j (by omega)) (fun j hj => hK'_lt j (by omega)),
          aFunc_congr (n := n + 1) (fun j hj => hF'_lt j (by omega)) (fun j hj => hK'_lt j (by omega))]
        have hb_eq : bFunc F' K' (n + 1) = bFunc st.F st.K (n + 1) := by
          unfold bFunc
          exact Ufunc_congr (fun j hj => hF'_lt j (by simp only [stageB] at hj; omega))
            (hK'_lt (stageB (n + 1)) (by simp only [stageB]; omega))
        rw [hb_eq]
        have hold : p ∈ st.assigned := st.S_sub_assigned (stageQ n) hlt hp
        have heq_β : β' p = st.β p := (hβ'_old p hold).1
        have hfeq : evalTrans (hβ'_trans p) = evalTrans (st.β_trans p) := by
          apply IsFractionRing.lift_unique; intro P; simp [evalTrans_algebraMap, heq_β]
        have hv_eq : ∀ f, valTrans (hβ'_trans p) f = valTrans (st.β_trans p) f := fun f => by
          unfold valTrans; rw [hfeq]
        have hprev := st.a_congr_stage n hlt p hp hpres0
        refine ⟨hprev.1, ?_⟩
        rw [hv_eq, hfeq]; exact hprev.2
      ·
        have hq : isQStage := by unfold stageQ at heq; omega
        have hn_eq : n = nQ := by unfold stageQ nQ at *; omega
        subst hn_eq
        rw [heq] at hp hpres0
        rw [show S' i = Si from if_pos rfl] at hp
        have h2nQ : 2 * nQ < i := by unfold stageQ at heq; omega
        have ha_eq : aFunc F' K' nQ = aFunc st.F K' nQ :=
          aFunc_congr (fun j hj => hF'_lt j (by omega)) (fun _ _ => rfl)
        have hb_eq : bFunc F' K' (nQ + 1) = bFunc st.F K' (nQ + 1) := by
          unfold bFunc
          exact Ufunc_congr (fun j hj => hF'_lt j (by simp only [stageB, stageQ] at *; omega)) rfl
        rw [ha_eq, hb_eq]
        have ha_cl : Polynomial.aeval (α p : ℚ_[p]) Fi / (targOf (hα_trans p) (prescribedVal i p)).1 - 1 = 0 ∨
            ((targOf (hα_trans p) (prescribedVal i p)).2 : ℤ) ≤
              (Polynomial.aeval (α p : ℚ_[p]) Fi / (targOf (hα_trans p) (prescribedVal i p)).1 - 1).valuation := by
          simpa only [Polynomial.eval_map, ← Polynomial.aeval_def] using (hSi_approx p hp).1.1
        have hb_cl : Polynomial.aeval (β' p : ℚ_[p]) Fi / (targOf (hβ'_trans p) 0).1 - 1 = 0 ∨
            ((targOf (hβ'_trans p) 0).2 : ℤ) ≤
              (Polynomial.aeval (β' p : ℚ_[p]) Fi / (targOf (hβ'_trans p) 0).1 - 1).valuation := by
          simpa only [Polynomial.eval_map, ← Polynomial.aeval_def] using (hSi_approx p hp).1.2
        exact ⟨fun hv => (hval_from_close (hα_trans p) ha_cl).2 hq hpres0 hv,
          fun hv => (hval_from_close (hβ'_trans p) hb_cl).2 hq rfl hv⟩
    sep_stage := fun h hh t1 ht1 t2 ht2 hne hret1 hret2 wp => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [hF'_lt h hlt, Hpoly_congr (fun j hj => hF'_lt j (lt_trans hj hlt))
          (fun j hj => hK'_lt j (lt_of_le_of_lt hj hlt)) wp]
        exact st.sep_stage h hlt t1 ht1 t2 ht2 hne
          (fun j hj => by simpa [hF'_lt j (lt_trans hj hlt)] using hret1 j hj)
          (fun j hj => by simpa [hF'_lt j (lt_trans hj hlt)] using hret2 j hj) wp
      · rw [hF'_i, Hpoly_congr hF'_lt (fun _ _ => rfl) wp]
        have hm1 : enum t1 ∈ Ri := Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨t1, Finset.mem_range.mpr ht1, rfl⟩,
            fun j hj => by simpa [hF'_lt j hj] using hret1 j hj⟩
        have hm2 : enum t2 ∈ Ri := Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨t2, Finset.mem_range.mpr ht2, rfl⟩,
            fun j hj => by simpa [hF'_lt j hj] using hret2 j hj⟩
        exact hFi_sep (enum t1) hm1 (enum t2) hm2 hne wp (mem_Wfin h wp)
    deriv_stage := fun h hh t ht hret wp => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [hF'_lt h hlt, Hpoly_congr (fun j hj => hF'_lt j (lt_trans hj hlt))
          (fun j hj => hK'_lt j (lt_of_le_of_lt hj hlt)) wp]
        exact st.deriv_stage h hlt t ht
          (fun j hj => by simpa [hF'_lt j (lt_trans hj hlt)] using hret j hj) wp
      · rw [hF'_i, Hpoly_congr hF'_lt (fun _ _ => rfl) wp]
        have hm : enum t ∈ Ri := Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, rfl⟩,
            fun j hj => by simpa [hF'_lt j hj] using hret j hj⟩
        exact hFi_deriv (enum t) hm wp (mem_Wfin h wp)
    deriv_padic_stage := fun h hh p hp _ wp => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [show S' h = st.S h from if_neg hlt.ne] at hp
        have hold : p ∈ st.assigned := st.S_sub_assigned h hlt hp
        have heq_β : β' p = st.β p := (hβ'_old p hold).1
        dsimp only
        rw [hF'_lt h hlt, Hpoly_congr (fun j hj => hF'_lt j (lt_trans hj hlt))
          (fun j hj => hK'_lt j (lt_of_le_of_lt hj hlt)) wp, heq_β]
        exact st.deriv_padic_stage h hlt p hp wp
      · rw [hS'_i] at hp
        dsimp only
        rw [hF'_i, Hpoly_congr hF'_lt (fun _ _ => rfl) wp]
        have hPm : (Fi ^ wp.a).map (algebraMap ℚ ℚ_[p]) = (Fi.map (algebraMap ℚ ℚ_[p])) ^ wp.a :=
          map_pow (Polynomial.mapRingHom (algebraMap ℚ ℚ_[p])) Fi wp.a
        rw [hPm]
        exact (hSi_approx p hp).2.1 wp (mem_Wfin h wp)
    div_est_stage := fun h hh p hp _ s hs wp => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hh with hlt | rfl
      · rw [show S' h = st.S h from if_neg hlt.ne] at hp
        have hold : p ∈ st.assigned := st.S_sub_assigned h hlt hp
        have heq_β : β' p = st.β p := (hβ'_old p hold).1
        rw [heq_β, wFunc_congr (fun j hj => hF'_lt j (lt_of_le_of_lt hj hlt))
          (fun j hj => hK'_lt j (lt_of_le_of_lt hj hlt)) wp]
        exact st.div_est_stage h hlt p hp s hs wp
      · rw [hS'_i] at hp
        have hmon' : ∀ j ≤ h, (F' j).Monic := fun j hj => by
          rcases lt_or_eq_of_le hj with hlt | rfl
          · rw [hF'_lt j hlt]; exact st.F_monic j hlt
          · rw [hF'_i]; exact hFi_mon
        rw [wFunc_eq_div_Hpoly_of_monic hmon' wp (hH_exp_i wp), hF'_i,
          Hpoly_congr hF'_lt (fun _ _ => rfl) wp]
        have hC0p : (C0 : ℚ_[p]) ≠ 0 := by exact_mod_cast hC0_ne
        have hC0v := hC0_val p hp
        have hC0neg : (C0 : ℚ_[p]).valuation < 0 := by have := hNp_pos p hp; omega
        have hα0 : (α p : ℚ_[p]) ≠ 0 := by simpa using hα_trans p Polynomial.X Polynomial.X_ne_zero
        have hβ0 : (β' p : ℚ_[p]) ≠ 0 := by simpa using hβ'_trans p Polynomial.X Polynomial.X_ne_zero
        have hNspec := (hNp_prop p hp (C0 : ℚ_[p]) hC0p hC0v).2.2.2.2.2.1 s hs
        exact div_est_of_poly_approx wp.ha_pos hα0 hβ0 hC0p hC0neg (hH_i_ne wp)
          ((hSi_approx p hp).2.2 s hs) hNspec.1 (hNspec.2 wp (mem_Wfin h wp))
  }
  refine ⟨st', ?_, Finset.Subset.trans hst_sub_Si (Finset.subset_insert ℓ Si), ?_⟩
  · intro h hh
    exact ⟨hF'_lt h hh, hK'_lt h hh, if_neg hh.ne, if_neg hh.ne⟩
  · intro p hp _
    dsimp only [st']
    rw [hwNat_eq p]
    exact hβ'_old p hp
theorem exists_realizationData : Nonempty RealizationData := by
  classical
  obtain ⟨enum, henum⟩ := exists_enum_algClosure
  choose α hα_trans hα_val using fun (p : ℕ) [Fact p.Prime] => exists_alpha p
  obtain ⟨st0⟩ := exists_stageZero enum α hα_trans hα_val
  let step : ∀ i, (st : StageState enum α hα_trans hα_val i) →
      {st' : StageState enum α hα_trans hα_val (i + 1) // StageExtends st st'} :=
    fun i st =>
      ⟨(exists_stageStep st).choose, (exists_stageStep st).choose_spec⟩
  let seq : ∀ i, StageState enum α hα_trans hα_val i :=
    Nat.rec st0 (fun i st => (step i st).1)
  have hstep : ∀ i, StageExtends (seq i) (seq (i + 1)) :=
    fun i => (step i (seq i)).2
  have hagree : ∀ {i j : ℕ}, i ≤ j →
      (∀ h < i, (seq j).F h = (seq i).F h ∧ (seq j).K h = (seq i).K h ∧
        (seq j).M h = (seq i).M h ∧ (seq j).S h = (seq i).S h) ∧
      (seq i).assigned ⊆ (seq j).assigned ∧
      (∀ p ∈ (seq i).assigned, ∀ [Fact p.Prime], (seq j).β p = (seq i).β p ∧ (seq j).w p = (seq i).w p) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact ⟨fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, Finset.Subset.refl _, fun _ _ _ => ⟨rfl, rfl⟩⟩
    | succ k hik ih =>
      have hs := hstep k
      refine ⟨fun h hh => ?_, Finset.Subset.trans ih.2.1 hs.2.1, fun p hp _ => ?_⟩
      · have h1 := hs.1 h (lt_of_lt_of_le hh hik)
        have h2 := ih.1 h hh
        exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩
      · have h1 := hs.2.2 p (ih.2.1 hp)
        have h2 := ih.2.2 p hp
        exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  let F : ℕ → Polynomial ℚ := fun i => (seq (i + 1)).F i
  let K : ℕ → ℕ := fun i => (seq (i + 1)).K i
  let M : ℕ → ℕ := fun i => (seq (i + 1)).M i
  let S : ℕ → Finset ℕ := fun i => (seq (i + 1)).S i
  have hM_ge : ∀ i, i ≤ M i := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h1 : (seq (i + 2)).M i = M i := (hagree (Nat.le_succ (i + 1))).1 i (Nat.lt_succ_self i) |>.2.2.1
      have hlt : (seq (i + 2)).M i < (seq (i + 2)).M (i + 1) :=
        (seq (i + 2)).M_mono i (by omega) (i + 1) (Nat.lt_succ_self _) (Nat.lt_succ_self i)
      dsimp only [M] at ih h1 ⊢
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (h1 ▸ hlt))
  have hp_in_S : ∀ (p : ℕ) [Fact p.Prime], ∀ i ≥ p, p ∈ S i := by
    intro p _ i hi
    have hle : p ≤ M i := le_trans hi (hM_ge i)
    exact (seq (i + 1)).S_le_M i (Nat.lt_succ_self i) p Fact.out hle
  have hp_in_assigned : ∀ (p : ℕ) [Fact p.Prime], p ∈ (seq (p + 1)).assigned := fun p _ =>
    (seq (p + 1)).S_sub_assigned p (Nat.lt_succ_self p) (hp_in_S p p le_rfl)
  let β : ∀ (p : ℕ) [Fact p.Prime], ℤ_[p] := fun p _ => (seq (p + 1)).β p
  have hβ_trans : ∀ (p : ℕ) [Fact p.Prime], ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval (β p : ℚ_[p]) P ≠ 0 :=
    fun p _ => (seq (p + 1)).β_trans p
  have hβ_val : ∀ (p : ℕ) [Fact p.Prime], ((β p : ℚ_[p])).valuation = 0 :=
    fun p _ => (seq (p + 1)).β_val p
  have hF_eq : ∀ {h k : ℕ}, h < k → (seq k).F h = F h :=
    fun {h _} hh => (hagree hh).1 h (Nat.lt_succ_self h) |>.1
  have hK_eq : ∀ {h k : ℕ}, h < k → (seq k).K h = K h :=
    fun {h _} hh => (hagree hh).1 h (Nat.lt_succ_self h) |>.2.1
  have hS_eq : ∀ {h k : ℕ}, h < k → (seq k).S h = S h :=
    fun {h _} hh => (hagree hh).1 h (Nat.lt_succ_self h) |>.2.2.2
  have hβ_eq : ∀ {p k : ℕ} [Fact p.Prime], p ∈ (seq k).assigned → (seq k).β p = β p := by
    intro p k _ hp
    rcases le_total k (p + 1) with hle | hle
    · exact ((hagree hle).2.2 p hp).1.symm
    · exact ((hagree hle).2.2 p (hp_in_assigned p)).1
  have hF_mon : ∀ i, (F i).Monic := fun i => (seq (i + 1)).F_monic i (Nat.lt_succ_self i)
  have hF_irred : ∀ i, Irreducible (F i) := fun i => (seq (i + 1)).F_irred i (Nat.lt_succ_self i)
  have hF_deg_ge : ∀ i, 5 ≤ (F i).natDegree := fun i => (seq (i + 1)).F_deg_ge i (Nat.lt_succ_self i)
  have hF_deg_mono : StrictMono (fun i => (F i).natDegree) := by
    intro i j hij
    have h1 := (seq (j + 1)).F_deg_mono i (by omega) j (Nat.lt_succ_self j) hij
    rw [hF_eq (by omega)] at h1
    exact h1
  have hF_eval0 : ∀ i, (F i).eval 0 ≠ 0 := fun i => (seq (i + 1)).F_eval0 i (Nat.lt_succ_self i)
  have hU_val_α : ∀ (h p : ℕ) [Fact p.Prime],
      valTrans (hα_trans p) (Ufunc F K h) = (prescribedVal h p : ℤ) := by
    intro h p _
    let k : ℕ := max (h + 1) (p + 1)
    have hhk : h < k := by omega
    have hpk : p ∈ (seq k).assigned := (hagree (by omega : p + 1 ≤ k)).2.1 (hp_in_assigned p)
    have hUeq : Ufunc F K h = Ufunc (seq k).F (seq k).K h :=
      Ufunc_congr (fun j hj => (hF_eq (lt_of_le_of_lt hj hhk)).symm) (hK_eq hhk).symm
    rw [hUeq]
    exact (seq k).U_val_α h hhk p hpk
  have hU_val_β : ∀ (h p : ℕ) [Fact p.Prime],
      valTrans (hβ_trans p) (Ufunc F K h) = 0 := by
    intro h p _
    let k : ℕ := max (h + 1) (p + 1)
    have hhk : h < k := by omega
    have hpk : p ∈ (seq k).assigned := (hagree (by omega : p + 1 ≤ k)).2.1 (hp_in_assigned p)
    have hUeq : Ufunc F K h = Ufunc (seq k).F (seq k).K h :=
      Ufunc_congr (fun j hj => (hF_eq (lt_of_le_of_lt hj hhk)).symm) (hK_eq hhk).symm
    have hfeq : evalTrans (hβ_trans p) = evalTrans ((seq k).β_trans p) := by
      apply IsFractionRing.lift_unique; intro P; simp [evalTrans_algebraMap, hβ_eq hpk]
    rw [hUeq]
    unfold valTrans; rw [hfeq]
    exact (seq k).U_val_β h hhk p hpk
  have hβ_w : ∃ M0 : ℕ, ∀ (p : ℕ) [Fact p.Prime], M0 < p →
      ∃ w : ℕ, Nat.log 2 p ≤ w ∧ w ≤ 2 * Nat.log 2 p ∧
        ∃ t : ℤ_[p], β p = (w : ℤ_[p]) + (p : ℤ_[p]) * t := by
    refine ⟨M 0, fun p _ hp => ?_⟩
    have hp_ass := hp_in_assigned p
    have hwp := (seq (p + 1)).w_prop p hp_ass
    have hM0eq : (seq (p + 1)).M 0 = M 0 :=
      (hagree (by omega : 1 ≤ p + 1)).1 0 (Nat.lt_succ_self 0) |>.2.2.1
    rw [hM0eq] at hwp
    have hb := hwp.2 (Nat.succ_pos p) hp
    exact ⟨(seq (p + 1)).w p, hb.1, hb.2, hwp.1⟩
  have ha_in_B : ∀ n, aFunc F K n ∈ Bring F := by
    intro n
    have hU_in_B : ∀ j, Ufunc F K j ∈ Bring F := by
      intro j
      unfold Ufunc Bpoly
      rw [div_eq_mul_inv, map_pow, map_prod, ← inv_pow, ← Finset.prod_inv_distrib]
      refine (Bring F).mul_mem (Subring.subset_closure (Or.inl ⟨F j, rfl⟩)) ?_
      refine Subring.pow_mem _ (Subring.prod_mem _ fun m _ => ?_) _
      exact Subring.subset_closure (Or.inr ⟨m, rfl⟩)
    induction n with
    | zero => exact Subring.subset_closure (Or.inl ⟨Polynomial.X, rfl⟩)
    | succ n ih =>
      simp only [aFunc, bFunc, qFunc]
      have hq_inv : (Ufunc F K (stageQ n))⁻¹ ∈ Bring F := by
        unfold Ufunc
        rw [inv_div, div_eq_mul_inv]
        exact (Bring F).mul_mem (Subring.subset_closure (Or.inl ⟨Bpoly F K (stageQ n), rfl⟩))
          (Subring.subset_closure (Or.inr ⟨stageQ n, rfl⟩))
      rw [div_eq_mul_inv]
      exact (Bring F).mul_mem ((Bring F).mul_mem ih (hU_in_B (stageB (n + 1)))) hq_inv
  have hU_ne_glob : ∀ m, Ufunc F K m ≠ 0 := fun m => by
    unfold Ufunc
    apply div_ne_zero
    · rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ))]
      exact (hF_mon m).ne_zero
    · rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ))]
      exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun r _ => (hF_mon r).ne_zero)
  have ha_ne_glob : ∀ m, aFunc F K m ≠ 0 := by
    intro m
    induction m with
    | zero => exact RatFunc.X_ne_zero
    | succ m ih => exact div_ne_zero (mul_ne_zero ih (hU_ne_glob _)) (hU_ne_glob _)
  have ha_val_α : ∀ n j,
      valTrans (hα_trans (nthPrime j)) (aFunc F K n) =
        if j < 2 * n then 0 else if j = 2 * n then 2 else 1 := by
    intro n
    induction n with
    | zero =>
      intro j
      simp only [aFunc, valTrans, evalTrans_X, hα_val (nthPrime j)]
      by_cases hj : j = 0
      · subst hj; simp [nthPrime_zero]
      · have hne2 : nthPrime j ≠ 2 := by
          rw [← nthPrime_zero]; exact fun h => hj (nthPrime_injective h)
        simp [hj, hne2]
    | succ n ih =>
      intro j
      simp only [aFunc, bFunc, qFunc]
      unfold valTrans
      rw [map_div₀, map_mul,
        padic_val_div (mul_ne_zero ((_root_.map_ne_zero _).mpr (ha_ne_glob n))
          ((_root_.map_ne_zero _).mpr (hU_ne_glob _)))
          ((_root_.map_ne_zero _).mpr (hU_ne_glob _)),
        Padic.valuation_mul ((_root_.map_ne_zero _).mpr (ha_ne_glob n))
          ((_root_.map_ne_zero _).mpr (hU_ne_glob _))]
      change valTrans (hα_trans (nthPrime j)) (aFunc F K n) +
          valTrans (hα_trans (nthPrime j)) (Ufunc F K (stageB (n + 1))) -
          valTrans (hα_trans (nthPrime j)) (Ufunc F K (stageQ n)) = _
      rw [ih j, hU_val_α (stageB (n + 1)) (nthPrime j), hU_val_α (stageQ n) (nthPrime j),
        prescribedVal_stageB, prescribedVal_stageQ]
      split_ifs <;> omega
  have ha_val_β : ∀ n (p : ℕ) [Fact p.Prime], valTrans (hβ_trans p) (aFunc F K n) = 0 := by
    intro n
    induction n with
    | zero =>
      intro p _
      simp only [aFunc, valTrans, evalTrans_X, hβ_val p]
    | succ n ih =>
      intro p _
      simp only [aFunc, bFunc, qFunc]
      unfold valTrans
      rw [map_div₀, map_mul,
        padic_val_div (mul_ne_zero ((_root_.map_ne_zero _).mpr (ha_ne_glob n))
          ((_root_.map_ne_zero _).mpr (hU_ne_glob _)))
          ((_root_.map_ne_zero _).mpr (hU_ne_glob _)),
        Padic.valuation_mul ((_root_.map_ne_zero _).mpr (ha_ne_glob n))
          ((_root_.map_ne_zero _).mpr (hU_ne_glob _))]
      change valTrans (hβ_trans p) (aFunc F K n) +
          valTrans (hβ_trans p) (Ufunc F K (stageB (n + 1))) -
          valTrans (hβ_trans p) (Ufunc F K (stageQ n)) = 0
      rw [ih p, hU_val_β (stageB (n + 1)) p, hU_val_β (stageQ n) p]
      ring
  refine ⟨{
    F := F
    K := K
    α := α
    β := β
    F_monic := hF_mon
    F_irred := hF_irred
    F_deg_ge := hF_deg_ge
    F_deg_strictMono := hF_deg_mono
    F_eval_zero_ne := hF_eval0
    α_trans := hα_trans
    β_trans := hβ_trans
    α_val := hα_val
    β_val := hβ_val
    H_exp_pos := fun i wp h => by
      have h1 := (seq (i + 1)).H_exp_pos i (Nat.lt_succ_self i) wp h
      rw [uExponents_congr (fun j hj => hK_eq (Nat.lt_succ_of_lt hj))] at h1
      exact h1
    H_deg_lt := fun i wp => by
      have h1 := (seq (i + 1)).H_deg_lt i (Nat.lt_succ_self i) wp
      rw [Hpoly_congr (fun j hj => hF_eq (Nat.lt_succ_of_lt hj))
        (fun j hj => hK_eq (Nat.lt_succ_iff.mpr hj)) wp] at h1
      exact h1
    b_val_α := fun n j => by
      unfold bFunc
      rw [hU_val_α (stageB n) (nthPrime j), prescribedVal_stageB]
      split_ifs <;> rfl
    b_val_β := fun n p _ => by
      unfold bFunc; exact hU_val_β (stageB n) p
    q_val_α := fun n j => by
      unfold qFunc
      rw [hU_val_α (stageQ n) (nthPrime j), prescribedVal_stageQ]
      split_ifs <;> rfl
    q_val_β := fun n p _ => by
      unfold qFunc; exact hU_val_β (stageQ n) p
    val_eventually := fun f hf => by
      obtain ⟨N1, hN1⟩ := primary_val_eventually_ordX α hα_trans hα_val f hf
      obtain ⟨N2, hN2⟩ := guard_val_eventually_zero β hβ_trans hβ_w f hf
      exact ⟨max N1 N2, fun p _ hp =>
        ⟨hN1 p (le_trans (le_max_left _ _) hp), hN2 p (le_trans (le_max_right _ _) hp)⟩⟩
    a_congr := fun m hm => by
      refine ⟨m + 1, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hkm : m ≤ k := by omega
      have hBmem : (aFunc F K (k + 1) - 1) / (m : RatFunc ℚ) ∈ Bring F := by
        rw [div_eq_mul_inv]
        have hm_inv : ((m : RatFunc ℚ))⁻¹ ∈ Bring F := by
          have : ((m : RatFunc ℚ))⁻¹ = algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C (m : ℚ)⁻¹) := by
            have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have h1 : (m : RatFunc ℚ) = RatFunc.C (m : ℚ) := by simp
            rw [h1, ← map_inv₀]; rfl
          rw [this]; exact Subring.subset_closure (Or.inl ⟨_, rfl⟩)
        exact (Bring F).mul_mem ((Bring F).sub_mem (ha_in_B (k + 1)) (Bring F).one_mem) hm_inv
      refine ⟨hBmem, fun p _ => ?_⟩
      have hm0 : (m : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdiv_nonneg : ∀ {γ : ℚ_[p]}
          (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0),
          0 ≤ valTrans hγ (aFunc F K (k + 1)) →
          (p ∣ m → evalTrans hγ (aFunc F K (k + 1)) - 1 = 0 ∨
            (max 1 k : ℤ) ≤ (evalTrans hγ (aFunc F K (k + 1)) - 1).valuation) →
          0 ≤ valTrans hγ ((aFunc F K (k + 1) - 1) / (m : RatFunc ℚ)) := by
        intro γ hγ ha_nn hdvd_case
        unfold valTrans
        rw [map_div₀, map_sub, map_one, map_natCast]
        by_cases hnum0 : evalTrans hγ (aFunc F K (k + 1)) - 1 = 0
        · rw [hnum0, zero_div]; simp
        · rw [padic_val_div hnum0 hm0]
          by_cases hpm : p ∣ m
          · have hge := (hdvd_case hpm).resolve_left hnum0
            have hvm : (m : ℚ_[p]).valuation = (padicValNat p m : ℤ) := by
              have hq := Padic.valuation_ratCast (p := p) (m : ℚ)
              simpa [padicValRat.of_nat] using hq
            have hvm_le : padicValNat p m ≤ m := by
              have h1 : p ^ padicValNat p m ∣ m := pow_padicValNat_dvd
              have h2 : p ^ padicValNat p m ≤ m := Nat.le_of_dvd (by omega) h1
              have h3 : padicValNat p m < p ^ padicValNat p m :=
                Nat.lt_pow_self (Fact.out : p.Prime).one_lt
              omega
            rw [hvm]; omega
          · rw [padic_val_natCast_of_not_dvd hpm, sub_zero]
            have hmin := Padic.le_valuation_add (x := evalTrans hγ (aFunc F K (k + 1))) (y := -1)
              (by simpa [sub_eq_add_neg] using hnum0)
            rw [← sub_eq_add_neg] at hmin
            rw [padic_val_neg, Padic.valuation_one] at hmin
            exact le_trans (le_min ha_nn le_rfl) hmin
      obtain ⟨j, hj⟩ := exists_nthPrime_eq (Fact.out : p.Prime)
      have ha_nn_α : 0 ≤ valTrans (hα_trans p) (aFunc F K (k + 1)) := by
        subst hj; rw [ha_val_α (k + 1) j]; split_ifs <;> omega
      have ha_nn_β : 0 ≤ valTrans (hβ_trans p) (aFunc F K (k + 1)) := by
        rw [ha_val_β (k + 1) p]
      have hstage_call : p ∣ m →
          (evalTrans (hα_trans p) (aFunc F K (k + 1)) - 1 = 0 ∨
            (max 1 k : ℤ) ≤ (evalTrans (hα_trans p) (aFunc F K (k + 1)) - 1).valuation) ∧
          (evalTrans (hβ_trans p) (aFunc F K (k + 1)) - 1 = 0 ∨
            (max 1 k : ℤ) ≤ (evalTrans (hβ_trans p) (aFunc F K (k + 1)) - 1).valuation) := by
        intro hpm
        have hple : p ≤ m := Nat.le_of_dvd (by omega) hpm
        have hj_le_p : j ≤ p := by
          rw [← hj]
          exact StrictMono.id_le nthPrime_strictMono j
        have hj_lt : j < 2 * k := by omega
        have hp_in_Sk : p ∈ (seq (stageQ k + 1)).S (stageQ k) := by
          have := hp_in_S p (stageQ k) (by unfold stageQ; omega)
          exact this
        have hpres0 : prescribedVal (stageQ k) p = 0 := by
          rw [← hj, prescribedVal_stageQ]
          have h1 : j ≠ 2 * k := by omega
          have h2 : j ≠ 2 * k + 1 := by omega
          have h3 : j ≠ 2 * k + 2 := by omega
          simp [h1, h2, h3]
        have hspec := (seq (stageQ k + 1)).a_congr_stage k (Nat.lt_succ_self _) p hp_in_Sk hpres0
        have ha_eq_k : aFunc (seq (stageQ k + 1)).F (seq (stageQ k + 1)).K k = aFunc F K k :=
          aFunc_congr (fun r hr => hF_eq (by unfold stageQ; omega)) (fun r hr => hK_eq (by unfold stageQ; omega))
        have ha_eq_k1 : aFunc (seq (stageQ k + 1)).F (seq (stageQ k + 1)).K (k + 1) = aFunc F K (k + 1) :=
          aFunc_congr (fun r hr => hF_eq (by unfold stageQ; omega)) (fun r hr => hK_eq (by unfold stageQ; omega))
        have hb_eq_k1 : bFunc (seq (stageQ k + 1)).F (seq (stageQ k + 1)).K (k + 1) = bFunc F K (k + 1) := by
          unfold bFunc
          exact Ufunc_congr (fun r hr => hF_eq (by simp only [stageB, stageQ] at *; omega))
            (hK_eq (by simp only [stageB, stageQ]; omega))
        rw [ha_eq_k, ha_eq_k1, hb_eq_k1] at hspec
        have hval_ab_α : valTrans (hα_trans p) (aFunc F K k * bFunc F K (k + 1)) = 0 := by
          unfold valTrans bFunc
          rw [map_mul, Padic.valuation_mul ((_root_.map_ne_zero _).mpr (ha_ne_glob k))
            ((_root_.map_ne_zero _).mpr (hU_ne_glob (stageB (k + 1))))]
          change valTrans (hα_trans p) (aFunc F K k) + valTrans (hα_trans p) (Ufunc F K (stageB (k + 1))) = 0
          subst hj
          rw [ha_val_α k j, if_pos hj_lt, hU_val_α (stageB (k + 1)) (nthPrime j), prescribedVal_stageB]
          have hj_ne : j ≠ 2 * (k + 1) := by omega
          simp [hj_ne]
        have hp_ass_k : p ∈ (seq (stageQ k + 1)).assigned :=
          (seq (stageQ k + 1)).S_sub_assigned (stageQ k) (Nat.lt_succ_self _) hp_in_Sk
        have hfeq_β : evalTrans ((seq (stageQ k + 1)).β_trans p) = evalTrans (hβ_trans p) := by
          apply IsFractionRing.lift_unique; intro P; simp [evalTrans_algebraMap, hβ_eq hp_ass_k]
        have hval_ab_β : valTrans ((seq (stageQ k + 1)).β_trans p) (aFunc F K k * bFunc F K (k + 1)) = 0 := by
          unfold valTrans bFunc; rw [hfeq_β]
          rw [map_mul, Padic.valuation_mul ((_root_.map_ne_zero _).mpr (ha_ne_glob k))
            ((_root_.map_ne_zero _).mpr (hU_ne_glob (stageB (k + 1))))]
          change valTrans (hβ_trans p) (aFunc F K k) + valTrans (hβ_trans p) (Ufunc F K (stageB (k + 1))) = 0
          rw [ha_val_β k p, hU_val_β (stageB (k + 1)) p, add_zero]
        refine ⟨hspec.1 hval_ab_α, ?_⟩
        have hb := hspec.2 hval_ab_β
        rwa [hfeq_β] at hb
      exact ⟨hdiv_nonneg (hα_trans p) ha_nn_α (fun hpm => (hstage_call hpm).1),
        hdiv_nonneg (hβ_trans p) ha_nn_β (fun hpm => (hstage_call hpm).2)⟩
    sep_retained := fun lam mu hlam hmu hne => by
      obtain ⟨t1, ht1⟩ := henum lam
      obtain ⟨t2, ht2⟩ := henum mu
      refine ⟨max t1 t2 + 1, fun i hi wp => ?_⟩
      have h1 := (seq (i + 1)).sep_stage i (Nat.lt_succ_self i) t1 (by omega) t2 (by omega)
        (by rw [ht1, ht2]; exact hne)
        (fun j hj => by rw [hF_eq (Nat.lt_succ_of_lt hj), ht1]; exact hlam j)
        (fun j hj => by rw [hF_eq (Nat.lt_succ_of_lt hj), ht2]; exact hmu j) wp
      rw [ht1, ht2, Hpoly_congr (fun j hj => hF_eq (Nat.lt_succ_of_lt hj))
        (fun j hj => hK_eq (Nat.lt_succ_iff.mpr hj)) wp] at h1
      exact h1
    deriv_retained := fun lam hlam => by
      obtain ⟨t, ht⟩ := henum lam
      refine ⟨t + 1, fun i hi wp => ?_⟩
      have h1 := (seq (i + 1)).deriv_stage i (Nat.lt_succ_self i) t (by omega)
        (fun j hj => by rw [hF_eq (Nat.lt_succ_of_lt hj), ht]; exact hlam j) wp
      rw [ht, Hpoly_congr (fun j hj => hF_eq (Nat.lt_succ_of_lt hj))
        (fun j hj => hK_eq (Nat.lt_succ_iff.mpr hj)) wp] at h1
      exact h1
    deriv_padic_α := fun p _ M0 => by
      refine ⟨max p ((-M0).toNat), fun i hi wp => ?_⟩
      have hpS : p ∈ (seq (i + 1)).S i := hp_in_S p i (by omega)
      have h1 := ((seq (i + 1)).deriv_padic_stage i (Nat.lt_succ_self i) p hpS wp).1
      rw [Hpoly_congr (fun j hj => hF_eq (Nat.lt_succ_of_lt hj))
        (fun j hj => hK_eq (Nat.lt_succ_iff.mpr hj)) wp] at h1
      exact ⟨h1.1, le_trans h1.2 (by omega)⟩
    deriv_padic_β := fun p _ M0 => by
      refine ⟨max p ((-M0).toNat), fun i hi wp => ?_⟩
      have hpS : p ∈ (seq (i + 1)).S i := hp_in_S p i (by omega)
      have hp_ass : p ∈ (seq (i + 1)).assigned :=
        (seq (i + 1)).S_sub_assigned i (Nat.lt_succ_self i) hpS
      have h1 := ((seq (i + 1)).deriv_padic_stage i (Nat.lt_succ_self i) p hpS wp).2
      rw [hβ_eq hp_ass, Hpoly_congr (fun j hj => hF_eq (Nat.lt_succ_of_lt hj))
        (fun j hj => hK_eq (Nat.lt_succ_iff.mpr hj)) wp] at h1
      exact ⟨h1.1, le_trans h1.2 (by omega)⟩
    div_est := fun p _ s => by
      refine ⟨max p s, fun i hi wp => ?_⟩
      have hpS : p ∈ (seq (i + 1)).S i := hp_in_S p i (by omega)
      have hp_ass : p ∈ (seq (i + 1)).assigned :=
        (seq (i + 1)).S_sub_assigned i (Nat.lt_succ_self i) hpS
      have h1 := (seq (i + 1)).div_est_stage i (Nat.lt_succ_self i) p hpS s (by omega) wp
      rw [hβ_eq hp_ass, wFunc_congr (fun j hj => hF_eq (Nat.lt_succ_iff.mpr hj))
        (fun j hj => hK_eq (Nat.lt_succ_iff.mpr hj)) wp] at h1
      exact h1
  }⟩
end B
theorem exists_realizationData : Nonempty RealizationData := B.exists_realizationData
end OMA.P_arxiv_2611_31549

namespace OMA.P_arxiv_2611_31549
open Polynomial RatFunc
namespace A2
lemma ratFunc_C_eq_algebraMap {K : Type*} [Field K] (c : K) :
    RatFunc.C c = algebraMap K (RatFunc K) c :=
  (IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) c).symm
lemma ratFunc_C_eq_algebraMap_rat (q : ℚ) :
    RatFunc.C q = algebraMap ℚ (RatFunc ℚ) q := by
  have h1 : RatFunc.C q = (q : RatFunc ℚ) := by
    simp
  have h2 : algebraMap ℚ (RatFunc ℚ) q = (q : RatFunc ℚ) := by
    simp
  exact h1.trans h2.symm
lemma ratFuncMap_algebraMap_coeff (E : Type*) [Field E] [Algebra ℚ E] (q : ℚ) :
    ratFuncMap E (algebraMap ℚ (RatFunc ℚ) q) =
      algebraMap E (RatFunc E) (algebraMap ℚ E q) := by
  rw [← ratFunc_C_eq_algebraMap_rat, ← ratFunc_C_eq_algebraMap]
  exact ratFuncMap_C E q
lemma exists_common_denom (s : Finset (RatFunc ℚ)) :
    ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ ∀ h ∈ s,
      ∃ P : Polynomial ℚ, h * algebraMap (Polynomial ℚ) (RatFunc ℚ) Q =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) P := by
  classical
  refine ⟨∏ h ∈ s, h.denom, Finset.prod_ne_zero_iff.mpr fun h _ => RatFunc.denom_ne_zero h, ?_⟩
  intro h hh
  have hdvd : h.denom ∣ ∏ g ∈ s, g.denom := Finset.dvd_prod_of_mem _ hh
  rcases hdvd with ⟨R, hR⟩
  refine ⟨h.num * R, ?_⟩
  rw [hR, map_mul, map_mul, ← mul_assoc]
  have hnd : h * algebraMap (Polynomial ℚ) (RatFunc ℚ) h.denom =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) h.num := by
    have hne : algebraMap (Polynomial ℚ) (RatFunc ℚ) h.denom ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ))]
      exact RatFunc.denom_ne_zero h
    conv_lhs => arg 1; rw [← RatFunc.num_div_denom h]
    exact div_mul_cancel₀ _ hne
  rw [hnd]
lemma descent_apply_functional (E : Type*) [Field E] [Algebra ℚ E]
    (φ : E →ₗ[ℚ] ℚ) {ι : Type*} (s : Finset ι)
    (c : ι → E) (g : ι → RatFunc ℚ) (f : RatFunc ℚ)
    (hrel : ratFuncMap E f = ∑ i ∈ s, RatFunc.C (c i) * ratFuncMap E (g i)) :
    RatFunc.C (φ 1) * f = ∑ i ∈ s, RatFunc.C (φ (c i)) * g i := by
  classical
  obtain ⟨Q, hQne, hQ⟩ := exists_common_denom (insert f (s.image g))
  obtain ⟨Pf, hPf⟩ := hQ f (Finset.mem_insert_self _ _)
  have hPg : ∀ i ∈ s, ∃ P : Polynomial ℚ,
      g i * algebraMap (Polynomial ℚ) (RatFunc ℚ) Q =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) P :=
    fun i hi => hQ (g i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g hi))
  choose Pg hPg using hPg
  have hmul : ratFuncMap E f * ratFuncMap E (algebraMap (Polynomial ℚ) (RatFunc ℚ) Q) =
      (∑ i ∈ s, RatFunc.C (c i) * ratFuncMap E (g i)) *
        ratFuncMap E (algebraMap (Polynomial ℚ) (RatFunc ℚ) Q) := by
    rw [hrel]
  rw [← map_mul, hPf, ratFuncMap_algebraMap, Finset.sum_mul] at hmul
  have hsum : ∑ i ∈ s, RatFunc.C (c i) * ratFuncMap E (g i) *
        ratFuncMap E (algebraMap (Polynomial ℚ) (RatFunc ℚ) Q) =
      algebraMap (Polynomial E) (RatFunc E)
        (∑ i ∈ s, Polynomial.C (c i) * (if hi : i ∈ s then Pg i hi else 0).map (algebraMap ℚ E)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_assoc, ← map_mul, hPg i hi, ratFuncMap_algebraMap, dif_pos hi, map_mul]
    rfl
  rw [hsum] at hmul
  have hpolyE : Pf.map (algebraMap ℚ E) =
      ∑ i ∈ s, Polynomial.C (c i) * (if hi : i ∈ s then Pg i hi else 0).map (algebraMap ℚ E) :=
    IsFractionRing.injective (Polynomial E) (RatFunc E) hmul
  have hphi_mul : ∀ (e : E) (q : ℚ), φ (e * algebraMap ℚ E q) = q * φ e := by
    intro e q
    have : e * algebraMap ℚ E q = q • e := by rw [Algebra.smul_def, mul_comm]
    rw [this, map_smul, smul_eq_mul]
  have hpolyQ : Polynomial.C (φ 1) * Pf =
      ∑ i ∈ s, Polynomial.C (φ (c i)) * (if hi : i ∈ s then Pg i hi else 0) := by
    ext n
    have hcoeff := congr_arg (fun p : Polynomial E => p.coeff n) hpolyE
    simp only [Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul] at hcoeff
    have hphi := congr_arg φ hcoeff
    rw [map_sum] at hphi
    have hlhs : φ (algebraMap ℚ E (Pf.coeff n)) = φ 1 * Pf.coeff n := by
      have : algebraMap ℚ E (Pf.coeff n) = (Pf.coeff n) • (1 : E) := by
        rw [Algebra.smul_def, mul_one]
      rw [this, map_smul, smul_eq_mul, mul_comm]
    rw [hlhs] at hphi
    simp only [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    rw [hphi]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hphi_mul, mul_comm]
  have hQ_ne' : algebraMap (Polynomial ℚ) (RatFunc ℚ) Q ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ))]
    exact hQne
  apply mul_right_cancel₀ hQ_ne'
  rw [mul_assoc, hPf, Finset.sum_mul]
  have hrhs : ∑ i ∈ s, RatFunc.C (φ (c i)) * g i * algebraMap (Polynomial ℚ) (RatFunc ℚ) Q =
      algebraMap (Polynomial ℚ) (RatFunc ℚ)
        (∑ i ∈ s, Polynomial.C (φ (c i)) * (if hi : i ∈ s then Pg i hi else 0)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_assoc, hPg i hi, dif_pos hi, map_mul]
    rfl
  rw [hrhs, ← hpolyQ, map_mul]
  rfl
lemma exists_rat_functional_one (E : Type*) [Field E] [Algebra ℚ E] :
    ∃ φ : E →ₗ[ℚ] ℚ, φ 1 = 1 := by
  have hker : LinearMap.ker (Algebra.linearMap ℚ E) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (algebraMap ℚ E).injective
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ E) hker
  refine ⟨φ, ?_⟩
  have h1 := LinearMap.congr_fun hφ (1 : ℚ)
  simpa using h1
lemma exists_rat_functional_ne_zero (E : Type*) [Field E] [Algebra ℚ E] {e : E} (he : e ≠ 0) :
    ∃ φ : E →ₗ[ℚ] ℚ, φ e = 1 := by
  have hker : LinearMap.ker (LinearMap.toSpanSingleton ℚ E e) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro a b hab
    simp only [LinearMap.toSpanSingleton_apply] at hab
    have hsub : (a - b) • e = 0 := by rw [sub_smul, hab, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 he
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.toSpanSingleton ℚ E e) hker
  refine ⟨φ, ?_⟩
  have h1 := LinearMap.congr_fun hφ (1 : ℚ)
  simpa using h1
lemma C_mul_mem_span_rat (S : Set (RatFunc ℚ)) (q : ℚ) {x : RatFunc ℚ}
    (hx : x ∈ Submodule.span ℚ S) :
    RatFunc.C q * x ∈ Submodule.span ℚ S := by
  have h := Submodule.smul_mem (Submodule.span ℚ S) q hx
  rw [Algebra.smul_def, ← ratFunc_C_eq_algebraMap_rat] at h
  exact h
lemma descent_mem_span (E : Type*) [Field E] [Algebra ℚ E]
    (S : Set (RatFunc ℚ)) (f : RatFunc ℚ)
    (hf : ratFuncMap E f ∈ Submodule.span E (ratFuncMap E '' S)) :
    f ∈ Submodule.span ℚ S := by
  rw [Submodule.mem_span_iff_exists_finset_subset] at hf
  obtain ⟨c, s, hs, _, hsum⟩ := hf
  have hchoose : ∀ x ∈ s, ∃ g ∈ S, ratFuncMap E g = x := fun x hx => hs hx
  choose g hgS hgeq using hchoose
  classical
  have hrel : ratFuncMap E f =
      ∑ x ∈ s, RatFunc.C (c x) * ratFuncMap E (if hx : x ∈ s then g x hx else 0) := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [dif_pos hx, hgeq x hx, Algebra.smul_def, ← ratFunc_C_eq_algebraMap]
  obtain ⟨φ, hφ1⟩ := exists_rat_functional_one E
  have hdesc := descent_apply_functional E φ s c (fun x => if hx : x ∈ s then g x hx else 0) f hrel
  rw [hφ1, map_one, one_mul] at hdesc
  rw [hdesc]
  refine Submodule.sum_mem _ fun x hx => ?_
  rw [dif_pos hx]
  exact C_mul_mem_span_rat S (φ (c x)) (Submodule.subset_span (hgS x hx))
lemma linearIndependent_ratFuncMap_C (E : Type*) [Field E] [Algebra ℚ E]
    {ι : Type*} {e : ι → RatFunc ℚ} (he : LinearIndependent ℚ e)
    (s : Finset ι) (c : ι → E)
    (hsum : ∑ j ∈ s, RatFunc.C (c j) * ratFuncMap E (e j) = 0) :
    ∀ i ∈ s, c i = 0 := by
  intro i hi
  by_contra hci
  obtain ⟨φ, hφ⟩ := exists_rat_functional_ne_zero E hci
  have hrel : ratFuncMap E 0 = ∑ j ∈ s, RatFunc.C (c j) * ratFuncMap E (e j) := by
    rw [map_zero, hsum]
  have hdesc := descent_apply_functional E φ s c e 0 hrel
  rw [mul_zero] at hdesc
  have h0 : φ (c i) = 0 := by
    apply (linearIndependent_iff'.mp he) s (fun j => φ (c j)) _ i hi
    rw [hdesc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, ← ratFunc_C_eq_algebraMap_rat]
  rw [hφ] at h0
  exact one_ne_zero h0
lemma descent_unique_coeffs (E : Type*) [Field E] [Algebra ℚ E]
    {ι : Type*} [Fintype ι] {e : ι → RatFunc ℚ} (he : LinearIndependent ℚ e)
    (c : ι → E) (f : RatFunc ℚ)
    (hrel : ratFuncMap E f = ∑ i : ι, RatFunc.C (c i) * ratFuncMap E (e i)) :
    ∃ q : ι → ℚ, f = ∑ i : ι, RatFunc.C (q i) * e i ∧
      ∀ i : ι, algebraMap ℚ E (q i) = c i := by
  obtain ⟨φ, hφ1⟩ := exists_rat_functional_one E
  have hdesc := descent_apply_functional E φ Finset.univ c e f hrel
  rw [hφ1, map_one, one_mul] at hdesc
  refine ⟨fun i => φ (c i), hdesc, ?_⟩
  have hrel2 : ratFuncMap E f =
      ∑ i : ι, RatFunc.C (algebraMap ℚ E (φ (c i))) * ratFuncMap E (e i) := by
    conv_lhs => rw [hdesc]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ratFuncMap_C]
  have hdiff : ∑ i : ι, RatFunc.C (algebraMap ℚ E (φ (c i)) - c i) * ratFuncMap E (e i) = 0 := by
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← hrel2, ← hrel, sub_self]
  intro i
  have hi0 := linearIndependent_ratFuncMap_C E he Finset.univ
    (fun j => algebraMap ℚ E (φ (c j)) - c j) hdiff i (Finset.mem_univ i)
  exact sub_eq_zero.mp hi0
lemma module_finite_of_monic_eq {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (x : S) (G : Polynomial R) (hG : G.Monic) (heval : Polynomial.aeval x G = 0)
    (hgen : ∀ s : S, s ∈ Algebra.adjoin R ({x} : Set S)) :
    Module.Finite R S := by
  let d := G.natDegree
  let spanPow : Submodule R S := Submodule.span R (Set.range (fun j : Fin d => x ^ j.1))
  have hx_pow : ∀ n : ℕ, x ^ n ∈ spanPow := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hlt : n < d
      · exact Submodule.subset_span ⟨⟨n, hlt⟩, rfl⟩
      · have hnd : n = (n - d) + d := by omega
        have hxd : x ^ d = - ∑ j ∈ Finset.range d, G.coeff j • x ^ j := by
          have hsum := Polynomial.as_sum_range_C_mul_X_pow G
          have hev0 : Polynomial.aeval x G = 0 := heval
          rw [hsum, map_sum, Finset.sum_range_succ] at hev0
          have hlead : G.coeff d = 1 := hG.leadingCoeff
          change (∑ j ∈ Finset.range d, Polynomial.aeval x (Polynomial.C (G.coeff j) * Polynomial.X ^ j)) +
            Polynomial.aeval x (Polynomial.C (G.coeff d) * Polynomial.X ^ d) = 0 at hev0
          rw [hlead, map_one, one_mul, map_pow, Polynomial.aeval_X] at hev0
          have hterms : ∑ j ∈ Finset.range d,
              Polynomial.aeval x (Polynomial.C (G.coeff j) * Polynomial.X ^ j) =
              ∑ j ∈ Finset.range d, G.coeff j • x ^ j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]
          rw [hterms] at hev0
          exact eq_neg_of_add_eq_zero_right hev0
        rw [hnd, pow_add, hxd, mul_neg, Finset.mul_sum]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
        rw [Finset.mem_range] at hj
        rw [mul_smul_comm, ← pow_add]
        exact Submodule.smul_mem _ _ (ih (n - d + j) (by omega))
  have hmul_x : ∀ b ∈ spanPow, b * x ∈ spanPow := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨j, rfl⟩
      rw [← pow_succ]
      exact hx_pow (j.1 + 1)
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add u v _ _ ihu ihv => rw [add_mul]; exact Submodule.add_mem _ ihu ihv
    | smul c u _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
  have hmul_x_pow : ∀ b ∈ spanPow, ∀ n : ℕ, b * x ^ n ∈ spanPow := by
    intro b hb n
    induction n with
    | zero => simpa using hb
    | succ m ihm =>
      rw [pow_succ, ← mul_assoc]
      exact hmul_x _ ihm
  have hmul : ∀ b1 ∈ spanPow, ∀ b2 ∈ spanPow, b1 * b2 ∈ spanPow := by
    intro b1 hb1 b2 hb2
    induction hb2 using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨j, rfl⟩
      exact hmul_x_pow b1 hb1 j.1
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add u v _ _ ihu ihv => rw [mul_add]; exact Submodule.add_mem _ ihu ihv
    | smul c u _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
  have htop : spanPow = ⊤ := by
    rw [eq_top_iff]
    intro s _
    suffices h : s ∈ spanPow from h
    have hs := hgen s
    induction hs using Algebra.adjoin_induction with
    | mem u hu =>
      rw [Set.mem_singleton_iff] at hu
      subst hu
      simpa using hx_pow 1
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (by simpa using hx_pow 0)
    | add u v _ _ ihu ihv => exact Submodule.add_mem _ (ihu trivial) (ihv trivial)
    | mul u v _ _ ihu ihv => exact hmul _ (ihu trivial) _ (ihv trivial)
  rw [Module.finite_def, ← htop]
  exact Submodule.fg_span (Set.finite_range _)
lemma algebra_surjective_of_fibre_surj {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S]
    (hfibre : ∀ m : Ideal R, m.IsMaximal →
      ∀ s : S, ∃ r : R, s - algebraMap R S r ∈ Ideal.map (algebraMap R S) m) :
    Function.Surjective (algebraMap R S) := by
  let N : Submodule R S := LinearMap.range (Algebra.linearMap R S)
  suffices hN : N = ⊤ by
    intro s
    have hs : s ∈ N := by rw [hN]; trivial
    exact hs
  by_contra hN_ne
  have hQ_nontriv : Nontrivial (S ⧸ N) := by
    have hlt : N < ⊤ := lt_top_iff_ne_top.mpr hN_ne
    obtain ⟨s, _, hsN⟩ := SetLike.exists_of_lt hlt
    refine ⟨⟨Submodule.Quotient.mk s, 0, ?_⟩⟩
    intro h0
    exact hsN ((Submodule.Quotient.mk_eq_zero N).mp h0)
  have hQ_fin : Module.Finite R (S ⧸ N) := Module.Finite.of_surjective N.mkQ N.mkQ_surjective
  have hQ_fg : (⊤ : Submodule R (S ⧸ N)).FG := Module.Finite.fg_top
  let ann : Ideal R := Module.annihilator R (S ⧸ N)
  have hann_ne : ann ≠ ⊤ := by
    rw [ne_eq, Ideal.eq_top_iff_one, Module.mem_annihilator]
    intro h1
    obtain ⟨x, hx⟩ := exists_ne (0 : S ⧸ N)
    have := h1 x
    rw [one_smul] at this
    exact hx this
  obtain ⟨m, hm, hann_le⟩ := Ideal.exists_le_maximal ann hann_ne
  have htop_le : (⊤ : Submodule R (S ⧸ N)) ≤ m • (⊤ : Submodule R (S ⧸ N)) := by
    intro q _
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective N q
    obtain ⟨r0, hr0⟩ := hfibre m hm s
    have hdiff : Submodule.Quotient.mk (p := N) s =
        Submodule.Quotient.mk (p := N) (s - algebraMap R S r0) := by
      rw [Submodule.Quotient.eq]
      have : s - (s - algebraMap R S r0) = algebraMap R S r0 := by abel
      rw [this]
      exact ⟨r0, rfl⟩
    rw [hdiff]
    have hmap_le : ∀ y ∈ Ideal.map (algebraMap R S) m, y ∈ m • (⊤ : Submodule R S) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem u hu =>
        rcases hu with ⟨a, ha, rfl⟩
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem_smul ha trivial
      | zero => exact Submodule.zero_mem _
      | add u v _ _ ihu ihv => exact Submodule.add_mem _ ihu ihv
      | smul c u _ ih =>
        change c * u ∈ m • (⊤ : Submodule R S)
        refine Submodule.smul_induction_on ih ?_ ?_
        · intro a ha b _
          rw [mul_smul_comm]
          exact Submodule.smul_mem_smul ha trivial
        · intro x z hx hz
          rw [mul_add]
          exact Submodule.add_mem _ hx hz
    refine Submodule.smul_induction_on (hmap_le _ hr0) ?_ ?_
    · intro a ha b _
      rw [Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem_smul ha trivial
    · intro x z hx hz
      rw [Submodule.Quotient.mk_add]
      exact Submodule.add_mem _ hx hz
  obtain ⟨r0, hr0_sub, hr0_ann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m ⊤ hQ_fg htop_le
  have hr0_m : r0 ∈ m := hann_le (Module.mem_annihilator.mpr fun x => hr0_ann x trivial)
  have h1_m : (1 : R) ∈ m := by
    have : (1 : R) = r0 - (r0 - 1) := by ring
    rw [this]
    exact m.sub_mem hr0_m hr0_sub
  exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr h1_m)
noncomputable def Tval (r : RealizationData) (T : Subring r.D) : Subring (RatFunc ℚ) :=
  T.map r.D.subtype
lemma mem_Tval_iff (r : RealizationData) (T : Subring r.D) (x : RatFunc ℚ) :
    x ∈ Tval r T ↔ ∃ hx : x ∈ r.D, (⟨x, hx⟩ : r.D) ∈ T := by
  constructor
  · rintro ⟨⟨y, hy⟩, hyT, rfl⟩
    exact ⟨hy, hyT⟩
  · rintro ⟨hx, hxT⟩
    exact ⟨⟨x, hx⟩, hxT, rfl⟩
lemma Tval_le_D (r : RealizationData) (T : Subring r.D) : Tval r T ≤ r.D := by
  intro x hx
  exact ((mem_Tval_iff r T x).mp hx).1
lemma D_le_B (r : RealizationData) : r.D ≤ r.B :=
  fun _ hx => hx.1
noncomputable def BQ (r : RealizationData) : Subalgebra ℚ (RatFunc ℚ) where
  carrier := (r.B : Set (RatFunc ℚ))
  mul_mem' := r.B.mul_mem
  one_mem' := r.B.one_mem
  add_mem' := r.B.add_mem
  zero_mem' := r.B.zero_mem
  algebraMap_mem' q := by
    change algebraMap ℚ (RatFunc ℚ) q ∈ Bring r.F
    rw [IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) (RatFunc ℚ) q]
    exact Subring.subset_closure (Or.inl ⟨Polynomial.C q, rfl⟩)
noncomputable def TQ (r : RealizationData) (T : Subring r.D) : Subalgebra ℚ (RatFunc ℚ) where
  carrier := {x : RatFunc ℚ | ∃ n : ℕ, 0 < n ∧ (n : RatFunc ℚ) * x ∈ Tval r T}
  mul_mem' := by
    rintro x y ⟨nx, hnx, hx⟩ ⟨ny, hny, hy⟩
    refine ⟨nx * ny, Nat.mul_pos hnx hny, ?_⟩
    have heq : ((nx * ny : ℕ) : RatFunc ℚ) * (x * y) =
        ((nx : RatFunc ℚ) * x) * ((ny : RatFunc ℚ) * y) := by push_cast; ring
    rw [heq]
    exact (Tval r T).mul_mem hx hy
  one_mem' := ⟨1, Nat.one_pos, by simp [(Tval r T).one_mem]⟩
  add_mem' := by
    rintro x y ⟨nx, hnx, hx⟩ ⟨ny, hny, hy⟩
    refine ⟨nx * ny, Nat.mul_pos hnx hny, ?_⟩
    have heq : ((nx * ny : ℕ) : RatFunc ℚ) * (x + y) =
        (ny : RatFunc ℚ) * ((nx : RatFunc ℚ) * x) +
        (nx : RatFunc ℚ) * ((ny : RatFunc ℚ) * y) := by push_cast; ring
    rw [heq]
    exact (Tval r T).add_mem
      ((Tval r T).mul_mem (natCast_mem (Tval r T) ny) hx)
      ((Tval r T).mul_mem (natCast_mem (Tval r T) nx) hy)
  zero_mem' := ⟨1, Nat.one_pos, by simp [(Tval r T).zero_mem]⟩
  algebraMap_mem' q := by
    refine ⟨q.den, q.pos, ?_⟩
    have hq : (q.den : RatFunc ℚ) * algebraMap ℚ (RatFunc ℚ) q = (q.num : RatFunc ℚ) := by
      have h1 : (q.den : RatFunc ℚ) = algebraMap ℚ (RatFunc ℚ) (q.den : ℚ) := by simp
      have h2 : (q.num : RatFunc ℚ) = algebraMap ℚ (RatFunc ℚ) (q.num : ℚ) := by simp
      rw [h1, h2, ← map_mul]
      congr 1
      exact Rat.den_mul_eq_num q
    rw [hq]
    exact intCast_mem (Tval r T) q.num
lemma Tval_le_TQ (r : RealizationData) (T : Subring r.D) :
    Tval r T ≤ (TQ r T).toSubring :=
  fun x hx => ⟨1, Nat.one_pos, by simpa using hx⟩
lemma TQ_le_BQ (r : RealizationData) (T : Subring r.D) :
    TQ r T ≤ BQ r := by
  rintro x ⟨n, hn, hx⟩
  have hxB : (n : RatFunc ℚ) * x ∈ BQ r := D_le_B r (Tval_le_D r T hx)
  have hinv : algebraMap ℚ (RatFunc ℚ) ((n : ℚ)⁻¹) ∈ BQ r := (BQ r).algebraMap_mem _
  have hmul : algebraMap ℚ (RatFunc ℚ) ((n : ℚ)⁻¹) * ((n : RatFunc ℚ) * x) = x := by
    have hn0 : (n : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hinv' : algebraMap ℚ (RatFunc ℚ) ((n : ℚ)⁻¹) = (n : RatFunc ℚ)⁻¹ := by simp
    rw [hinv', ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  rw [← hmul]
  exact (BQ r).mul_mem hinv hxB
noncomputable def subalgebraSpan (E : Type*) [Field E] [Algebra ℚ E]
    (A : Subalgebra ℚ (RatFunc ℚ)) : Subalgebra E (RatFunc E) where
  carrier := (Submodule.span E (ratFuncMap E '' (A : Set (RatFunc ℚ))) : Set (RatFunc E))
  mul_mem' := by
    intro x y hx hy
    change x * y ∈ Submodule.span E (ratFuncMap E '' (A : Set (RatFunc ℚ)))
    induction hx using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨a, ha, rfl⟩
      induction hy using Submodule.span_induction with
      | mem v hv =>
        rcases hv with ⟨b, hb, rfl⟩
        rw [← map_mul]
        exact Submodule.subset_span ⟨a * b, A.mul_mem ha hb, rfl⟩
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add v1 v2 _ _ ih1 ih2 => rw [mul_add]; exact Submodule.add_mem _ ih1 ih2
      | smul c v _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add u1 u2 _ _ ih1 ih2 => rw [add_mul]; exact Submodule.add_mem _ ih1 ih2
    | smul c u _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
  one_mem' := Submodule.subset_span ⟨1, A.one_mem, map_one _⟩
  add_mem' := fun hx hy => Submodule.add_mem _ hx hy
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' c := by
    change algebraMap E (RatFunc E) c ∈ Submodule.span E (ratFuncMap E '' (A : Set (RatFunc ℚ)))
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨1, A.one_mem, map_one _⟩)
lemma subalgebraSpan_mono (E : Type*) [Field E] [Algebra ℚ E]
    {A1 A2 : Subalgebra ℚ (RatFunc ℚ)} (h : A1 ≤ A2) :
    subalgebraSpan E A1 ≤ subalgebraSpan E A2 :=
  Submodule.span_mono (Set.image_mono h)
lemma ratFuncMap_mem_subalgebraSpan (E : Type*) [Field E] [Algebra ℚ E]
    {A : Subalgebra ℚ (RatFunc ℚ)} {x : RatFunc ℚ} (hx : x ∈ A) :
    ratFuncMap E x ∈ subalgebraSpan E A :=
  Submodule.subset_span ⟨x, hx, rfl⟩
noncomputable def Fmap (r : RealizationData) (E : Type*) [Field E] [Algebra ℚ E] (j : ℕ) :
    Polynomial E :=
  (r.F j).map (algebraMap ℚ E)
noncomputable def Smon (r : RealizationData) (E : Type*) [Field E] [Algebra ℚ E] :
    Submonoid (Polynomial E) :=
  Submonoid.closure (Set.range (Fmap r E))
lemma Fmap_monic (r : RealizationData) (E : Type*) [Field E] [Algebra ℚ E] (j : ℕ) :
    (Fmap r E j).Monic :=
  (r.F_monic j).map (algebraMap ℚ E)
lemma Smon_monic (r : RealizationData) (E : Type*) [Field E] [Algebra ℚ E]
    {s : Polynomial E} (hs : s ∈ Smon r E) : s.Monic := by
  induction hs using Submonoid.closure_induction with
  | mem x hx => rcases hx with ⟨j, rfl⟩; exact Fmap_monic r E j
  | one => exact Polynomial.monic_one
  | mul x y _ _ hx hy => exact hx.mul hy
lemma Smon_ne_zero (r : RealizationData) (E : Type*) [Field E] [Algebra ℚ E]
    {s : Polynomial E} (hs : s ∈ Smon r E) : s ≠ 0 :=
  (Smon_monic r E hs).ne_zero
lemma algebraMap_poly_mem_BE (r : RealizationData) (E : Type*) [Field E] [Algebra ℚ E]
    (P : Polynomial E) :
    algebraMap (Polynomial E) (RatFunc E) P ∈ subalgebraSpan E (BQ r) := by
  rw [Polynomial.as_sum_range_C_mul_X_pow P, map_sum]
  refine (subalgebraSpan E (BQ r)).sum_mem fun n _ => ?_
  rw [map_mul, map_pow]
  refine (subalgebraSpan E (BQ r)).mul_mem ?_ ((subalgebraSpan E (BQ r)).pow_mem ?_ n)
  · have hc : algebraMap (Polynomial E) (RatFunc E) (Polynomial.C (P.coeff n)) =
        algebraMap E (RatFunc E) (P.coeff n) :=
      (IsScalarTower.algebraMap_apply E (Polynomial E) (RatFunc E) (P.coeff n)).symm
    rw [hc]
    exact (subalgebraSpan E (BQ r)).algebraMap_mem _
  · have hX : algebraMap (Polynomial E) (RatFunc E) Polynomial.X =
        ratFuncMap E (RatFunc.X : RatFunc ℚ) := by
      rw [ratFuncMap_X]; rfl
    rw [hX]
    have hXQ : (RatFunc.X : RatFunc ℚ) ∈ BQ r :=
      Subring.subset_closure (Or.inl ⟨Polynomial.X, rfl⟩)
    exact ratFuncMap_mem_subalgebraSpan E hXQ
lemma inv_Smon_mem_BE (r : RealizationData) (E : Type*) [Field E] [Algebra ℚ E]
    {s : Polynomial E} (hs : s ∈ Smon r E) :
    (algebraMap (Polynomial E) (RatFunc E) s)⁻¹ ∈ subalgebraSpan E (BQ r) := by
  induction hs using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨j, rfl⟩
    have hEq : (algebraMap (Polynomial E) (RatFunc E) (Fmap r E j))⁻¹ =
        ratFuncMap E ((algebraMap (Polynomial ℚ) (RatFunc ℚ) (r.F j))⁻¹) := by
      rw [map_inv₀, ratFuncMap_algebraMap]
      rfl
    rw [hEq]
    have hFjQ : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (r.F j))⁻¹ ∈ BQ r :=
      Subring.subset_closure (Or.inr ⟨j, rfl⟩)
    exact ratFuncMap_mem_subalgebraSpan E hFjQ
  | one => simp [(subalgebraSpan E (BQ r)).one_mem]
  | mul x y _ _ hx hy =>
    rw [map_mul, mul_inv]
    exact (subalgebraSpan E (BQ r)).mul_mem hx hy
lemma mem_BQ_exists_div_Smon (r : RealizationData) {y : RatFunc ℚ} (hy : y ∈ BQ r) :
    ∃ P : Polynomial ℚ, ∃ s ∈ Smon r ℚ,
      y = algebraMap (Polynomial ℚ) (RatFunc ℚ) P / algebraMap (Polynomial ℚ) (RatFunc ℚ) s := by
  change y ∈ Bring r.F at hy
  induction hy using Subring.closure_induction with
  | mem u hu =>
    rcases hu with ⟨P, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨P, 1, (Smon r ℚ).one_mem, by simp⟩
    · refine ⟨1, Fmap r ℚ j, Submonoid.subset_closure ⟨j, rfl⟩, ?_⟩
      simp [Fmap, one_div]
  | zero => exact ⟨0, 1, (Smon r ℚ).one_mem, by simp⟩
  | one => exact ⟨1, 1, (Smon r ℚ).one_mem, by simp⟩
  | add u v _ _ hu hv =>
    rcases hu with ⟨Pu, su, hsu, rfl⟩
    rcases hv with ⟨Pv, sv, hsv, rfl⟩
    refine ⟨Pu * sv + su * Pv, su * sv, (Smon r ℚ).mul_mem hsu hsv, ?_⟩
    have hsu0 : algebraMap (Polynomial ℚ) (RatFunc ℚ) su ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
      exact Smon_ne_zero r ℚ hsu
    have hsv0 : algebraMap (Polynomial ℚ) (RatFunc ℚ) sv ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
      exact Smon_ne_zero r ℚ hsv
    rw [div_add_div _ _ hsu0 hsv0, map_add, map_mul, map_mul, map_mul]
  | neg u _ hu =>
    rcases hu with ⟨Pu, su, hsu, rfl⟩
    exact ⟨-Pu, su, hsu, by rw [map_neg, neg_div]⟩
  | mul u v _ _ hu hv =>
    rcases hu with ⟨Pu, su, hsu, rfl⟩
    rcases hv with ⟨Pv, sv, hsv, rfl⟩
    exact ⟨Pu * Pv, su * sv, (Smon r ℚ).mul_mem hsu hsv, by
      rw [div_mul_div_comm, map_mul, map_mul]⟩
lemma Smon_map_mem (r : RealizationData) (E : Type*) [Field E] [Algebra ℚ E]
    {s : Polynomial ℚ} (hs : s ∈ Smon r ℚ) : s.map (algebraMap ℚ E) ∈ Smon r E := by
  induction hs using Submonoid.closure_induction with
  | mem u hu =>
    rcases hu with ⟨j, rfl⟩
    have : (Fmap r ℚ j).map (algebraMap ℚ E) = Fmap r E j := by simp [Fmap]
    rw [this]
    exact Submonoid.subset_closure ⟨j, rfl⟩
  | one => simp [(Smon r E).one_mem]
  | mul u v _ _ hu hv =>
    rw [Polynomial.map_mul]
    exact (Smon r E).mul_mem hu hv
lemma mem_BE_iff (r : RealizationData) (E : Type*) [Field E] [Algebra ℚ E] (x : RatFunc E) :
    x ∈ subalgebraSpan E (BQ r) ↔
      ∃ P : Polynomial E, ∃ s ∈ Smon r E,
        x = algebraMap (Polynomial E) (RatFunc E) P / algebraMap (Polynomial E) (RatFunc E) s := by
  constructor
  · intro hx
    change x ∈ Submodule.span E (ratFuncMap E '' (BQ r : Set (RatFunc ℚ))) at hx
    induction hx using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨y, hy, rfl⟩
      rcases mem_BQ_exists_div_Smon r hy with ⟨P, s, hs, rfl⟩
      refine ⟨P.map (algebraMap ℚ E), s.map (algebraMap ℚ E), Smon_map_mem r E hs, ?_⟩
      rw [map_div₀, ratFuncMap_algebraMap, ratFuncMap_algebraMap]
    | zero => exact ⟨0, 1, (Smon r E).one_mem, by simp⟩
    | add u v _ _ hu hv =>
      rcases hu with ⟨Pu, su, hsu, rfl⟩
      rcases hv with ⟨Pv, sv, hsv, rfl⟩
      refine ⟨Pu * sv + su * Pv, su * sv, (Smon r E).mul_mem hsu hsv, ?_⟩
      have hsu0 : algebraMap (Polynomial E) (RatFunc E) su ≠ 0 := by
        rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
        exact Smon_ne_zero r E hsu
      have hsv0 : algebraMap (Polynomial E) (RatFunc E) sv ≠ 0 := by
        rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
        exact Smon_ne_zero r E hsv
      rw [div_add_div _ _ hsu0 hsv0, map_add, map_mul, map_mul, map_mul]
    | smul c u _ hu =>
      rcases hu with ⟨Pu, su, hsu, rfl⟩
      refine ⟨Polynomial.C c * Pu, su, hsu, ?_⟩
      rw [Algebra.smul_def, mul_div_assoc', map_mul]
      rfl
  · rintro ⟨P, s, hs, rfl⟩
    rw [div_eq_mul_inv]
    exact (subalgebraSpan E (BQ r)).mul_mem
      (algebraMap_poly_mem_BE r E P) (inv_Smon_mem_BE r E hs)
noncomputable def polyToB (r : RealizationData) (E : Type*) [Field E] [Algebra ℚ E] :
    Polynomial E →ₐ[E] subalgebraSpan E (BQ r) where
  toFun P := ⟨algebraMap (Polynomial E) (RatFunc E) P, algebraMap_poly_mem_BE r E P⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' P Q := Subtype.ext (map_mul _ P Q)
  map_zero' := Subtype.ext (map_zero _)
  map_add' P Q := Subtype.ext (map_add _ P Q)
  commutes' c := Subtype.ext (IsScalarTower.algebraMap_apply E (Polynomial E) (RatFunc E) c).symm
lemma polyToB_injective (r : RealizationData) (E : Type*) [Field E] [Algebra ℚ E] :
    Function.Injective (polyToB r E) := by
  intro P Q hPQ
  have h1 : algebraMap (Polynomial E) (RatFunc E) P = algebraMap (Polynomial E) (RatFunc E) Q :=
    congr_arg Subtype.val hPQ
  exact IsFractionRing.injective (Polynomial E) (RatFunc E) h1
lemma isUnit_polyToB_of_mem_Smon (r : RealizationData) (E : Type*) [Field E] [Algebra ℚ E]
    {s : Polynomial E} (hs : s ∈ Smon r E) : IsUnit (polyToB r E s) := by
  refine isUnit_iff_exists_inv.mpr ⟨⟨(algebraMap (Polynomial E) (RatFunc E) s)⁻¹,
    inv_Smon_mem_BE r E hs⟩, ?_⟩
  apply Subtype.ext
  have hs0 : algebraMap (Polynomial E) (RatFunc E) s ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact Smon_ne_zero r E hs
  exact mul_inv_cancel₀ hs0
lemma ideal_eq_span_polyToB (r : RealizationData) (E : Type*) [Field E] [Algebra ℚ E]
    (I : Ideal (subalgebraSpan E (BQ r))) :
    ∃ g : Polynomial E, I = Ideal.span {polyToB r E g} := by
  let J : Ideal (Polynomial E) := I.comap (polyToB r E).toRingHom
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal J).principal
  refine ⟨g, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨P, s, hs, hxeq⟩ := (mem_BE_iff r E x.1).mp x.2
    have hmul : polyToB r E s * x = polyToB r E P := by
      apply Subtype.ext
      change algebraMap (Polynomial E) (RatFunc E) s * x.1 =
        algebraMap (Polynomial E) (RatFunc E) P
      rw [hxeq]
      have hs0 : algebraMap (Polynomial E) (RatFunc E) s ≠ 0 := by
        rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
        exact Smon_ne_zero r E hs
      exact mul_div_cancel₀ _ hs0
    have hP : P ∈ J := by
      change polyToB r E P ∈ I
      rw [← hmul]
      exact I.mul_mem_left _ hx
    rw [hg, Ideal.mem_span_singleton] at hP
    rcases hP with ⟨U, rfl⟩
    rw [Ideal.mem_span_singleton]
    obtain ⟨us, hus⟩ := isUnit_polyToB_of_mem_Smon r E hs
    refine ⟨polyToB r E U * (us⁻¹ : _), ?_⟩
    have hx' : x = (us⁻¹ : _) * polyToB r E (g * U) := by
      calc x = (us⁻¹ : _) * (polyToB r E s * x) := by
            rw [← mul_assoc, ← hus, Units.inv_mul, one_mul]
        _ = (us⁻¹ : _) * polyToB r E (g * U) := by rw [hmul]
    rw [hx', map_mul]
    ring
  · rw [Ideal.span_singleton_le_iff_mem]
    have hgJ : g ∈ J := by rw [hg]; exact Ideal.subset_span (Set.mem_singleton g)
    exact hgJ
lemma Smon_eval_ne_zero (r : RealizationData) (E : Type*) [Field E] [Algebra ℚ E]
    (γ : E) (hγ : ∀ j, Polynomial.aeval γ (r.F j) ≠ 0)
    {s : Polynomial E} (hs : s ∈ Smon r E) : s.eval γ ≠ 0 := by
  induction hs using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨j, rfl⟩
    have h := hγ j
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at h
    exact h
  | one =>
    rw [Polynomial.eval_one]
    exact one_ne_zero
  | mul x y _ _ hx hy => rw [Polynomial.eval_mul]; exact mul_ne_zero hx hy
noncomputable def evalAtB (r : RealizationData) (E : Type*) [Field E] [Algebra ℚ E]
    (γ : E) (hγ : ∀ j, Polynomial.aeval γ (r.F j) ≠ 0) :
    subalgebraSpan E (BQ r) →ₐ[E] E := by
  have hex : ∀ x : subalgebraSpan E (BQ r), ∃ P : Polynomial E, ∃ s ∈ Smon r E,
      x.1 = algebraMap (Polynomial E) (RatFunc E) P / algebraMap (Polynomial E) (RatFunc E) s :=
    fun x => (mem_BE_iff r E x.1).mp x.2
  have hwd : ∀ {P1 P2 s1 s2 : Polynomial E}, s1 ∈ Smon r E → s2 ∈ Smon r E →
      algebraMap (Polynomial E) (RatFunc E) P1 / algebraMap (Polynomial E) (RatFunc E) s1 =
      algebraMap (Polynomial E) (RatFunc E) P2 / algebraMap (Polynomial E) (RatFunc E) s2 →
      P1.eval γ / s1.eval γ = P2.eval γ / s2.eval γ := by
    intro P1 P2 s1 s2 hs1 hs2 heq
    have hs10 : algebraMap (Polynomial E) (RatFunc E) s1 ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
      exact Smon_ne_zero r E hs1
    have hs20 : algebraMap (Polynomial E) (RatFunc E) s2 ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
      exact Smon_ne_zero r E hs2
    have hmul : algebraMap (Polynomial E) (RatFunc E) (P1 * s2) =
        algebraMap (Polynomial E) (RatFunc E) (P2 * s1) := by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hs10 hs20).mp heq
    have hP : P1 * s2 = P2 * s1 := IsFractionRing.injective _ _ hmul
    have hev := congr_arg (Polynomial.eval γ) hP
    simp only [Polynomial.eval_mul] at hev
    exact (div_eq_div_iff (Smon_eval_ne_zero r E γ hγ hs1)
      (Smon_eval_ne_zero r E γ hγ hs2)).mpr hev
  let f : subalgebraSpan E (BQ r) → E := fun x =>
    (Classical.choose (hex x)).eval γ /
      (Classical.choose (Classical.choose_spec (hex x))).eval γ
  have hf_eq : ∀ (x : subalgebraSpan E (BQ r)) (P : Polynomial E) {s : Polynomial E}
      (hs : s ∈ Smon r E),
      x.1 = algebraMap (Polynomial E) (RatFunc E) P / algebraMap (Polynomial E) (RatFunc E) s →
      f x = P.eval γ / s.eval γ := by
    intro x P s hs hx
    have hspec := Classical.choose_spec (Classical.choose_spec (hex x))
    exact hwd hspec.1 hs (hspec.2.symm.trans hx)
  refine
    { toFun := f
      map_one' := by
        rw [hf_eq 1 1 (Smon r E).one_mem (by rw [map_one, div_one]; rfl),
          Polynomial.eval_one, div_one]
      map_mul' := fun x y => by
        obtain ⟨Px, sx, hsx, hx⟩ := hex x
        obtain ⟨Py, sy, hsy, hy⟩ := hex y
        rw [hf_eq x Px hsx hx, hf_eq y Py hsy hy]
        have hxy : (x * y).1 = algebraMap (Polynomial E) (RatFunc E) (Px * Py) /
            algebraMap (Polynomial E) (RatFunc E) (sx * sy) := by
          change x.1 * y.1 = _
          rw [hx, hy, div_mul_div_comm, map_mul, map_mul]
        rw [hf_eq (x * y) (Px * Py) ((Smon r E).mul_mem hsx hsy) hxy,
          Polynomial.eval_mul, Polynomial.eval_mul, div_mul_div_comm]
      map_zero' := by
        rw [hf_eq 0 0 (Smon r E).one_mem (by rw [map_zero, map_one, zero_div]; rfl),
          Polynomial.eval_zero, Polynomial.eval_one, zero_div]
      map_add' := fun x y => by
        obtain ⟨Px, sx, hsx, hx⟩ := hex x
        obtain ⟨Py, sy, hsy, hy⟩ := hex y
        rw [hf_eq x Px hsx hx, hf_eq y Py hsy hy]
        have hsx0 : algebraMap (Polynomial E) (RatFunc E) sx ≠ 0 := by
          rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
          exact Smon_ne_zero r E hsx
        have hsy0 : algebraMap (Polynomial E) (RatFunc E) sy ≠ 0 := by
          rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
          exact Smon_ne_zero r E hsy
        have hxy : (x + y).1 = algebraMap (Polynomial E) (RatFunc E) (Px * sy + sx * Py) /
            algebraMap (Polynomial E) (RatFunc E) (sx * sy) := by
          change x.1 + y.1 = _
          rw [hx, hy, div_add_div _ _ hsx0 hsy0, map_add, map_mul, map_mul, map_mul]
        rw [hf_eq (x + y) (Px * sy + sx * Py) ((Smon r E).mul_mem hsx hsy) hxy,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
          div_add_div _ _ (Smon_eval_ne_zero r E γ hγ hsx) (Smon_eval_ne_zero r E γ hγ hsy)]
      commutes' := fun c => by
        have hc : (algebraMap E (subalgebraSpan E (BQ r)) c).1 =
            algebraMap (Polynomial E) (RatFunc E) (Polynomial.C c) /
              algebraMap (Polynomial E) (RatFunc E) 1 := by
          change algebraMap E (RatFunc E) c = _
          rw [map_one, div_one]
          exact IsScalarTower.algebraMap_apply E (Polynomial E) (RatFunc E) c
        rw [hf_eq _ (Polynomial.C c) (Smon r E).one_mem hc,
          Polynomial.eval_C, Polynomial.eval_one, div_one]
        rfl }
lemma evalAtB_X (r : RealizationData) (E : Type*) [Field E] [Algebra ℚ E]
    (γ : E) (hγ : ∀ j, Polynomial.aeval γ (r.F j) ≠ 0) :
    evalAtB r E γ hγ (polyToB r E Polynomial.X) = γ := by
  unfold evalAtB
  dsimp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  set hex := (mem_BE_iff r E (polyToB r E Polynomial.X).1).mp (polyToB r E Polynomial.X).2
  set P := Classical.choose hex
  set s := Classical.choose (Classical.choose_spec hex)
  have hspec : s ∈ Smon r E ∧
      (polyToB r E Polynomial.X).1 =
        algebraMap (Polynomial E) (RatFunc E) P / algebraMap (Polynomial E) (RatFunc E) s :=
    Classical.choose_spec (Classical.choose_spec hex)
  have hs0 : algebraMap (Polynomial E) (RatFunc E) s ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact Smon_ne_zero r E hspec.1
  have hP : P = Polynomial.X * s := by
    apply IsFractionRing.injective (Polynomial E) (RatFunc E)
    rw [map_mul]
    have hXeq : algebraMap (Polynomial E) (RatFunc E) P / algebraMap (Polynomial E) (RatFunc E) s =
        algebraMap (Polynomial E) (RatFunc E) Polynomial.X := hspec.2.symm
    exact (div_eq_iff hs0).mp hXeq
  change P.eval γ / s.eval γ = γ
  rw [hP, Polynomial.eval_mul, Polynomial.eval_X,
    mul_div_cancel_right₀ _ (Smon_eval_ne_zero r E γ hγ hspec.1)]
lemma evalAtB_polyToB (r : RealizationData) (E : Type*) [Field E] [Algebra ℚ E]
    (γ : E) (hγ : ∀ j, Polynomial.aeval γ (r.F j) ≠ 0) (Q : Polynomial E) :
    evalAtB r E γ hγ (polyToB r E Q) = Q.eval γ := by
  induction Q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, map_add, Polynomial.eval_add, ihp, ihq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      evalAtB_X]
    congr 1
    have hC : polyToB r E (Polynomial.C c) = algebraMap E (subalgebraSpan E (BQ r)) c := by
      apply Subtype.ext
      exact (IsScalarTower.algebraMap_apply E (Polynomial E) (RatFunc E) c).symm
    rw [hC, AlgHom.commutes]
    rfl
lemma evalAtB_div (r : RealizationData) (E : Type*) [Field E] [Algebra ℚ E]
    (γ : E) (hγ : ∀ j, Polynomial.aeval γ (r.F j) ≠ 0)
    (x : subalgebraSpan E (BQ r)) (P : Polynomial E) {s : Polynomial E} (hs : s ∈ Smon r E)
    (hx : x.1 = algebraMap (Polynomial E) (RatFunc E) P / algebraMap (Polynomial E) (RatFunc E) s) :
    evalAtB r E γ hγ x = P.eval γ / s.eval γ := by
  have hmul : polyToB r E s * x = polyToB r E P := by
    apply Subtype.ext
    change algebraMap (Polynomial E) (RatFunc E) s * x.1 =
      algebraMap (Polynomial E) (RatFunc E) P
    rw [hx]
    have hs0 : algebraMap (Polynomial E) (RatFunc E) s ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
      exact Smon_ne_zero r E hs
    exact mul_div_cancel₀ _ hs0
  have hev := congr_arg (evalAtB r E γ hγ) hmul
  rw [map_mul, evalAtB_polyToB, evalAtB_polyToB] at hev
  exact (eq_div_iff_mul_eq (Smon_eval_ne_zero r E γ hγ hs)).mpr (by rw [mul_comm, hev])
lemma ker_evalAtB (r : RealizationData) (E : Type*) [Field E] [Algebra ℚ E]
    (γ : E) (hγ : ∀ j, Polynomial.aeval γ (r.F j) ≠ 0) :
    RingHom.ker (evalAtB r E γ hγ).toRingHom =
      Ideal.span {polyToB r E (Polynomial.X - Polynomial.C γ)} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨P, s, hs, hxeq⟩ := (mem_BE_iff r E x.1).mp x.2
    have hev : P.eval γ / s.eval γ = 0 := by
      rw [← evalAtB_div r E γ hγ x P hs hxeq]
      exact hx
    have hP0 : P.eval γ = 0 := (div_eq_zero_iff.mp hev).resolve_right
      (Smon_eval_ne_zero r E γ hγ hs)
    have hdvd : Polynomial.X - Polynomial.C γ ∣ P := Polynomial.dvd_iff_isRoot.mpr hP0
    rcases hdvd with ⟨U, rfl⟩
    rw [Ideal.mem_span_singleton]
    obtain ⟨us, hus⟩ := isUnit_polyToB_of_mem_Smon r E hs
    refine ⟨polyToB r E U * (us⁻¹ : _), ?_⟩
    have hmul : polyToB r E s * x = polyToB r E ((Polynomial.X - Polynomial.C γ) * U) := by
      apply Subtype.ext
      change algebraMap (Polynomial E) (RatFunc E) s * x.1 = _
      rw [hxeq]
      have hs0 : algebraMap (Polynomial E) (RatFunc E) s ≠ 0 := by
        rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
        exact Smon_ne_zero r E hs
      exact mul_div_cancel₀ _ hs0
    have hx' : x = (us⁻¹ : _) * polyToB r E ((Polynomial.X - Polynomial.C γ) * U) := by
      calc x = (us⁻¹ : _) * (polyToB r E s * x) := by
            rw [← mul_assoc, ← hus, Units.inv_mul, one_mul]
        _ = (us⁻¹ : _) * polyToB r E ((Polynomial.X - Polynomial.C γ) * U) := by rw [hmul]
    rw [hx', map_mul]
    ring
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change evalAtB r E γ hγ (polyToB r E (Polynomial.X - Polynomial.C γ)) = 0
    rw [evalAtB_polyToB]
    simp
lemma isCoprime_F_pow_Hpoly (r : RealizationData) (i : ℕ) (wp : WParam i) :
    IsCoprime (r.F i ^ wp.a) (Hpoly r.F r.K i wp) := by
  apply IsCoprime.pow_left
  unfold Hpoly
  apply IsCoprime.prod_right
  intro h _
  apply IsCoprime.pow_right
  have hndvd : ¬ (r.F i ∣ r.F h.1) := by
    intro hdvd
    have hdeg : (r.F i).natDegree ≤ (r.F h.1).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd (r.F_monic h.1).ne_zero
    have hlt : (r.F h.1).natDegree < (r.F i).natDegree := r.F_deg_strictMono h.2
    omega
  exact (r.F_irred i).coprime_iff_not_dvd.mpr hndvd
lemma BQ_le_adjoin_X (r : RealizationData) (T : Subring r.D)
    (hseq_inf : ∀ I : ℕ, ∃ i ≥ I, ∃ wp : WParam i, wFunc r.F r.K i wp ∈ Tval r T) :
    BQ r ≤ Algebra.adjoin ℚ ((TQ r T : Set (RatFunc ℚ)) ∪ {RatFunc.X}) := by
  set A := Algebra.adjoin ℚ ((TQ r T : Set (RatFunc ℚ)) ∪ {RatFunc.X})
  have hTQ_le : (TQ r T : Set (RatFunc ℚ)) ⊆ (A : Set (RatFunc ℚ)) :=
    Set.Subset.trans Set.subset_union_left Algebra.subset_adjoin
  have hX_mem : (RatFunc.X : RatFunc ℚ) ∈ A :=
    Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_singleton _))
  have hpoly_mem : ∀ P : Polynomial ℚ, algebraMap (Polynomial ℚ) (RatFunc ℚ) P ∈ A := by
    intro P
    rw [Polynomial.as_sum_range_C_mul_X_pow P, map_sum]
    refine A.sum_mem fun n _ => ?_
    rw [map_mul, map_pow]
    refine A.mul_mem ?_ (A.pow_mem hX_mem n)
    have hC : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C (P.coeff n)) =
        algebraMap ℚ (RatFunc ℚ) (P.coeff n) :=
      (IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) (RatFunc ℚ) (P.coeff n)).symm
    rw [hC]
    exact A.algebraMap_mem _
  intro x hx
  change x ∈ Bring r.F at hx
  induction hx using Subring.closure_induction with
  | mem u hu =>
    rcases hu with ⟨P, rfl⟩ | ⟨h, rfl⟩
    · exact hpoly_mem P
    · dsimp only
      obtain ⟨i, hi, wp, hwT⟩ := hseq_inf (h + 1)
      have hwTQ : wFunc r.F r.K i wp ∈ TQ r T := Tval_le_TQ r T hwT
      have hwA : wFunc r.F r.K i wp ∈ A := hTQ_le hwTQ
      obtain ⟨U, V, hUV⟩ := isCoprime_F_pow_Hpoly r i wp
      have hQne : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Hpoly r.F r.K i wp) ≠ 0 := by
        rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
        unfold Hpoly
        exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (r.F_monic j.1).ne_zero
      have hinvQ : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (Hpoly r.F r.K i wp))⁻¹ =
          algebraMap (Polynomial ℚ) (RatFunc ℚ) U * wFunc r.F r.K i wp +
            algebraMap (Polynomial ℚ) (RatFunc ℚ) V := by
        rw [wFunc_eq_div_Hpoly r i wp]
        apply mul_right_cancel₀ hQne
        rw [inv_mul_cancel₀ hQne, add_mul, mul_assoc, div_mul_cancel₀ _ hQne,
          ← map_mul, ← map_mul, ← map_add, hUV, map_one]
      have hinvQ_A : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (Hpoly r.F r.K i wp))⁻¹ ∈ A := by
        rw [hinvQ]
        exact A.add_mem (A.mul_mem (hpoly_mem U) hwA) (hpoly_mem V)
      have hhlt : h < i := by omega
      let h' : Fin i := ⟨h, hhlt⟩
      have hexp : 1 ≤ ((wp.a : ℤ) * (r.K i : ℤ) - uExponents r.K i wp.k h').toNat := by
        have hpos := r.H_exp_pos i wp h'
        omega
      have hdvd : r.F h ∣ Hpoly r.F r.K i wp := by
        refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ h'))
        exact dvd_pow_self (r.F h) (by omega)
      rcases hdvd with ⟨R, hR⟩
      have hinvFh : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (r.F h))⁻¹ =
          algebraMap (Polynomial ℚ) (RatFunc ℚ) R *
            (algebraMap (Polynomial ℚ) (RatFunc ℚ) (Hpoly r.F r.K i wp))⁻¹ := by
        have hRne : algebraMap (Polynomial ℚ) (RatFunc ℚ) R ≠ 0 := by
          intro h0
          have : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Hpoly r.F r.K i wp) = 0 := by
            rw [hR, map_mul, h0, mul_zero]
          exact hQne this
        rw [hR, map_mul, mul_inv, mul_left_comm, mul_inv_cancel₀ hRne, mul_one]
      rw [hinvFh]
      exact A.mul_mem (hpoly_mem R) hinvQ_A
  | zero => exact A.zero_mem
  | one => exact A.one_mem
  | add u v _ _ hu hv => exact A.add_mem hu hv
  | neg u _ hu => exact A.neg_mem hu
  | mul u v _ _ hu hv => exact A.mul_mem hu hv
lemma sq_dvd_of_eval_and_deriv_eq_zero {E : Type*} [Field E]
    (f : Polynomial E) (γ : E) (h0 : f.eval γ = 0) (h1 : f.derivative.eval γ = 0) :
    (Polynomial.X - Polynomial.C γ) ^ 2 ∣ f := by
  have hd1 : Polynomial.X - Polynomial.C γ ∣ f := Polynomial.dvd_iff_isRoot.mpr h0
  rcases hd1 with ⟨g, rfl⟩
  have hderiv : ((Polynomial.X - Polynomial.C γ) * g).derivative.eval γ = g.eval γ := by
    simp [Polynomial.derivative_mul]
  rw [hderiv] at h1
  have hd2 : Polynomial.X - Polynomial.C γ ∣ g := Polynomial.dvd_iff_isRoot.mpr h1
  rcases hd2 with ⟨q, rfl⟩
  exact ⟨q, by ring⟩
lemma not_sq_dvd_of_deriv_ne_zero {E : Type*} [Field E]
    (f : Polynomial E) (γ : E) (h1 : f.derivative.eval γ ≠ 0) :
    ¬ ((Polynomial.X - Polynomial.C γ) ^ 2 ∣ f) := by
  rintro ⟨q, rfl⟩
  apply h1
  simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
lemma isUnit_multiset_prod {M : Type*} [CommMonoid M] {s : Multiset M}
    (hs : ∀ x ∈ s, IsUnit x) : IsUnit s.prod := by
  induction s using Multiset.induction_on with
  | empty => exact isUnit_one
  | cons a t ih =>
    rw [Multiset.prod_cons]
    exact (hs a (Multiset.mem_cons_self a t)).mul
      (ih fun x hx => hs x (Multiset.mem_cons_of_mem hx))
lemma max_ideal_Bk (r : RealizationData)
    (M : Ideal (subalgebraSpan (AlgebraicClosure ℚ) (BQ r))) (hM : M.IsMaximal) :
    ∃ (lam : AlgebraicClosure ℚ) (hlam : ∀ j, Polynomial.aeval lam (r.F j) ≠ 0),
      M = RingHom.ker (evalAtB r (AlgebraicClosure ℚ) lam hlam).toRingHom := by
  let k := AlgebraicClosure ℚ
  let XBk : subalgebraSpan k (BQ r) := polyToB r k Polynomial.X
  obtain ⟨g, hg⟩ := ideal_eq_span_polyToB r k M
  have hg0 : g ≠ 0 := by
    intro h0
    have hMbot : M = ⊥ := by rw [hg, h0, map_zero, Ideal.span_singleton_eq_bot]
    have hX_not_unit : ¬ IsUnit XBk := by
      intro hu
      have h0ret : ∀ j, Polynomial.aeval (0 : k) (r.F j) ≠ 0 := by
        intro j
        rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero,
          Polynomial.coeff_zero_eq_eval_zero]
        exact map_ne_zero_of_mem_nonZeroDivisors _ (algebraMap ℚ k).injective
          (mem_nonZeroDivisors_of_ne_zero (r.F_eval_zero_ne j))
      have h1 : IsUnit (evalAtB r k 0 h0ret XBk) := hu.map (evalAtB r k 0 h0ret).toRingHom
      have h2 : evalAtB r k 0 h0ret XBk = 0 := by
        change evalAtB r k 0 h0ret (polyToB r k Polynomial.X) = 0
        rw [evalAtB_polyToB, Polynomial.eval_X]
      rw [h2] at h1
      exact not_isUnit_zero h1
    have hXne : XBk ≠ 0 := by
      intro h0
      have : (Polynomial.X : Polynomial k) = 0 := polyToB_injective r k (by simpa [XBk] using h0)
      exact Polynomial.X_ne_zero this
    have hI : Ideal.span {XBk} ≠ ⊤ := by
      rw [ne_eq, Ideal.span_singleton_eq_top]
      exact hX_not_unit
    have hlt : M < Ideal.span {XBk} := by
      rw [hMbot, bot_lt_iff_ne_bot, ne_eq, Ideal.span_singleton_eq_bot]
      exact hXne
    exact (ne_of_lt hlt) (hM.eq_of_le hI hlt.le)
  have hsplit : g.Splits := IsAlgClosed.splits g
  have hnot_all_bad : ∃ lam ∈ g.roots, ∀ j, Polynomial.aeval lam (r.F j) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hgu : IsUnit (polyToB r k g) := by
      rw [hsplit.eq_prod_roots, map_mul]
      refine IsUnit.mul ?_ ?_
      · have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
        have hCu : IsUnit (Polynomial.C g.leadingCoeff : Polynomial k) :=
          (isUnit_iff_ne_zero.mpr hlc).map Polynomial.C
        exact hCu.map (polyToB r k).toRingHom
      · rw [map_multiset_prod]
        refine isUnit_multiset_prod fun y hy => ?_
        rw [Multiset.mem_map] at hy
        rcases hy with ⟨p, hp, rfl⟩
        rw [Multiset.mem_map] at hp
        rcases hp with ⟨lam, hlam, rfl⟩
        obtain ⟨j, hj⟩ := hall lam hlam
        have hdvd : Polynomial.X - Polynomial.C lam ∣ Fmap r k j := by
          rw [Polynomial.dvd_iff_isRoot]
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hj
          exact hj
        rcases hdvd with ⟨U, hU⟩
        have hFu : IsUnit (polyToB r k (Fmap r k j)) :=
          isUnit_polyToB_of_mem_Smon r k (Submonoid.subset_closure ⟨j, rfl⟩)
        rw [hU, map_mul] at hFu
        exact isUnit_of_mul_isUnit_left hFu
    have htop : M = ⊤ := by rw [hg, Ideal.span_singleton_eq_top]; exact hgu
    exact hM.ne_top htop
  obtain ⟨lam, hlam_root, hlam_ret⟩ := hnot_all_bad
  refine ⟨lam, hlam_ret, ?_⟩
  have hdvd : Polynomial.X - Polynomial.C lam ∣ g :=
    Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hg0).mp hlam_root)
  have hM_le : M ≤ RingHom.ker (evalAtB r k lam hlam_ret).toRingHom := by
    rw [hg, ker_evalAtB r k lam hlam_ret, Ideal.span_singleton_le_span_singleton]
    rcases hdvd with ⟨U, rfl⟩
    exact ⟨polyToB r k U, map_mul _ _ _⟩
  have hker_ne_top : RingHom.ker (evalAtB r k lam hlam_ret).toRingHom ≠ ⊤ := by
    rw [ne_eq, Ideal.eq_top_iff_one, RingHom.mem_ker, map_one]
    exact one_ne_zero
  exact hM.eq_of_le hker_ne_top hM_le
lemma Bk_finite_over_Tk (r : RealizationData) (T : Subring r.D)
    (hseq_inf : ∀ I : ℕ, ∃ i ≥ I, ∃ wp : WParam i, wFunc r.F r.K i wp ∈ Tval r T) :
    let incl := Subalgebra.inclusion (subalgebraSpan_mono (AlgebraicClosure ℚ) (TQ_le_BQ r T))
    let _ : Algebra (subalgebraSpan (AlgebraicClosure ℚ) (TQ r T))
        (subalgebraSpan (AlgebraicClosure ℚ) (BQ r)) := incl.toRingHom.toAlgebra
    Module.Finite (subalgebraSpan (AlgebraicClosure ℚ) (TQ r T))
      (subalgebraSpan (AlgebraicClosure ℚ) (BQ r)) := by
  intro incl instAlg
  let k := AlgebraicClosure ℚ
  let Tk := subalgebraSpan k (TQ r T)
  let Bk := subalgebraSpan k (BQ r)
  obtain ⟨i0, _, wp0, hw0T⟩ := hseq_inf 0
  have hw0TQ : wFunc r.F r.K i0 wp0 ∈ TQ r T := Tval_le_TQ r T hw0T
  let P0 : Polynomial ℚ := r.F i0 ^ wp0.a
  let Q0 : Polynomial ℚ := Hpoly r.F r.K i0 wp0
  have hP0_monic : P0.Monic := (r.F_monic i0).pow wp0.a
  have hdeg_lt : Q0.natDegree < P0.natDegree := by
    have hPd : P0.natDegree = wp0.a * (r.F i0).natDegree :=
      (r.F_monic i0).natDegree_pow wp0.a
    rw [hPd]
    exact r.H_deg_lt i0 wp0
  let XBk : Bk := polyToB r k Polynomial.X
  let w0k : Tk := ⟨ratFuncMap k (wFunc r.F r.K i0 wp0), ratFuncMap_mem_subalgebraSpan k hw0TQ⟩
  let qToTk : ℚ →+* Tk := (algebraMap k Tk).comp (algebraMap ℚ k)
  let G : Polynomial Tk := P0.map qToTk - Polynomial.C w0k * Q0.map qToTk
  have hP0_map_monic : (P0.map qToTk).Monic := hP0_monic.map qToTk
  have hdeg_lt_G : (Polynomial.C w0k * Q0.map qToTk).degree < (P0.map qToTk).degree := by
    have hdeg1 : (P0.map qToTk).degree = (P0.natDegree : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hP0_map_monic.ne_zero, hP0_monic.natDegree_map qToTk]
    rw [hdeg1]
    have h1 : (Polynomial.C w0k * Q0.map qToTk).degree ≤ (Q0.map qToTk).degree := by
      by_cases hw : w0k = 0
      · rw [hw, map_zero, zero_mul, Polynomial.degree_zero]; exact bot_le
      · calc (Polynomial.C w0k * Q0.map qToTk).degree
            ≤ (Polynomial.C w0k).degree + (Q0.map qToTk).degree := Polynomial.degree_mul_le _ _
          _ = 0 + (Q0.map qToTk).degree := by rw [Polynomial.degree_C hw]
          _ = (Q0.map qToTk).degree := zero_add _
    have h2 : (Q0.map qToTk).degree ≤ (Q0.natDegree : WithBot ℕ) :=
      le_trans Polynomial.degree_le_natDegree (WithBot.coe_le_coe.mpr Polynomial.natDegree_map_le)
    exact lt_of_le_of_lt (le_trans h1 h2) (WithBot.coe_lt_coe.mpr hdeg_lt)
  have hG_monic : G.Monic := hP0_map_monic.sub_of_left hdeg_lt_G
  have hG_eval : @Polynomial.aeval Tk Bk _ _ instAlg XBk G = 0 := by
    let ev : Polynomial Tk →+* Bk := Polynomial.eval₂RingHom incl.toRingHom XBk
    change ev G = 0
    apply Subtype.ext
    have hmap_eval : ∀ P : Polynomial ℚ,
        (ev (P.map qToTk)).1 =
          algebraMap (Polynomial k) (RatFunc k) (P.map (algebraMap ℚ k)) := by
      intro P
      induction P using Polynomial.induction_on' with
      | add p q ihp ihq =>
        rw [Polynomial.map_add, map_add, Polynomial.map_add, map_add]
        change (ev (p.map qToTk)).1 + (ev (q.map qToTk)).1 = _
        rw [ihp, ihq]
      | monomial n c =>
        rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
          Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        have hevC : ev (Polynomial.C (qToTk c)) = incl (qToTk c) := Polynomial.eval₂_C _ _
        have hevX : ev Polynomial.X = XBk := Polynomial.eval₂_X _ _
        rw [hevC, hevX]
        change algebraMap k (RatFunc k) (algebraMap ℚ k c) * (RatFunc.X : RatFunc k) ^ n =
          algebraMap (Polynomial k) (RatFunc k) (Polynomial.C (algebraMap ℚ k c)) *
            (algebraMap (Polynomial k) (RatFunc k) Polynomial.X) ^ n
        rw [IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k)]
        rfl
    have hevG : ev G = ev (P0.map qToTk) - incl w0k * ev (Q0.map qToTk) := by
      change ev (P0.map qToTk - Polynomial.C w0k * Q0.map qToTk) = _
      rw [map_sub, map_mul]
      have hC : ev (Polynomial.C w0k) = incl w0k := Polynomial.eval₂_C _ _
      rw [hC]
    rw [hevG]
    change (ev (P0.map qToTk)).1 - (incl w0k).1 * (ev (Q0.map qToTk)).1 = 0
    rw [hmap_eval P0, hmap_eval Q0]
    have hw_val : (incl w0k).1 =
        algebraMap (Polynomial k) (RatFunc k) (P0.map (algebraMap ℚ k)) /
          algebraMap (Polynomial k) (RatFunc k) (Q0.map (algebraMap ℚ k)) := by
      change ratFuncMap k (wFunc r.F r.K i0 wp0) = _
      rw [wFunc_eq_div_Hpoly r i0 wp0, map_div₀, ratFuncMap_algebraMap, ratFuncMap_algebraMap]
    rw [hw_val]
    have hQ0ne : algebraMap (Polynomial k) (RatFunc k) (Q0.map (algebraMap ℚ k)) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
      intro h0
      have hQ0z : Q0 = 0 := Polynomial.map_injective (algebraMap ℚ k) (algebraMap ℚ k).injective
        (by simpa using h0)
      have hQ0nz : Q0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
        pow_ne_zero _ (r.F_monic j.1).ne_zero
      exact hQ0nz hQ0z
    rw [div_mul_cancel₀ _ hQ0ne, sub_self]
  have hgen : ∀ b : Bk, b ∈ @Algebra.adjoin Tk Bk _ _ instAlg {XBk} := by
    let Adj : Subalgebra Tk Bk := @Algebra.adjoin Tk Bk _ _ instAlg {XBk}
    have hX_Adj : XBk ∈ Adj := Algebra.subset_adjoin (Set.mem_singleton XBk)
    have hincl_Adj : ∀ a : Tk, incl a ∈ Adj := fun a => Adj.algebraMap_mem a
    have hBQ_adjoin := BQ_le_adjoin_X r T hseq_inf
    have hAleB : Algebra.adjoin ℚ ((TQ r T : Set (RatFunc ℚ)) ∪ {RatFunc.X}) ≤ BQ r := by
      rw [Algebra.adjoin_le_iff]
      intro z hz
      rcases hz with hz | hz
      · exact TQ_le_BQ r T hz
      · rw [Set.mem_singleton_iff] at hz; subst hz
        exact Subring.subset_closure (Or.inl ⟨Polynomial.X, rfl⟩)
    have hrat_mem : ∀ y (hy : y ∈ BQ r),
        (⟨ratFuncMap k y, ratFuncMap_mem_subalgebraSpan k hy⟩ : Bk) ∈ Adj := by
      intro y hy
      have hyA := hBQ_adjoin hy
      induction hyA using Algebra.adjoin_induction with
      | mem u hu =>
        rcases hu with huTQ | huX
        · exact hincl_Adj ⟨ratFuncMap k u, ratFuncMap_mem_subalgebraSpan k huTQ⟩
        · rw [Set.mem_singleton_iff] at huX
          subst huX
          have hEq : (⟨ratFuncMap k RatFunc.X, ratFuncMap_mem_subalgebraSpan k hy⟩ : Bk) = XBk :=
            Subtype.ext (ratFuncMap_X k)
          rw [hEq]
          exact hX_Adj
      | algebraMap q =>
        have hEq : (⟨ratFuncMap k (algebraMap ℚ (RatFunc ℚ) q),
            ratFuncMap_mem_subalgebraSpan k hy⟩ : Bk) =
            incl (algebraMap k Tk (algebraMap ℚ k q)) :=
          Subtype.ext (ratFuncMap_algebraMap_coeff k q)
        rw [hEq]
        exact hincl_Adj _
      | add u v hu hv ihu ihv =>
        have huB : u ∈ BQ r := hAleB hu
        have hvB : v ∈ BQ r := hAleB hv
        have hEq : (⟨ratFuncMap k (u + v), ratFuncMap_mem_subalgebraSpan k hy⟩ : Bk) =
            ⟨ratFuncMap k u, ratFuncMap_mem_subalgebraSpan k huB⟩ +
              ⟨ratFuncMap k v, ratFuncMap_mem_subalgebraSpan k hvB⟩ :=
          Subtype.ext (map_add _ u v)
        rw [hEq]
        exact Adj.add_mem (ihu huB) (ihv hvB)
      | mul u v hu hv ihu ihv =>
        have huB : u ∈ BQ r := hAleB hu
        have hvB : v ∈ BQ r := hAleB hv
        have hEq : (⟨ratFuncMap k (u * v), ratFuncMap_mem_subalgebraSpan k hy⟩ : Bk) =
            ⟨ratFuncMap k u, ratFuncMap_mem_subalgebraSpan k huB⟩ *
              ⟨ratFuncMap k v, ratFuncMap_mem_subalgebraSpan k hvB⟩ :=
          Subtype.ext (map_mul _ u v)
        rw [hEq]
        exact Adj.mul_mem (ihu huB) (ihv hvB)
    rintro ⟨u, hu⟩
    change u ∈ Submodule.span k (ratFuncMap k '' (BQ r : Set (RatFunc ℚ))) at hu
    induction hu using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨y, hy, rfl⟩
      exact hrat_mem y hy
    | zero => exact Adj.zero_mem
    | add v1 v2 hv1 hv2 ih1 ih2 =>
      exact Adj.add_mem ih1 ih2
    | smul c v hv ih =>
      have hEq : (⟨c • v, Submodule.smul_mem _ c hv⟩ : Bk) =
          incl (algebraMap k Tk c) * (⟨v, hv⟩ : Bk) := by
        apply Subtype.ext
        change c • v = algebraMap k (RatFunc k) c * v
        exact Algebra.smul_def c v
      rw [hEq]
      exact Adj.mul_mem (hincl_Adj _) ih
  exact @module_finite_of_monic_eq Tk Bk _ _ instAlg XBk G hG_monic hG_eval hgen
lemma fibre_surj_Bk (r : RealizationData) (T : Subring r.D)
    (hseq_inf : ∀ I : ℕ, ∃ i ≥ I, ∃ wp : WParam i, wFunc r.F r.K i wp ∈ Tval r T)
    (m : Ideal (subalgebraSpan (AlgebraicClosure ℚ) (TQ r T))) (hm : m.IsMaximal) :
    let incl := Subalgebra.inclusion (subalgebraSpan_mono (AlgebraicClosure ℚ) (TQ_le_BQ r T))
    ∀ b : subalgebraSpan (AlgebraicClosure ℚ) (BQ r),
      ∃ t : subalgebraSpan (AlgebraicClosure ℚ) (TQ r T),
        b - incl t ∈ Ideal.map incl.toRingHom m := by
  intro incl
  let k := AlgebraicClosure ℚ
  let Tk := subalgebraSpan k (TQ r T)
  let Bk := subalgebraSpan k (BQ r)
  have hle : Tk ≤ Bk := subalgebraSpan_mono k (TQ_le_BQ r T)
  let _ : Algebra Tk Bk := incl.toRingHom.toAlgebra
  have hfin : Module.Finite Tk Bk := Bk_finite_over_Tk r T hseq_inf
  have hint : Algebra.IsIntegral Tk Bk := Algebra.IsIntegral.of_finite Tk Bk
  have hker_le : RingHom.ker (algebraMap Tk Bk) ≤ m := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    have h0 : x = 0 := Subalgebra.inclusion_injective hle (hx.trans (map_zero _).symm)
    rw [h0]
    exact m.zero_mem
  obtain ⟨M, hM, hMcomap⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m hker_le
  obtain ⟨lam, hlam, hMeq⟩ := max_ideal_Bk r M hM
  let mBk : Ideal Bk := Ideal.map incl.toRingHom m
  have hmBk_le : mBk ≤ M := by
    rw [Ideal.map_le_iff_le_comap]
    exact hMcomap.ge
  obtain ⟨Nd, hNd⟩ := r.deriv_retained lam hlam
  obtain ⟨id, hid, wpd, hwdT⟩ := hseq_inf Nd
  have hwdTQ : wFunc r.F r.K id wpd ∈ TQ r T := Tval_le_TQ r T hwdT
  let wdTk : Tk := ⟨ratFuncMap k (wFunc r.F r.K id wpd), ratFuncMap_mem_subalgebraSpan k hwdTQ⟩
  let Pd : Polynomial k := (r.F id ^ wpd.a).map (algebraMap ℚ k)
  let Qd : Polynomial k := (Hpoly r.F r.K id wpd).map (algebraMap ℚ k)
  have hQd_Smon : Qd ∈ Smon r k := by
    unfold Qd Hpoly
    rw [Polynomial.map_prod]
    refine (Smon r k).prod_mem fun j _ => ?_
    rw [Polynomial.map_pow]
    exact (Smon r k).pow_mem (Submonoid.subset_closure ⟨j.1, rfl⟩) _
  have hwd_div : (incl wdTk).1 =
      algebraMap (Polynomial k) (RatFunc k) Pd / algebraMap (Polynomial k) (RatFunc k) Qd := by
    change ratFuncMap k (wFunc r.F r.K id wpd) = _
    rw [wFunc_eq_div_Hpoly r id wpd, map_div₀, ratFuncMap_algebraMap, ratFuncMap_algebraMap]
  let cd : k := evalAtB r k lam hlam (incl wdTk)
  have hcd_eq : cd = Pd.eval lam / Qd.eval lam :=
    evalAtB_div r k lam hlam (incl wdTk) Pd hQd_Smon hwd_div
  have hwd_sub_m : wdTk - algebraMap k Tk cd ∈ m := by
    rw [← hMcomap, Ideal.mem_comap, hMeq, RingHom.mem_ker]
    change evalAtB r k lam hlam (incl (wdTk - algebraMap k Tk cd)) = 0
    rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes]
    simp [cd]
  have hwd_sub_mBk : incl (wdTk - algebraMap k Tk cd) ∈ mBk :=
    Ideal.mem_map_of_mem _ hwd_sub_m
  let Rd : Polynomial k := Pd - Polynomial.C cd * Qd
  have hRd_deriv : Rd.derivative.eval lam ≠ 0 := by
    have hQd0 : Qd.eval lam ≠ 0 := Smon_eval_ne_zero r k lam hlam hQd_Smon
    have hdn : polyDerivNum lam Pd Qd ≠ 0 := hNd id hid wpd
    have hcalc : Rd.derivative.eval lam * Qd.eval lam = polyDerivNum lam Pd Qd := by
      simp only [Rd, polyDerivNum, Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_C, zero_mul, zero_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, hcd_eq]
      field_simp [hQd0]
    intro h0
    rw [h0, zero_mul] at hcalc
    exact hdn hcalc.symm
  have hRd_ne_zero : Rd ≠ 0 := by
    intro h0
    rw [h0, Polynomial.derivative_zero, Polynomial.eval_zero] at hRd_deriv
    exact hRd_deriv rfl
  have hRd_in_mBk : polyToB r k Rd ∈ mBk := by
    have hEq : polyToB r k Rd = polyToB r k Qd * incl (wdTk - algebraMap k Tk cd) := by
      apply Subtype.ext
      change algebraMap (Polynomial k) (RatFunc k) Rd =
        algebraMap (Polynomial k) (RatFunc k) Qd *
          ((incl wdTk).1 - algebraMap k (RatFunc k) cd)
      rw [hwd_div, mul_sub]
      have hQd0 : algebraMap (Polynomial k) (RatFunc k) Qd ≠ 0 := by
        rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
        exact Smon_ne_zero r k hQd_Smon
      rw [mul_div_cancel₀ _ hQd0]
      simp only [Rd, map_sub, map_mul]
      rw [IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k), mul_comm]
      rfl
    rw [hEq]
    exact mBk.mul_mem_left _ hwd_sub_mBk
  obtain ⟨g, hg⟩ := ideal_eq_span_polyToB r k mBk
  have hg0 : g ≠ 0 := by
    intro h0
    rw [hg, h0, map_zero, Ideal.mem_span_singleton] at hRd_in_mBk
    rcases hRd_in_mBk with ⟨q, hq⟩
    rw [zero_mul] at hq
    exact hRd_ne_zero (polyToB_injective r k (hq.trans (map_zero _).symm))
  have hroot_eq : ∀ mu ∈ g.roots, (∀ j, Polynomial.aeval mu (r.F j) ≠ 0) → mu = lam := by
    intro mu hmu_root hmu_ret
    by_contra hne
    obtain ⟨Ns, hNs⟩ := r.sep_retained lam mu hlam hmu_ret (Ne.symm hne)
    obtain ⟨is, his, wps, hwsT⟩ := hseq_inf Ns
    have hwsTQ : wFunc r.F r.K is wps ∈ TQ r T := Tval_le_TQ r T hwsT
    let wsTk : Tk := ⟨ratFuncMap k (wFunc r.F r.K is wps), ratFuncMap_mem_subalgebraSpan k hwsTQ⟩
    let Ps : Polynomial k := (r.F is ^ wps.a).map (algebraMap ℚ k)
    let Qs : Polynomial k := (Hpoly r.F r.K is wps).map (algebraMap ℚ k)
    have hQs_Smon : Qs ∈ Smon r k := by
      unfold Qs Hpoly
      rw [Polynomial.map_prod]
      refine (Smon r k).prod_mem fun j _ => ?_
      rw [Polynomial.map_pow]
      exact (Smon r k).pow_mem (Submonoid.subset_closure ⟨j.1, rfl⟩) _
    have hws_div : (incl wsTk).1 =
        algebraMap (Polynomial k) (RatFunc k) Ps / algebraMap (Polynomial k) (RatFunc k) Qs := by
      change ratFuncMap k (wFunc r.F r.K is wps) = _
      rw [wFunc_eq_div_Hpoly r is wps, map_div₀, ratFuncMap_algebraMap, ratFuncMap_algebraMap]
    let cs : k := evalAtB r k lam hlam (incl wsTk)
    have hws_sub_mBk : incl (wsTk - algebraMap k Tk cs) ∈ mBk := by
      apply Ideal.mem_map_of_mem
      rw [← hMcomap, Ideal.mem_comap, hMeq, RingHom.mem_ker]
      change evalAtB r k lam hlam (incl (wsTk - algebraMap k Tk cs)) = 0
      rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes]
      simp [cs]
    have hmBk_le_mu : mBk ≤ RingHom.ker (evalAtB r k mu hmu_ret).toRingHom := by
      rw [hg, ker_evalAtB r k mu hmu_ret, Ideal.span_singleton_le_span_singleton]
      have hdvd : Polynomial.X - Polynomial.C mu ∣ g :=
        Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hg0).mp hmu_root)
      rcases hdvd with ⟨U, rfl⟩
      exact ⟨polyToB r k U, map_mul _ _ _⟩
    have hev_mu : evalAtB r k mu hmu_ret (incl (wsTk - algebraMap k Tk cs)) = 0 :=
      hmBk_le_mu hws_sub_mBk
    rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, sub_eq_zero] at hev_mu
    have h1 := evalAtB_div r k mu hmu_ret (incl wsTk) Ps hQs_Smon hws_div
    have h2 := evalAtB_div r k lam hlam (incl wsTk) Ps hQs_Smon hws_div
    have hdiv_eq : Ps.eval mu / Qs.eval mu = Ps.eval lam / Qs.eval lam := by
      rw [← h1, ← h2]
      simpa [cs] using hev_mu
    have hcross : Ps.eval lam * Qs.eval mu = Ps.eval mu * Qs.eval lam := by
      have hQmu := Smon_eval_ne_zero r k mu hmu_ret hQs_Smon
      have hQlam := Smon_eval_ne_zero r k lam hlam hQs_Smon
      exact ((div_eq_div_iff hQmu hQlam).mp hdiv_eq).symm
    have hsep := hNs is his wps
    have haeval_eq : ∀ (x : k) (P : Polynomial ℚ),
        Polynomial.aeval x P = (P.map (algebraMap ℚ k)).eval x := by
      intro x P
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    rw [haeval_eq, haeval_eq, haeval_eq, haeval_eq] at hsep
    exact hsep hcross
  have hsplit : g.Splits := IsAlgClosed.splits g
  have hg_assoc : ∃ (e : ℕ) (u : Bkˣ),
      polyToB r k g = (u : Bk) * polyToB r k ((Polynomial.X - Polynomial.C lam) ^ e) := by
    have hprod_unit : ∀ (ms : Multiset k),
        (∀ x ∈ ms, x = lam ∨ ∃ j, Polynomial.aeval x (r.F j) = 0) →
        ∃ (e : ℕ) (u : Bkˣ),
          polyToB r k (ms.map (fun x => Polynomial.X - Polynomial.C x)).prod =
            (u : Bk) * polyToB r k ((Polynomial.X - Polynomial.C lam) ^ e) := by
      intro ms
      induction ms using Multiset.induction_on with
      | empty =>
        intro _
        exact ⟨0, 1, by rw [Multiset.map_zero, Multiset.prod_zero, pow_zero, Units.val_one, one_mul]⟩
      | cons a s ih =>
        intro hmem
        obtain ⟨e, u, hu⟩ := ih (fun x hx => hmem x (Multiset.mem_cons_of_mem hx))
        rw [Multiset.map_cons, Multiset.prod_cons, map_mul, hu]
        rcases hmem a (Multiset.mem_cons_self a s) with rfl | ⟨j, hj⟩
        · refine ⟨e + 1, u, ?_⟩
          rw [pow_succ, map_mul]
          ring
        · have hdvd : Polynomial.X - Polynomial.C a ∣ Fmap r k j := by
            rw [Polynomial.dvd_iff_isRoot]
            rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hj
            exact hj
          rcases hdvd with ⟨U, hU⟩
          have hFu : IsUnit (polyToB r k (Fmap r k j)) :=
            isUnit_polyToB_of_mem_Smon r k (Submonoid.subset_closure ⟨j, rfl⟩)
          rw [hU, map_mul] at hFu
          obtain ⟨ua, hua⟩ := isUnit_of_mul_isUnit_left hFu
          refine ⟨e, ua * u, ?_⟩
          rw [Units.val_mul, hua]
          ring
    obtain ⟨e, u, hu⟩ := hprod_unit g.roots (fun x hx => by
      by_cases hret : ∀ j, Polynomial.aeval x (r.F j) ≠ 0
      · exact Or.inl (hroot_eq x hx hret)
      · push Not at hret; exact Or.inr hret)
    have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
    have hCu : IsUnit (polyToB r k (Polynomial.C g.leadingCoeff)) :=
      ((isUnit_iff_ne_zero.mpr hlc).map Polynomial.C).map (polyToB r k).toRingHom
    obtain ⟨uc, huc⟩ := hCu
    refine ⟨e, uc * u, ?_⟩
    conv_lhs => rw [hsplit.eq_prod_roots, map_mul, hu, ← huc]
    rw [Units.val_mul]
    ring
  obtain ⟨e, u, hue⟩ := hg_assoc
  have hmBk_pow : mBk = Ideal.span {polyToB r k ((Polynomial.X - Polynomial.C lam) ^ e)} := by
    rw [hg, hue]
    apply le_antisymm
    · rw [Ideal.span_singleton_le_span_singleton]
      exact ⟨(u : Bk), mul_comm _ _⟩
    · rw [Ideal.span_singleton_le_span_singleton]
      refine ⟨(u⁻¹ : Bkˣ), ?_⟩
      rw [mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
  have he_ge_1 : 1 ≤ e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero, map_one, Ideal.span_singleton_one] at hmBk_pow
    have htop : M = ⊤ := top_le_iff.mp (hmBk_pow ▸ hmBk_le)
    exact hM.ne_top htop
  have he_lt_2 : e < 2 := by
    by_contra hge2
    have h2 : 2 ≤ e := by omega
    rw [hmBk_pow, Ideal.mem_span_singleton] at hRd_in_mBk
    rcases hRd_in_mBk with ⟨q, hq⟩
    obtain ⟨Pq, sq, hsq, hqeq⟩ := (mem_BE_iff r k q.1).mp q.2
    have hpoly_eq : sq * Rd = (Polynomial.X - Polynomial.C lam) ^ e * Pq := by
      apply IsFractionRing.injective (Polynomial k) (RatFunc k)
      have hqval := congr_arg Subtype.val hq
      change algebraMap (Polynomial k) (RatFunc k) Rd =
        algebraMap (Polynomial k) (RatFunc k) ((Polynomial.X - Polynomial.C lam) ^ e) * q.1
        at hqval
      rw [hqeq] at hqval
      have hsq0 : algebraMap (Polynomial k) (RatFunc k) sq ≠ 0 := by
        rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
        exact Smon_ne_zero r k hsq
      rw [map_mul, map_mul, hqval, mul_left_comm, mul_div_cancel₀ _ hsq0]
    have hcop : IsCoprime ((Polynomial.X - Polynomial.C lam) ^ 2) sq := by
      apply IsCoprime.pow_left
      have hirr : Irreducible (Polynomial.X - Polynomial.C lam) :=
        Polynomial.irreducible_X_sub_C lam
      rw [hirr.coprime_iff_not_dvd]
      intro hdvd
      exact Smon_eval_ne_zero r k lam hlam hsq (Polynomial.dvd_iff_isRoot.mp hdvd)
    have hdvd_sqRd : (Polynomial.X - Polynomial.C lam) ^ 2 ∣ sq * Rd := by
      rw [hpoly_eq]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ h2) Pq
    have hdvd_Rd : (Polynomial.X - Polynomial.C lam) ^ 2 ∣ Rd :=
      hcop.dvd_of_dvd_mul_left hdvd_sqRd
    exact not_sq_dvd_of_deriv_ne_zero Rd lam hRd_deriv hdvd_Rd
  have he1 : e = 1 := by omega
  rw [he1, pow_one] at hmBk_pow
  have hmBk_eq_M : mBk = M := by
    rw [hmBk_pow, hMeq, ker_evalAtB r k lam hlam]
  intro b
  let cb : k := evalAtB r k lam hlam b
  refine ⟨algebraMap k Tk cb, ?_⟩
  change b - incl (algebraMap k Tk cb) ∈ mBk
  rw [hmBk_eq_M, hMeq, RingHom.mem_ker]
  change evalAtB r k lam hlam (b - incl (algebraMap k Tk cb)) = 0
  rw [map_sub, AlgHom.commutes, AlgHom.commutes]
  simp [cb]
lemma prop_6_2_TQ_eq_BQ (r : RealizationData) (T : Subring r.D)
    (hseq_inf : ∀ I : ℕ, ∃ i ≥ I, ∃ wp : WParam i, wFunc r.F r.K i wp ∈ Tval r T) :
    TQ r T = BQ r := by
  apply le_antisymm (TQ_le_BQ r T)
  let k := AlgebraicClosure ℚ
  let Tk := subalgebraSpan k (TQ r T)
  let Bk := subalgebraSpan k (BQ r)
  let incl : Tk →ₐ[k] Bk := Subalgebra.inclusion (subalgebraSpan_mono k (TQ_le_BQ r T))
  let instAlg : Algebra Tk Bk := incl.toRingHom.toAlgebra
  have hfin : @Module.Finite Tk Bk _ _ instAlg.toModule := Bk_finite_over_Tk r T hseq_inf
  have hsurj : Function.Surjective incl.toRingHom :=
    @algebra_surjective_of_fibre_surj Tk Bk _ _ instAlg hfin (fibre_surj_Bk r T hseq_inf)
  intro f hf
  have hfk : ratFuncMap k f ∈ Bk := ratFuncMap_mem_subalgebraSpan k hf
  obtain ⟨t, ht⟩ := hsurj ⟨ratFuncMap k f, hfk⟩
  have hftk : ratFuncMap k f ∈ Tk := by
    have : t.1 = ratFuncMap k f := congr_arg Subtype.val ht
    rw [← this]
    exact t.2
  have hspan := descent_mem_span k (TQ r T : Set (RatFunc ℚ)) f hftk
  have hspan_eq : Submodule.span ℚ (TQ r T : Set (RatFunc ℚ)) = (TQ r T).toSubmodule :=
    Submodule.span_eq (TQ r T).toSubmodule
  rw [hspan_eq] at hspan
  exact hspan
lemma p_padic_ne_zero (p : ℕ) [Fact p.Prime] : (p : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
lemma exists_padicInt_of_val_nonneg {p : ℕ} [Fact p.Prime] {x : ℚ_[p]}
    (hx : 0 ≤ x.valuation) : ∃ z : ℤ_[p], (z : ℚ_[p]) = x :=
  ⟨⟨x, (Padic.norm_le_one_iff_val_nonneg x).mpr hx⟩, rfl⟩
lemma exists_padicInt_inv_nat {p : ℕ} [Fact p.Prime] {u : ℕ} (hu : ¬ (p ∣ u)) :
    ∃ z : ℤ_[p], (z : ℚ_[p]) = ((u : ℚ_[p]))⁻¹ := by
  apply exists_padicInt_of_val_nonneg
  rw [Padic.valuation_inv, Padic.valuation_natCast, padicValNat.eq_zero_of_not_dvd hu]
  simp
lemma exists_pow_p_mul_padicInt {p : ℕ} [Fact p.Prime] (c : ℚ_[p]) :
    ∃ (k : ℕ) (z : ℤ_[p]), (p : ℚ_[p]) ^ k * c = (z : ℚ_[p]) := by
  by_cases hc : c = 0
  · exact ⟨0, 0, by simp [hc]⟩
  · let k : ℕ := (-c.valuation).toNat
    have hval : 0 ≤ ((p : ℚ_[p]) ^ k * c).valuation := by
      have hp0 : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero k (p_padic_ne_zero p)
      rw [Padic.valuation_mul hp0 hc, Padic.valuation_pow, Padic.valuation_p, mul_one]
      omega
    obtain ⟨z, hz⟩ := exists_padicInt_of_val_nonneg hval
    exact ⟨k, z, hz.symm⟩
lemma valuation_div_padic {p : ℕ} [Fact p.Prime] {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x / y).valuation = x.valuation - y.valuation := by
  rw [div_eq_mul_inv, Padic.valuation_mul hx (inv_ne_zero hy), Padic.valuation_inv, sub_eq_add_neg]
noncomputable abbrev Bp (r : RealizationData) (p : ℕ) [Fact p.Prime] :
    Subalgebra ℚ_[p] (RatFunc ℚ_[p]) :=
  subalgebraSpan ℚ_[p] (BQ r)
noncomputable def Tp (r : RealizationData) (T : Subring r.D) (p : ℕ) [Fact p.Prime] :
    Subring (RatFunc ℚ_[p]) :=
  Subring.closure
    (Set.range (fun z : ℤ_[p] => RatFunc.C (z : ℚ_[p])) ∪
      ratFuncMap ℚ_[p] '' (Tval r T : Set (RatFunc ℚ)))
lemma padicInt_mem_Tp (r : RealizationData) (T : Subring r.D) (p : ℕ) [Fact p.Prime]
    (z : ℤ_[p]) : RatFunc.C (z : ℚ_[p]) ∈ Tp r T p :=
  Subring.subset_closure (Or.inl ⟨z, rfl⟩)
lemma ratFuncMap_mem_Tp (r : RealizationData) (T : Subring r.D) (p : ℕ) [Fact p.Prime]
    {t : RatFunc ℚ} (ht : t ∈ Tval r T) : ratFuncMap ℚ_[p] t ∈ Tp r T p :=
  Subring.subset_closure (Or.inr ⟨t, ht, rfl⟩)
lemma natCast_ratFunc_mem_Tp (r : RealizationData) (T : Subring r.D) (p : ℕ) [Fact p.Prime]
    (n : ℕ) : (n : RatFunc ℚ_[p]) ∈ Tp r T p :=
  natCast_mem (Tp r T p) n
lemma Tp_le_Bp (r : RealizationData) (T : Subring r.D) (p : ℕ) [Fact p.Prime] :
    ∀ x ∈ Tp r T p, x ∈ Bp r p := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem u hu =>
    rcases hu with ⟨z, rfl⟩ | ⟨t, ht, rfl⟩
    · dsimp only
      rw [ratFunc_C_eq_algebraMap]
      exact (Bp r p).algebraMap_mem _
    · exact ratFuncMap_mem_subalgebraSpan ℚ_[p] (D_le_B r (Tval_le_D r T ht))
  | zero => exact (Bp r p).zero_mem
  | one => exact (Bp r p).one_mem
  | add u v _ _ ihu ihv => exact (Bp r p).add_mem ihu ihv
  | neg u _ ihu => exact (Bp r p).neg_mem ihu
  | mul u v _ _ ihu ihv => exact (Bp r p).mul_mem ihu ihv
lemma mem_Tp_exists_finset (r : RealizationData) (T : Subring r.D) (p : ℕ) [Fact p.Prime]
    {x : RatFunc ℚ_[p]} (hx : x ∈ Tp r T p) :
    ∃ (s : Finset (RatFunc ℚ)), (∀ t ∈ s, t ∈ Tval r T) ∧
      ∃ z : RatFunc ℚ → ℤ_[p],
        x = ∑ t ∈ s, RatFunc.C (z t : ℚ_[p]) * ratFuncMap ℚ_[p] t := by
  classical
  let P : RatFunc ℚ_[p] → Prop := fun y =>
    ∃ (s : Finset (RatFunc ℚ)), (∀ t ∈ s, t ∈ Tval r T) ∧
      ∃ z : RatFunc ℚ → ℤ_[p],
        y = ∑ t ∈ s, RatFunc.C (z t : ℚ_[p]) * ratFuncMap ℚ_[p] t
  have hP_zero : P 0 := ⟨∅, by simp, fun _ => 0, by simp⟩
  have hP_add : ∀ {y1 y2}, P y1 → P y2 → P (y1 + y2) := by
    rintro y1 y2 ⟨s1, hs1, z1, rfl⟩ ⟨s2, hs2, z2, rfl⟩
    refine ⟨s1 ∪ s2, fun t ht => ?_,
      fun t => (if t ∈ s1 then z1 t else 0) + (if t ∈ s2 then z2 t else 0), ?_⟩
    · rcases Finset.mem_union.mp ht with h | h
      · exact hs1 t h
      · exact hs2 t h
    · have h1 : ∑ t ∈ s1, RatFunc.C (z1 t : ℚ_[p]) * ratFuncMap ℚ_[p] t =
          ∑ t ∈ s1 ∪ s2, RatFunc.C (((if t ∈ s1 then z1 t else 0 : ℤ_[p]) : ℚ_[p])) *
            ratFuncMap ℚ_[p] t := by
        calc ∑ t ∈ s1, RatFunc.C (z1 t : ℚ_[p]) * ratFuncMap ℚ_[p] t
            = ∑ t ∈ s1, RatFunc.C (((if t ∈ s1 then z1 t else 0 : ℤ_[p]) : ℚ_[p])) *
                ratFuncMap ℚ_[p] t :=
              Finset.sum_congr rfl fun t ht => by rw [if_pos ht]
          _ = ∑ t ∈ s1 ∪ s2, RatFunc.C (((if t ∈ s1 then z1 t else 0 : ℤ_[p]) : ℚ_[p])) *
                ratFuncMap ℚ_[p] t := by
              refine Finset.sum_subset Finset.subset_union_left fun t _ hnot => ?_
              rw [if_neg hnot, PadicInt.coe_zero, map_zero, zero_mul]
      have h2 : ∑ t ∈ s2, RatFunc.C (z2 t : ℚ_[p]) * ratFuncMap ℚ_[p] t =
          ∑ t ∈ s1 ∪ s2, RatFunc.C (((if t ∈ s2 then z2 t else 0 : ℤ_[p]) : ℚ_[p])) *
            ratFuncMap ℚ_[p] t := by
        calc ∑ t ∈ s2, RatFunc.C (z2 t : ℚ_[p]) * ratFuncMap ℚ_[p] t
            = ∑ t ∈ s2, RatFunc.C (((if t ∈ s2 then z2 t else 0 : ℤ_[p]) : ℚ_[p])) *
                ratFuncMap ℚ_[p] t :=
              Finset.sum_congr rfl fun t ht => by rw [if_pos ht]
          _ = ∑ t ∈ s1 ∪ s2, RatFunc.C (((if t ∈ s2 then z2 t else 0 : ℤ_[p]) : ℚ_[p])) *
                ratFuncMap ℚ_[p] t := by
              refine Finset.sum_subset Finset.subset_union_right fun t _ hnot => ?_
              rw [if_neg hnot, PadicInt.coe_zero, map_zero, zero_mul]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [PadicInt.coe_add, map_add, add_mul]
  have hP_sum : ∀ (u : Finset (RatFunc ℚ)) (f : RatFunc ℚ → RatFunc ℚ_[p]),
      (∀ i ∈ u, P (f i)) → P (∑ i ∈ u, f i) := by
    intro u f hf
    induction u using Finset.induction_on with
    | empty => simpa using hP_zero
    | insert a u ha ih =>
      rw [Finset.sum_insert ha]
      exact hP_add (hf a (Finset.mem_insert_self a u))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  change P x
  induction hx using Subring.closure_induction with
  | mem u hu =>
    rcases hu with ⟨z0, rfl⟩ | ⟨t0, ht0, rfl⟩
    · refine ⟨{1}, fun t ht => ?_, fun _ => z0, ?_⟩
      · rw [Finset.mem_singleton.mp ht]; exact (Tval r T).one_mem
      · simp
    · refine ⟨{t0}, fun t ht => ?_, fun _ => 1, ?_⟩
      · rw [Finset.mem_singleton.mp ht]; exact ht0
      · simp
  | zero => exact hP_zero
  | one =>
    refine ⟨{1}, fun t ht => ?_, fun _ => 1, ?_⟩
    · rw [Finset.mem_singleton.mp ht]; exact (Tval r T).one_mem
    · simp
  | add u v _ _ ihu ihv => exact hP_add ihu ihv
  | neg u _ ihu =>
    rcases ihu with ⟨s, hs, z, rfl⟩
    refine ⟨s, hs, fun t => -z t, ?_⟩
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [PadicInt.coe_neg, map_neg, neg_mul]
  | mul u v _ _ ihu ihv =>
    rcases ihu with ⟨s1, hs1, z1, rfl⟩
    rcases ihv with ⟨s2, hs2, z2, rfl⟩
    rw [Finset.sum_mul]
    refine hP_sum s1 _ fun t1 ht1 => ?_
    rw [Finset.mul_sum]
    refine hP_sum s2 _ fun t2 ht2 => ?_
    refine ⟨{t1 * t2}, fun t ht => ?_, fun _ => z1 t1 * z2 t2, ?_⟩
    · rw [Finset.mem_singleton.mp ht]
      exact (Tval r T).mul_mem (hs1 t1 ht1) (hs2 t2 ht2)
    · rw [Finset.sum_singleton, PadicInt.coe_mul, map_mul, map_mul]
      ring
lemma exists_pow_p_mul_mem_Tp (r : RealizationData) (T : Subring r.D)
    (hTQ : TQ r T = BQ r) (p : ℕ) [Fact p.Prime] {x : RatFunc ℚ_[p]} (hx : x ∈ Bp r p) :
    ∃ d : ℕ, (p : RatFunc ℚ_[p]) ^ d * x ∈ Tp r T p := by
  change x ∈ Submodule.span ℚ_[p] (ratFuncMap ℚ_[p] '' (BQ r : Set (RatFunc ℚ))) at hx
  induction hx using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨b, hb, rfl⟩
    have hbTQ : b ∈ TQ r T := by rw [hTQ]; exact hb
    rcases hbTQ with ⟨n, hn_pos, hnb⟩
    let d := n.factorization p
    let u0 := n / p ^ d
    have hdvd : p ^ d ∣ n := Nat.ordProj_dvd n p
    have hmul_eq : p ^ d * u0 = n := Nat.mul_div_cancel' hdvd
    have hnot_dvd : ¬ (p ∣ u0) := Nat.not_dvd_ordCompl (Fact.out : p.Prime) (Nat.ne_of_gt hn_pos)
    obtain ⟨z, hz⟩ := exists_padicInt_inv_nat hnot_dvd
    have hu0_ne : (u0 : ℚ_[p]) ≠ 0 := by
      intro h0
      have hu0z : u0 = 0 := Nat.cast_eq_zero.mp h0
      exact hnot_dvd (by rw [hu0z]; exact dvd_zero p)
    refine ⟨d, ?_⟩
    have hEq : (p : RatFunc ℚ_[p]) ^ d * ratFuncMap ℚ_[p] b =
        RatFunc.C (z : ℚ_[p]) * ratFuncMap ℚ_[p] ((n : RatFunc ℚ) * b) := by
      rw [map_mul, map_natCast, hz, ← hmul_eq, Nat.cast_mul, Nat.cast_pow, ← mul_assoc]
      congr 1
      have hCinv : RatFunc.C ((u0 : ℚ_[p])⁻¹) = ((u0 : RatFunc ℚ_[p]))⁻¹ := by
        rw [map_inv₀, map_natCast]
      rw [hCinv, mul_left_comm, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by
        intro h0; exact hu0_ne (by simp [h0]))), mul_one]
    rw [hEq]
    exact (Tp r T p).mul_mem (padicInt_mem_Tp r T p z) (ratFuncMap_mem_Tp r T p hnb)
  | zero => exact ⟨0, by simp [(Tp r T p).zero_mem]⟩
  | add u v _ _ ihu ihv =>
    rcases ihu with ⟨du, hdu⟩
    rcases ihv with ⟨dv, hdv⟩
    refine ⟨du + dv, ?_⟩
    have hEq : (p : RatFunc ℚ_[p]) ^ (du + dv) * (u + v) =
        (p : RatFunc ℚ_[p]) ^ dv * ((p : RatFunc ℚ_[p]) ^ du * u) +
        (p : RatFunc ℚ_[p]) ^ du * ((p : RatFunc ℚ_[p]) ^ dv * v) := by
      rw [pow_add]; ring
    rw [hEq]
    exact (Tp r T p).add_mem
      ((Tp r T p).mul_mem ((Tp r T p).pow_mem (natCast_ratFunc_mem_Tp r T p p) dv) hdu)
      ((Tp r T p).mul_mem ((Tp r T p).pow_mem (natCast_ratFunc_mem_Tp r T p p) du) hdv)
  | smul c u _ ihu =>
    rcases ihu with ⟨du, hdu⟩
    obtain ⟨k, z, hkz⟩ := exists_pow_p_mul_padicInt c
    refine ⟨k + du, ?_⟩
    have hEq : (p : RatFunc ℚ_[p]) ^ (k + du) * (c • u) =
        RatFunc.C (z : ℚ_[p]) * ((p : RatFunc ℚ_[p]) ^ du * u) := by
      rw [Algebra.smul_def, ← ratFunc_C_eq_algebraMap, ← hkz, map_mul, map_pow, map_natCast,
        pow_add]
      ring
    rw [hEq]
    exact (Tp r T p).mul_mem (padicInt_mem_Tp r T p z) hdu
noncomputable def conductor (r : RealizationData) (T : Subring r.D) (p : ℕ) [Fact p.Prime] :
    Ideal (Bp r p) where
  carrier := {f : Bp r p | ∀ g : Bp r p, f.1 * g.1 ∈ Tp r T p}
  add_mem' := fun {a b} ha hb g => by
    change (a.1 + b.1) * g.1 ∈ Tp r T p
    rw [add_mul]
    exact (Tp r T p).add_mem (ha g) (hb g)
  zero_mem' := fun g => by
    change (0 : RatFunc ℚ_[p]) * g.1 ∈ Tp r T p
    rw [zero_mul]
    exact (Tp r T p).zero_mem
  smul_mem' := fun c {a} ha g => by
    change (c.1 * a.1) * g.1 ∈ Tp r T p
    rw [mul_assoc, mul_left_comm]
    exact ha (c * g)
lemma mem_conductor_iff (r : RealizationData) (T : Subring r.D) (hTQ : TQ r T = BQ r)
    (p : ℕ) [Fact p.Prime] (f : Bp r p) :
    f ∈ conductor r T p ↔ ∀ k : ℕ, f.1 / (p : RatFunc ℚ_[p]) ^ k ∈ Tp r T p := by
  constructor
  · intro hf k
    have hpinv : ((p : RatFunc ℚ_[p]) ^ k)⁻¹ ∈ Bp r p := by
      have : ((p : RatFunc ℚ_[p]) ^ k)⁻¹ = algebraMap ℚ_[p] (RatFunc ℚ_[p]) (((p : ℚ_[p]) ^ k)⁻¹) := by
        rw [← ratFunc_C_eq_algebraMap, map_inv₀, map_pow, map_natCast]
      rw [this]
      exact (Bp r p).algebraMap_mem _
    rw [div_eq_mul_inv]
    exact hf ⟨_, hpinv⟩
  · intro hdiv g
    obtain ⟨d, hd⟩ := exists_pow_p_mul_mem_Tp r T hTQ p g.2
    have hEq : f.1 * g.1 = (f.1 / (p : RatFunc ℚ_[p]) ^ d) * ((p : RatFunc ℚ_[p]) ^ d * g.1) := by
      have hp0 : (p : RatFunc ℚ_[p]) ^ d ≠ 0 :=
        pow_ne_zero d (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      rw [div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ hp0]
    rw [hEq]
    exact (Tp r T p).mul_mem (hdiv d) hd
lemma mem_Tp_of_mem_conductor (r : RealizationData) (T : Subring r.D) (p : ℕ) [Fact p.Prime]
    {f : Bp r p} (hf : f ∈ conductor r T p) : f.1 ∈ Tp r T p := by
  have := hf 1
  simpa using this
noncomputable def Lp (r : RealizationData) (p : ℕ) [Fact p.Prime] : Polynomial ℚ_[p] :=
  (Polynomial.X - Polynomial.C (r.α p : ℚ_[p])) * (Polynomial.X - Polynomial.C (r.β p : ℚ_[p]))
lemma α_ne_β (r : RealizationData) (p : ℕ) [Fact p.Prime] :
    (r.α p : ℚ_[p]) ≠ (r.β p : ℚ_[p]) := by
  intro heq
  have h1 := r.α_val p
  have h2 := r.β_val p
  rw [heq, h2] at h1
  split_ifs at h1 <;> omega
lemma isCoprime_X_sub_C_of_ne {E : Type*} [Field E] {a b : E} (hab : a ≠ b) :
    IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X - Polynomial.C b) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  refine ⟨Polynomial.C ((b - a)⁻¹), -Polynomial.C ((b - a)⁻¹), ?_⟩
  have hcalc : Polynomial.C ((b - a)⁻¹) * (Polynomial.X - Polynomial.C a) +
      -Polynomial.C ((b - a)⁻¹) * (Polynomial.X - Polynomial.C b) =
      Polynomial.C ((b - a)⁻¹ * (b - a)) := by
    rw [map_mul, map_sub]
    ring
  rw [hcalc, inv_mul_cancel₀ hba, map_one]
lemma Lp_pow_mem_conductor (r : RealizationData) (T : Subring r.D)
    (hTQ : TQ r T = BQ r) (R : ℕ)
    (hseq_R : ∀ I : ℕ, ∃ i ≥ I, ∃ wp : WParam i, wp.a ≤ R ∧ wFunc r.F r.K i wp ∈ Tval r T)
    (m : ℕ) (hm_pos : 0 < m) (hmX : (m : RatFunc ℚ) * RatFunc.X ∈ Tval r T)
    (p : ℕ) [Fact p.Prime] :
    polyToB r ℚ_[p] (Lp r p ^ R) ∈ conductor r T p := by
  let s := m.factorization p
  let u0 := m / p ^ s
  have hmul_eq : p ^ s * u0 = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
  have hnot_dvd : ¬ (p ∣ u0) := Nat.not_dvd_ordCompl (Fact.out : p.Prime) (Nat.ne_of_gt hm_pos)
  obtain ⟨zu, hzu⟩ := exists_padicInt_inv_nat hnot_dvd
  have hu0_ne : (u0 : RatFunc ℚ_[p]) ≠ 0 := by
    intro h0
    have hu0z : u0 = 0 := Nat.cast_eq_zero.mp h0
    exact hnot_dvd (by rw [hu0z]; exact dvd_zero p)
  have hpX_mem : (p : RatFunc ℚ_[p]) ^ s * RatFunc.X ∈ Tp r T p := by
    have hmX_p : (m : RatFunc ℚ_[p]) * RatFunc.X ∈ Tp r T p := by
      have := ratFuncMap_mem_Tp r T p hmX
      rw [map_mul, map_natCast, ratFuncMap_X] at this
      exact this
    have hEq : (p : RatFunc ℚ_[p]) ^ s * RatFunc.X =
        RatFunc.C (zu : ℚ_[p]) * ((m : RatFunc ℚ_[p]) * RatFunc.X) := by
      rw [hzu, ← hmul_eq, Nat.cast_mul, Nat.cast_pow, ← mul_assoc]
      congr 1
      have hCinv : RatFunc.C ((u0 : ℚ_[p])⁻¹) = ((u0 : RatFunc ℚ_[p]))⁻¹ := by
        rw [map_inv₀, map_natCast]
      rw [hCinv, mul_left_comm, inv_mul_cancel₀ hu0_ne, mul_one]
    rw [hEq]
    exact (Tp r T p).mul_mem (padicInt_mem_Tp r T p zu) hmX_p
  have hAs_le : AsRing p s ≤ Tp r T p := by
    rw [AsRing, Subring.closure_le]
    intro x hx
    rcases hx with ⟨z, rfl⟩ | hx
    · exact padicInt_mem_Tp r T p z
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact hpX_mem
  let g := gPoly p s (r.α p : ℚ_[p]) (r.β p : ℚ_[p])
  have hg_mem_As : g ∈ AsRing p s := by
    have hpX_As : (p : RatFunc ℚ_[p]) ^ s * RatFunc.X ∈ AsRing p s :=
      Subring.subset_closure (Or.inr (Set.mem_singleton _))
    have hα_As : RatFunc.C ((p : ℚ_[p]) ^ s * (r.α p : ℚ_[p])) ∈ AsRing p s := by
      have : (p : ℚ_[p]) ^ s * (r.α p : ℚ_[p]) = (((p : ℤ_[p]) ^ s * r.α p : ℤ_[p]) : ℚ_[p]) := by
        simp
      rw [this]
      exact Subring.subset_closure (Or.inl ⟨_, rfl⟩)
    have hβ_As : RatFunc.C ((p : ℚ_[p]) ^ s * (r.β p : ℚ_[p])) ∈ AsRing p s := by
      have : (p : ℚ_[p]) ^ s * (r.β p : ℚ_[p]) = (((p : ℤ_[p]) ^ s * r.β p : ℤ_[p]) : ℚ_[p]) := by
        simp
      rw [this]
      exact Subring.subset_closure (Or.inl ⟨_, rfl⟩)
    exact (AsRing p s).mul_mem ((AsRing p s).sub_mem hpX_As hα_As)
      ((AsRing p s).sub_mem hpX_As hβ_As)
  have hg_mem_Tp : g ∈ Tp r T p := hAs_le hg_mem_As
  have hg_eq_Lp : g = RatFunc.C ((p : ℚ_[p]) ^ (2 * s)) *
      algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (Lp r p) := by
    unfold g gPoly Lp
    have hX : (RatFunc.X : RatFunc ℚ_[p]) = algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) Polynomial.X := rfl
    have hCα : RatFunc.C (r.α p : ℚ_[p]) = algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (Polynomial.C (r.α p : ℚ_[p])) := rfl
    have hCβ : RatFunc.C (r.β p : ℚ_[p]) = algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (Polynomial.C (r.β p : ℚ_[p])) := rfl
    conv_rhs => rw [map_mul, map_sub, map_sub, ← hX, ← hCα, ← hCβ]
    rw [map_mul, map_mul, map_pow, map_pow, map_natCast, two_mul, pow_add]
    ring
  have hgR_Bp : g ^ R ∈ Bp r p := (Bp r p).pow_mem (Tp_le_Bp r T p g hg_mem_Tp) R
  have hgR_C : (⟨g ^ R, hgR_Bp⟩ : Bp r p) ∈ conductor r T p := by
    rw [mem_conductor_iff r T hTQ p]
    intro k
    obtain ⟨N, hN⟩ := r.div_est p s
    obtain ⟨i, hi, wp, hwa, hwT⟩ := hseq_R (max N k)
    obtain ⟨u, v, hu, hv, huv⟩ := hN i (le_trans (le_max_left N k) hi) wp
    have hdiv_Tp : g ^ wp.a / (p : RatFunc ℚ_[p]) ^ (i + 1) ∈ Tp r T p := by
      change (gPoly p s (r.α p : ℚ_[p]) (r.β p : ℚ_[p])) ^ wp.a / (p : RatFunc ℚ_[p]) ^ (i + 1) ∈
        Tp r T p
      rw [huv]
      exact (Tp r T p).add_mem (hAs_le hu)
        ((Tp r T p).mul_mem (hAs_le hv) (ratFuncMap_mem_Tp r T p hwT))
    have hki : k ≤ i + 1 := by
      have := le_trans (le_max_right N k) hi
      omega
    have hEq : g ^ R / (p : RatFunc ℚ_[p]) ^ k =
        (p : RatFunc ℚ_[p]) ^ (i + 1 - k) * g ^ (R - wp.a) *
          (g ^ wp.a / (p : RatFunc ℚ_[p]) ^ (i + 1)) := by
      have hp0 : (p : RatFunc ℚ_[p]) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      have h1 : g ^ (R - wp.a) * g ^ wp.a = g ^ R := by
        rw [← pow_add, Nat.sub_add_cancel hwa]
      have h2 : (p : RatFunc ℚ_[p]) ^ (i + 1 - k) * (p : RatFunc ℚ_[p]) ^ k =
          (p : RatFunc ℚ_[p]) ^ (i + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hki]
      rw [mul_div_assoc', mul_assoc, h1, ← h2, mul_div_mul_left _ _ (pow_ne_zero _ hp0)]
    rw [hEq]
    exact (Tp r T p).mul_mem
      ((Tp r T p).mul_mem ((Tp r T p).pow_mem (natCast_ratFunc_mem_Tp r T p p) _)
        ((Tp r T p).pow_mem hg_mem_Tp _))
      hdiv_Tp
  have hLpR_eq : polyToB r ℚ_[p] (Lp r p ^ R) =
      algebraMap ℚ_[p] (Bp r p) (((p : ℚ_[p]) ^ (2 * s * R))⁻¹) * ⟨g ^ R, hgR_Bp⟩ := by
    apply Subtype.ext
    change algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (Lp r p ^ R) =
      algebraMap ℚ_[p] (RatFunc ℚ_[p]) (((p : ℚ_[p]) ^ (2 * s * R))⁻¹) * g ^ R
    rw [hg_eq_Lp, mul_pow, ← map_pow, ← pow_mul, ← ratFunc_C_eq_algebraMap, ← mul_assoc,
      ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ (p_padic_ne_zero p)), map_one, one_mul, map_pow]
  rw [hLpR_eq]
  exact (conductor r T p).mul_mem_left _ hgR_C
lemma evalAtB_ratFuncMap_eq_evalTrans (r : RealizationData) (p : ℕ) [Fact p.Prime]
    {γ : ℚ_[p]} (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0)
    {x : RatFunc ℚ} (hx : x ∈ BQ r) :
    evalAtB r ℚ_[p] γ (fun j => hγ (r.F j) (r.F_monic j).ne_zero)
      ⟨ratFuncMap ℚ_[p] x, ratFuncMap_mem_subalgebraSpan ℚ_[p] hx⟩ = evalTrans hγ x := by
  obtain ⟨P, s, hs, rfl⟩ := mem_BQ_exists_div_Smon r hx
  have hs_map : s.map (algebraMap ℚ ℚ_[p]) ∈ Smon r ℚ_[p] := Smon_map_mem r ℚ_[p] hs
  have hdiv : (⟨ratFuncMap ℚ_[p]
      (algebraMap (Polynomial ℚ) (RatFunc ℚ) P / algebraMap (Polynomial ℚ) (RatFunc ℚ) s),
      ratFuncMap_mem_subalgebraSpan ℚ_[p] hx⟩ : Bp r p).1 =
      algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (P.map (algebraMap ℚ ℚ_[p])) /
        algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (s.map (algebraMap ℚ ℚ_[p])) := by
    change ratFuncMap ℚ_[p] _ = _
    rw [map_div₀, ratFuncMap_algebraMap, ratFuncMap_algebraMap]
  rw [evalAtB_div r ℚ_[p] γ _ _ _ hs_map hdiv, map_div₀, evalTrans_algebraMap,
    evalTrans_algebraMap, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
    Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
lemma evalAtB_Tp_val_nonneg (r : RealizationData) (T : Subring r.D) (p : ℕ) [Fact p.Prime]
    {γ : ℚ_[p]} (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0)
    (hγ_D : ∀ d ∈ r.D, 0 ≤ valTrans hγ d)
    {x : RatFunc ℚ_[p]} (hx : x ∈ Tp r T p) :
    0 ≤ (evalAtB r ℚ_[p] γ (fun j => hγ (r.F j) (r.F_monic j).ne_zero)
      ⟨x, Tp_le_Bp r T p x hx⟩).valuation := by
  let ev := evalAtB r ℚ_[p] γ (fun j => hγ (r.F j) (r.F_monic j).ne_zero)
  induction hx using Subring.closure_induction with
  | mem u hu =>
    rcases hu with ⟨z, rfl⟩ | ⟨t, ht, rfl⟩
    · have hC : (⟨RatFunc.C (z : ℚ_[p]), Tp_le_Bp r T p _ (padicInt_mem_Tp r T p z)⟩ : Bp r p) =
          algebraMap ℚ_[p] (Bp r p) (z : ℚ_[p]) :=
        Subtype.ext (ratFunc_C_eq_algebraMap _)
      have hev : ev ⟨RatFunc.C (z : ℚ_[p]), Tp_le_Bp r T p _ (padicInt_mem_Tp r T p z)⟩ =
          (z : ℚ_[p]) := by
        rw [hC, AlgHom.commutes]; rfl
      rw [hev, ← Padic.norm_le_one_iff_val_nonneg]
      exact z.2
    · have hev := evalAtB_ratFuncMap_eq_evalTrans r p hγ (D_le_B r (Tval_le_D r T ht))
      change 0 ≤ (ev ⟨ratFuncMap ℚ_[p] t, _⟩).valuation
      rw [hev]
      exact hγ_D t (Tval_le_D r T ht)
  | zero =>
    have : ev ⟨0, _⟩ = 0 := map_zero ev
    rw [this, Padic.valuation_zero]
  | one =>
    have : ev ⟨1, _⟩ = 1 := map_one ev
    rw [this, Padic.valuation_one]
  | add u v hu hv ihu ihv =>
    have hadd : ev ⟨u + v, Tp_le_Bp r T p _ ((Tp r T p).add_mem hu hv)⟩ =
        ev ⟨u, Tp_le_Bp r T p u hu⟩ + ev ⟨v, Tp_le_Bp r T p v hv⟩ :=
      map_add ev ⟨u, Tp_le_Bp r T p u hu⟩ ⟨v, Tp_le_Bp r T p v hv⟩
    rw [hadd]
    by_cases h0 : ev ⟨u, Tp_le_Bp r T p u hu⟩ + ev ⟨v, Tp_le_Bp r T p v hv⟩ = 0
    · rw [h0, Padic.valuation_zero]
    · exact le_trans (le_min ihu ihv) (Padic.le_valuation_add h0)
  | neg u hu ihu =>
    have hneg : ev ⟨-u, Tp_le_Bp r T p _ ((Tp r T p).neg_mem hu)⟩ =
        -ev ⟨u, Tp_le_Bp r T p u hu⟩ :=
      map_neg ev ⟨u, Tp_le_Bp r T p u hu⟩
    rw [hneg, ← Padic.norm_le_one_iff_val_nonneg, norm_neg, Padic.norm_le_one_iff_val_nonneg]
    exact ihu
  | mul u v hu hv ihu ihv =>
    have hmul : ev ⟨u * v, Tp_le_Bp r T p _ ((Tp r T p).mul_mem hu hv)⟩ =
        ev ⟨u, Tp_le_Bp r T p u hu⟩ * ev ⟨v, Tp_le_Bp r T p v hv⟩ :=
      map_mul ev ⟨u, Tp_le_Bp r T p u hu⟩ ⟨v, Tp_le_Bp r T p v hv⟩
    rw [hmul]
    by_cases h1 : ev ⟨u, Tp_le_Bp r T p u hu⟩ = 0
    · rw [h1, zero_mul, Padic.valuation_zero]
    by_cases h2 : ev ⟨v, Tp_le_Bp r T p v hv⟩ = 0
    · rw [h2, mul_zero, Padic.valuation_zero]
    rw [Padic.valuation_mul h1 h2]
    exact add_nonneg ihu ihv
lemma mem_span_Lp_of_eval_zero (r : RealizationData) (p : ℕ) [Fact p.Prime] (f : Bp r p)
    (hα0 : evalAtB r ℚ_[p] (r.α p : ℚ_[p])
      (fun j => r.α_trans p (r.F j) (r.F_monic j).ne_zero) f = 0)
    (hβ0 : evalAtB r ℚ_[p] (r.β p : ℚ_[p])
      (fun j => r.β_trans p (r.F j) (r.F_monic j).ne_zero) f = 0) :
    f ∈ Ideal.span {polyToB r ℚ_[p] (Lp r p)} := by
  obtain ⟨P, s, hs, hfeq⟩ := (mem_BE_iff r ℚ_[p] f.1).mp f.2
  have hPα : P.eval (r.α p : ℚ_[p]) = 0 := by
    have h := evalAtB_div r ℚ_[p] (r.α p : ℚ_[p])
      (fun j => r.α_trans p (r.F j) (r.F_monic j).ne_zero) f P hs hfeq
    rw [hα0] at h
    exact (div_eq_zero_iff.mp h.symm).resolve_right
      (Smon_eval_ne_zero r ℚ_[p] (r.α p : ℚ_[p])
        (fun j => r.α_trans p (r.F j) (r.F_monic j).ne_zero) hs)
  have hPβ : P.eval (r.β p : ℚ_[p]) = 0 := by
    have h := evalAtB_div r ℚ_[p] (r.β p : ℚ_[p])
      (fun j => r.β_trans p (r.F j) (r.F_monic j).ne_zero) f P hs hfeq
    rw [hβ0] at h
    exact (div_eq_zero_iff.mp h.symm).resolve_right
      (Smon_eval_ne_zero r ℚ_[p] (r.β p : ℚ_[p])
        (fun j => r.β_trans p (r.F j) (r.F_monic j).ne_zero) hs)
  have hdvdα : Polynomial.X - Polynomial.C (r.α p : ℚ_[p]) ∣ P :=
    Polynomial.dvd_iff_isRoot.mpr hPα
  have hdvdβ : Polynomial.X - Polynomial.C (r.β p : ℚ_[p]) ∣ P :=
    Polynomial.dvd_iff_isRoot.mpr hPβ
  have hdvdLp : Lp r p ∣ P :=
    (isCoprime_X_sub_C_of_ne (α_ne_β r p)).mul_dvd hdvdα hdvdβ
  rcases hdvdLp with ⟨U, rfl⟩
  rw [Ideal.mem_span_singleton]
  obtain ⟨us, hus⟩ := isUnit_polyToB_of_mem_Smon r ℚ_[p] hs
  refine ⟨polyToB r ℚ_[p] U * (us⁻¹ : _), ?_⟩
  have hmul : polyToB r ℚ_[p] s * f = polyToB r ℚ_[p] (Lp r p * U) := by
    apply Subtype.ext
    change algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) s * f.1 = _
    rw [hfeq]
    have hs0 : algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) s ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
      exact Smon_ne_zero r ℚ_[p] hs
    exact mul_div_cancel₀ _ hs0
  have hf' : f = (us⁻¹ : _) * polyToB r ℚ_[p] (Lp r p * U) := by
    calc f = (us⁻¹ : _) * (polyToB r ℚ_[p] s * f) := by
          rw [← mul_assoc, ← hus, Units.inv_mul, one_mul]
      _ = (us⁻¹ : _) * polyToB r ℚ_[p] (Lp r p * U) := by rw [hmul]
  rw [hf', map_mul]
  ring
lemma conductor_eval_eq_zero (r : RealizationData) (T : Subring r.D) (hTQ : TQ r T = BQ r)
    (p : ℕ) [Fact p.Prime] {γ : ℚ_[p]}
    (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0)
    (hγ_D : ∀ d ∈ r.D, 0 ≤ valTrans hγ d)
    {f : Bp r p} (hf : f ∈ conductor r T p) :
    evalAtB r ℚ_[p] γ (fun j => hγ (r.F j) (r.F_monic j).ne_zero) f = 0 := by
  by_contra hne
  let ev := evalAtB r ℚ_[p] γ (fun j => hγ (r.F j) (r.F_monic j).ne_zero)
  let k : ℕ := (ev f).valuation.toNat + 1
  have hdiv : f.1 / (p : RatFunc ℚ_[p]) ^ k ∈ Tp r T p :=
    (mem_conductor_iff r T hTQ p f).mp hf k
  have hval := evalAtB_Tp_val_nonneg r T p hγ hγ_D hdiv
  have hev_div : ev ⟨f.1 / (p : RatFunc ℚ_[p]) ^ k, Tp_le_Bp r T p _ hdiv⟩ =
      ev f / (p : ℚ_[p]) ^ k := by
    have hmul : (⟨f.1 / (p : RatFunc ℚ_[p]) ^ k, Tp_le_Bp r T p _ hdiv⟩ : Bp r p) *
        algebraMap ℚ_[p] (Bp r p) ((p : ℚ_[p]) ^ k) = f := by
      apply Subtype.ext
      change f.1 / (p : RatFunc ℚ_[p]) ^ k * algebraMap ℚ_[p] (RatFunc ℚ_[p]) ((p : ℚ_[p]) ^ k) =
        f.1
      have hpk : algebraMap ℚ_[p] (RatFunc ℚ_[p]) ((p : ℚ_[p]) ^ k) = (p : RatFunc ℚ_[p]) ^ k := by
        rw [← ratFunc_C_eq_algebraMap, map_pow, map_natCast]
      rw [hpk, div_mul_cancel₀ _ (pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))]
    have h1 := congr_arg ev hmul
    rw [map_mul, AlgHom.commutes] at h1
    change ev _ * (p : ℚ_[p]) ^ k = ev f at h1
    exact (eq_div_iff (pow_ne_zero k (p_padic_ne_zero p))).mpr h1
  rw [hev_div, valuation_div_padic hne (pow_ne_zero k (p_padic_ne_zero p)),
    Padic.valuation_pow, Padic.valuation_p, mul_one] at hval
  dsimp only [ev, k] at hval
  omega
lemma poly_factor_linear {E : Type*} [Field E] (a : E) (h : Polynomial E) (hh : h ≠ 0) :
    ∃ (e : ℕ) (q : Polynomial E),
      h = (Polynomial.X - Polynomial.C a) ^ e * q ∧ ¬ (Polynomial.X - Polynomial.C a ∣ q) := by
  induction hn : h.natDegree using Nat.strong_induction_on generalizing h with
  | h n ih =>
    by_cases hdvd : Polynomial.X - Polynomial.C a ∣ h
    · rcases hdvd with ⟨h1, rfl⟩
      have hh1 : h1 ≠ 0 := right_ne_zero_of_mul hh
      have hdeg1 : h1.natDegree < n := by
        rw [← hn, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hh1,
          Polynomial.natDegree_X_sub_C]
        omega
      obtain ⟨e, q, hq, hnd⟩ := ih h1.natDegree hdeg1 h1 hh1 rfl
      refine ⟨e + 1, q, ?_, hnd⟩
      rw [hq, pow_succ']
      ring
    · exact ⟨0, h, by simp, hdvd⟩
lemma no_sq_factor_in_conductor (r : RealizationData) (T : Subring r.D)
    (hTQ : TQ r T = BQ r)
    (hseq_inf : ∀ I : ℕ, ∃ i ≥ I, ∃ wp : WParam i, wFunc r.F r.K i wp ∈ Tval r T)
    (p : ℕ) [Fact p.Prime] (γ : ℤ_[p])
    (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval (γ : ℚ_[p]) P ≠ 0)
    (hγ_D : ∀ d ∈ r.D, 0 ≤ valTrans hγ d)
    (hderiv : ∀ M : ℤ, ∃ N : ℕ, ∀ i ≥ N, ∀ wp : WParam i,
      let P := (r.F i ^ wp.a).map (algebraMap ℚ ℚ_[p])
      let Q := (Hpoly r.F r.K i wp).map (algebraMap ℚ ℚ_[p])
      polyDerivVal (γ : ℚ_[p]) P Q ≠ 0 ∧ (polyDerivVal (γ : ℚ_[p]) P Q).valuation ≤ M)
    (q_poly : Polynomial ℚ_[p]) (hq0 : q_poly ≠ 0)
    (hC_eq : conductor r T p =
      Ideal.span {polyToB r ℚ_[p] ((Polynomial.X - Polynomial.C (γ : ℚ_[p])) ^ 2 * q_poly)}) :
    False := by
  let q : Bp r p := polyToB r ℚ_[p] q_poly
  obtain ⟨d, hd⟩ := exists_pow_p_mul_mem_Tp r T hTQ p q.2
  have hmem_C : polyToB r ℚ_[p] ((Polynomial.X - Polynomial.C (γ : ℚ_[p])) * q_poly) ∈
      conductor r T p := by
    rw [mem_conductor_iff r T hTQ p]
    intro k
    obtain ⟨N, hN⟩ := hderiv (-(k : ℤ) - (d : ℤ))
    obtain ⟨i, hi, wp, hwT⟩ := hseq_inf N
    let P : Polynomial ℚ_[p] := (r.F i ^ wp.a).map (algebraMap ℚ ℚ_[p])
    let Q : Polynomial ℚ_[p] := (Hpoly r.F r.K i wp).map (algebraMap ℚ ℚ_[p])
    have hQ_Smon : Q ∈ Smon r ℚ_[p] := by
      unfold Q Hpoly
      rw [Polynomial.map_prod]
      refine (Smon r ℚ_[p]).prod_mem fun j _ => ?_
      rw [Polynomial.map_pow]
      exact (Smon r ℚ_[p]).pow_mem (Submonoid.subset_closure ⟨j.1, rfl⟩) _
    have hQγ : Q.eval (γ : ℚ_[p]) ≠ 0 :=
      Smon_eval_ne_zero r ℚ_[p] (γ : ℚ_[p]) (fun j => hγ (r.F j) (r.F_monic j).ne_zero) hQ_Smon
    obtain ⟨hw'ne, hw'val⟩ := hN i hi wp
    let w' : ℚ_[p] := polyDerivVal (γ : ℚ_[p]) P Q
    let u : ℚ_[p] := ((p : ℚ_[p]) ^ k * w')⁻¹
    let u0 : ℚ_[p] := ((p : ℚ_[p]) ^ (k + d) * w')⁻¹
    have hu0_val : 0 ≤ u0.valuation := by
      have hp0 : (p : ℚ_[p]) ^ (k + d) ≠ 0 := pow_ne_zero _ (p_padic_ne_zero p)
      rw [Padic.valuation_inv, Padic.valuation_mul hp0 hw'ne, Padic.valuation_pow,
        Padic.valuation_p, mul_one]
      omega
    obtain ⟨zu, hzu⟩ := exists_padicInt_of_val_nonneg hu0_val
    have huq_Tp : RatFunc.C u * q.1 ∈ Tp r T p := by
      have hEq : RatFunc.C u * q.1 = RatFunc.C (zu : ℚ_[p]) * ((p : RatFunc ℚ_[p]) ^ d * q.1) := by
        rw [hzu, ← mul_assoc]
        congr 1
        have hu_eq : u = u0 * (p : ℚ_[p]) ^ d := by
          unfold u u0
          field_simp [p_padic_ne_zero p, hw'ne]
          rw [pow_add]
        rw [hu_eq, map_mul, map_pow, map_natCast]
      rw [hEq]
      exact (Tp r T p).mul_mem (padicInt_mem_Tp r T p zu) hd
    let wval : ℚ_[p] := P.eval (γ : ℚ_[p]) / Q.eval (γ : ℚ_[p])
    have hwval_eq : wval = evalTrans hγ (wFunc r.F r.K i wp) := by
      rw [wFunc_eq_div_Hpoly r i wp, map_div₀, evalTrans_algebraMap, evalTrans_algebraMap,
        Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
        Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have hwval_nonneg : 0 ≤ wval.valuation := by
      rw [hwval_eq]
      exact hγ_D _ (Tval_le_D r T hwT)
    obtain ⟨zw, hzw⟩ := exists_padicInt_of_val_nonneg hwval_nonneg
    have hw_sub_Tp : ratFuncMap ℚ_[p] (wFunc r.F r.K i wp) - RatFunc.C wval ∈ Tp r T p := by
      rw [← hzw]
      exact (Tp r T p).sub_mem (ratFuncMap_mem_Tp r T p hwT) (padicInt_mem_Tp r T p zw)
    have hlhs_Tp : (RatFunc.C u * q.1) *
        (ratFuncMap ℚ_[p] (wFunc r.F r.K i wp) - RatFunc.C wval) ∈ Tp r T p :=
      (Tp r T p).mul_mem huq_Tp hw_sub_Tp
    let Epoly : Polynomial ℚ_[p] :=
      P - Polynomial.C wval * Q - Polynomial.C w' * (Polynomial.X - Polynomial.C (γ : ℚ_[p])) * Q
    have hE0 : Epoly.eval (γ : ℚ_[p]) = 0 := by
      simp only [Epoly, wval, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, sub_self, mul_zero, zero_mul, sub_zero]
      rw [div_mul_cancel₀ _ hQγ, sub_self]
    have hE1 : Epoly.derivative.eval (γ : ℚ_[p]) = 0 := by
      have hdE : Epoly.derivative.eval (γ : ℚ_[p]) =
          P.derivative.eval (γ : ℚ_[p]) - wval * Q.derivative.eval (γ : ℚ_[p]) -
            w' * Q.eval (γ : ℚ_[p]) := by
        simp only [Epoly, Polynomial.derivative_sub, Polynomial.derivative_mul,
          Polynomial.derivative_C, Polynomial.derivative_X, zero_mul, zero_add, sub_zero,
          Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, sub_self, mul_zero, add_zero, mul_one]
      rw [hdE]
      unfold wval w' polyDerivVal polyDerivNum
      field_simp [hQγ]
      ring
    obtain ⟨Equot, hEquot⟩ := sq_dvd_of_eval_and_deriv_eq_zero Epoly (γ : ℚ_[p]) hE0 hE1
    have hQinv_Bp : (algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) Q)⁻¹ ∈ Bp r p :=
      inv_Smon_mem_BE r ℚ_[p] hQ_Smon
    let errB : Bp r p :=
      polyToB r ℚ_[p] ((Polynomial.X - Polynomial.C (γ : ℚ_[p])) ^ 2 * q_poly) *
        (algebraMap ℚ_[p] (Bp r p) u * polyToB r ℚ_[p] Equot * ⟨_, hQinv_Bp⟩)
    have herr_C : errB ∈ conductor r T p := by
      rw [hC_eq]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    have herr_Tp : errB.1 ∈ Tp r T p := mem_Tp_of_mem_conductor r T p herr_C
    have hQ0 : algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) Q ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
      exact Smon_ne_zero r ℚ_[p] hQ_Smon
    have hw_eq_div : ratFuncMap ℚ_[p] (wFunc r.F r.K i wp) =
        algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) P /
          algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) Q := by
      rw [wFunc_eq_div_Hpoly r i wp, map_div₀, ratFuncMap_algebraMap, ratFuncMap_algebraMap]
    have hP_decomp : P = Polynomial.C wval * Q +
        Polynomial.C w' * (Polynomial.X - Polynomial.C (γ : ℚ_[p])) * Q +
        (Polynomial.X - Polynomial.C (γ : ℚ_[p])) ^ 2 * Equot := by
      rw [← hEquot]
      unfold Epoly
      ring
    have huw' : u * w' = ((p : ℚ_[p]) ^ k)⁻¹ := by
      unfold u
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ hw'ne, mul_one]
    have hmain_eq :
        (polyToB r ℚ_[p] ((Polynomial.X - Polynomial.C (γ : ℚ_[p])) * q_poly)).1 /
            (p : RatFunc ℚ_[p]) ^ k =
          (RatFunc.C u * q.1) *
            (ratFuncMap ℚ_[p] (wFunc r.F r.K i wp) - RatFunc.C wval) - errB.1 := by
      have hdiff_div : ratFuncMap ℚ_[p] (wFunc r.F r.K i wp) - RatFunc.C wval =
          RatFunc.C w' * algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p])
            (Polynomial.X - Polynomial.C (γ : ℚ_[p])) +
          algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p])
            ((Polynomial.X - Polynomial.C (γ : ℚ_[p])) ^ 2 * Equot) *
            (algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) Q)⁻¹ := by
        rw [hw_eq_div]
        apply mul_right_cancel₀ hQ0
        rw [sub_mul, div_mul_cancel₀ _ hQ0, add_mul]
        rw [mul_assoc (algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p])
          ((Polynomial.X - Polynomial.C (γ : ℚ_[p])) ^ 2 * Equot)),
          inv_mul_cancel₀ hQ0, mul_one]
        conv_lhs => rw [hP_decomp]
        simp only [map_add, map_mul]
        have hCwval : RatFunc.C wval = algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (Polynomial.C wval) := rfl
        have hCw' : RatFunc.C w' = algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (Polynomial.C w') := rfl
        rw [hCwval, hCw']
        ring
      rw [hdiff_div]
      change algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p])
            ((Polynomial.X - Polynomial.C (γ : ℚ_[p])) * q_poly) / (p : RatFunc ℚ_[p]) ^ k =
          (RatFunc.C u * algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) q_poly) * _ -
          (algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p])
              ((Polynomial.X - Polynomial.C (γ : ℚ_[p])) ^ 2 * q_poly) *
            (algebraMap ℚ_[p] (RatFunc ℚ_[p]) u *
              algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) Equot *
              (algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) Q)⁻¹))
      rw [← ratFunc_C_eq_algebraMap, map_mul, map_mul, map_mul, mul_add]
      have hterm1 : (RatFunc.C u * algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) q_poly) *
            (RatFunc.C w' * algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p])
              (Polynomial.X - Polynomial.C (γ : ℚ_[p]))) =
          algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (Polynomial.X - Polynomial.C (γ : ℚ_[p])) *
            algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) q_poly / (p : RatFunc ℚ_[p]) ^ k := by
        have hC_inv : RatFunc.C u * RatFunc.C w' = ((p : RatFunc ℚ_[p]) ^ k)⁻¹ := by
          rw [← map_mul, huw', map_inv₀, map_pow, map_natCast]
        calc (RatFunc.C u * algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) q_poly) *
              (RatFunc.C w' * algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p])
                (Polynomial.X - Polynomial.C (γ : ℚ_[p])))
            = (RatFunc.C u * RatFunc.C w') *
                (algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p])
                  (Polynomial.X - Polynomial.C (γ : ℚ_[p])) *
                  algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) q_poly) := by ring
          _ = ((p : RatFunc ℚ_[p]) ^ k)⁻¹ * _ := by rw [hC_inv]
          _ = _ / (p : RatFunc ℚ_[p]) ^ k := by rw [div_eq_mul_inv, mul_comm]
      rw [hterm1]
      ring
    rw [hmain_eq]
    exact (Tp r T p).sub_mem hlhs_Tp herr_Tp
  rw [hC_eq, Ideal.mem_span_singleton] at hmem_C
  rcases hmem_C with ⟨b, hb⟩
  obtain ⟨Pb, sb, hsb, hbeq⟩ := (mem_BE_iff r ℚ_[p] b.1).mp b.2
  have hpoly_eq : sb * ((Polynomial.X - Polynomial.C (γ : ℚ_[p])) * q_poly) =
      (Polynomial.X - Polynomial.C (γ : ℚ_[p])) ^ 2 * q_poly * Pb := by
    apply IsFractionRing.injective (Polynomial ℚ_[p]) (RatFunc ℚ_[p])
    have hbval := congr_arg Subtype.val hb
    change algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p])
          ((Polynomial.X - Polynomial.C (γ : ℚ_[p])) * q_poly) =
        algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p])
          ((Polynomial.X - Polynomial.C (γ : ℚ_[p])) ^ 2 * q_poly) * b.1 at hbval
    rw [hbeq] at hbval
    have hsb0 : algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) sb ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
      exact Smon_ne_zero r ℚ_[p] hsb
    rw [map_mul _ sb, map_mul _ ((Polynomial.X - Polynomial.C (γ : ℚ_[p])) ^ 2 * q_poly),
      hbval, mul_left_comm, mul_div_cancel₀ _ hsb0]
  have hfac_ne : (Polynomial.X - Polynomial.C (γ : ℚ_[p])) * q_poly ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hq0
  have hsb_eq : sb = (Polynomial.X - Polynomial.C (γ : ℚ_[p])) * Pb := by
    apply mul_right_cancel₀ hfac_ne
    rw [hpoly_eq]
    ring
  have hsb_eval : sb.eval (γ : ℚ_[p]) = 0 := by
    rw [hsb_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, zero_mul]
  exact Smon_eval_ne_zero r ℚ_[p] (γ : ℚ_[p])
    (fun j => hγ (r.F j) (r.F_monic j).ne_zero) hsb hsb_eval
lemma lemma_6_3_conductor_eq_Lp (r : RealizationData) (T : Subring r.D)
    (hTQ : TQ r T = BQ r) (R : ℕ)
    (hseq_R : ∀ I : ℕ, ∃ i ≥ I, ∃ wp : WParam i, wp.a ≤ R ∧ wFunc r.F r.K i wp ∈ Tval r T)
    (m : ℕ) (hm_pos : 0 < m) (hmX : (m : RatFunc ℚ) * RatFunc.X ∈ Tval r T)
    (p : ℕ) [Fact p.Prime] :
    conductor r T p = Ideal.span {polyToB r ℚ_[p] (Lp r p)} := by
  have hseq_inf : ∀ I : ℕ, ∃ i ≥ I, ∃ wp : WParam i, wFunc r.F r.K i wp ∈ Tval r T := by
    intro I; obtain ⟨i, hi, wp, _, hw⟩ := hseq_R I; exact ⟨i, hi, wp, hw⟩
  have hLpR_C : polyToB r ℚ_[p] (Lp r p ^ R) ∈ conductor r T p :=
    Lp_pow_mem_conductor r T hTQ R hseq_R m hm_pos hmX p
  have hC_le_Lp : conductor r T p ≤ Ideal.span {polyToB r ℚ_[p] (Lp r p)} := by
    intro f hf
    exact mem_span_Lp_of_eval_zero r p f
      (conductor_eval_eq_zero r T hTQ p (r.α_trans p) (fun d hd => (hd.2 p).1) hf)
      (conductor_eval_eq_zero r T hTQ p (r.β_trans p) (fun d hd => (hd.2 p).2) hf)
  obtain ⟨h, hh⟩ := ideal_eq_span_polyToB r ℚ_[p] (conductor r T p)
  have hh0 : h ≠ 0 := by
    intro h0
    rw [hh, h0, map_zero, Ideal.mem_span_singleton] at hLpR_C
    rcases hLpR_C with ⟨q, hq⟩
    rw [zero_mul] at hq
    have hLp0 : Lp r p ^ R = 0 := polyToB_injective r ℚ_[p] (hq.trans (map_zero _).symm)
    have hLp_ne : Lp r p ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
    exact pow_ne_zero R hLp_ne hLp0
  obtain ⟨a, h1, hh1, hndα1⟩ := poly_factor_linear (r.α p : ℚ_[p]) h hh0
  have hh1_ne : h1 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hh1; exact hh0 hh1
  obtain ⟨b, hrem, hhrem, hndβ⟩ := poly_factor_linear (r.β p : ℚ_[p]) h1 hh1_ne
  have hndα : ¬ (Polynomial.X - Polynomial.C (r.α p : ℚ_[p]) ∣ hrem) := by
    intro hdvd
    apply hndα1
    rw [hhrem]
    exact dvd_mul_of_dvd_right hdvd _
  have hh_fac : h = (Polynomial.X - Polynomial.C (r.α p : ℚ_[p])) ^ a *
      (Polynomial.X - Polynomial.C (r.β p : ℚ_[p])) ^ b * hrem := by
    rw [hh1, hhrem]; ring
  have hhrem_unit : IsUnit (polyToB r ℚ_[p] hrem) := by
    rw [hh, Ideal.mem_span_singleton] at hLpR_C
    rcases hLpR_C with ⟨q, hq⟩
    obtain ⟨Pq, sq, hsq, hqeq⟩ := (mem_BE_iff r ℚ_[p] q.1).mp q.2
    have hpoly_eq : sq * Lp r p ^ R = h * Pq := by
      apply IsFractionRing.injective (Polynomial ℚ_[p]) (RatFunc ℚ_[p])
      have hqval := congr_arg Subtype.val hq
      change algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (Lp r p ^ R) =
          algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) h * q.1 at hqval
      rw [hqeq] at hqval
      have hsq0 : algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) sq ≠ 0 := by
        rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
        exact Smon_ne_zero r ℚ_[p] hsq
      rw [map_mul, map_mul, hqval, mul_left_comm, mul_div_cancel₀ _ hsq0]
    have hdvd_prod : hrem ∣ sq * Lp r p ^ R := by
      rw [hpoly_eq, hh_fac]
      exact dvd_mul_of_dvd_left (dvd_mul_left hrem _) Pq
    have hcopα : IsCoprime hrem (Polynomial.X - Polynomial.C (r.α p : ℚ_[p])) :=
      ((Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr hndα).symm
    have hcopβ : IsCoprime hrem (Polynomial.X - Polynomial.C (r.β p : ℚ_[p])) :=
      ((Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr hndβ).symm
    have hcopLpR : IsCoprime hrem (Lp r p ^ R) := by
      unfold Lp
      rw [mul_pow]
      exact (hcopα.pow_right).mul_right (hcopβ.pow_right)
    have hdvd_sq : hrem ∣ sq := hcopLpR.dvd_of_dvd_mul_right hdvd_prod
    rcases hdvd_sq with ⟨V, hV⟩
    have hsqu : IsUnit (polyToB r ℚ_[p] sq) := isUnit_polyToB_of_mem_Smon r ℚ_[p] hsq
    rw [hV, map_mul] at hsqu
    exact isUnit_of_mul_isUnit_left hsqu
  have hC_ab : conductor r T p = Ideal.span {polyToB r ℚ_[p]
      ((Polynomial.X - Polynomial.C (r.α p : ℚ_[p])) ^ a *
        (Polynomial.X - Polynomial.C (r.β p : ℚ_[p])) ^ b)} := by
    obtain ⟨ur, hur⟩ := hhrem_unit
    rw [hh, hh_fac, map_mul, ← hur]
    apply le_antisymm
    · rw [Ideal.span_singleton_le_span_singleton]
      exact ⟨(ur : Bp r p), rfl⟩
    · rw [Ideal.span_singleton_le_span_singleton]
      refine ⟨(ur⁻¹ : _), ?_⟩
      rw [mul_assoc, Units.mul_inv, mul_one]
  have ha_ge_1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    have hmem : polyToB r ℚ_[p] ((Polynomial.X - Polynomial.C (r.β p : ℚ_[p])) ^ b) ∈
        conductor r T p := by
      rw [hC_ab, ha0, pow_zero, one_mul]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hev0 := conductor_eval_eq_zero r T hTQ p (r.α_trans p) (fun d hd => (hd.2 p).1) hmem
    rw [evalAtB_polyToB, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hev0
    exact sub_ne_zero.mpr (α_ne_β r p) (eq_zero_of_pow_eq_zero hev0)
  have hb_ge_1 : 1 ≤ b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    have hmem : polyToB r ℚ_[p] ((Polynomial.X - Polynomial.C (r.α p : ℚ_[p])) ^ a) ∈
        conductor r T p := by
      rw [hC_ab, hb0, pow_zero, mul_one]
      exact Ideal.subset_span (Set.mem_singleton _)
    have hev0 := conductor_eval_eq_zero r T hTQ p (r.β_trans p) (fun d hd => (hd.2 p).2) hmem
    rw [evalAtB_polyToB, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hev0
    exact sub_ne_zero.mpr (α_ne_β r p).symm (eq_zero_of_pow_eq_zero hev0)
  have ha_lt_2 : a < 2 := by
    by_contra hge2
    have h2 : 2 ≤ a := by omega
    let q_poly : Polynomial ℚ_[p] :=
      (Polynomial.X - Polynomial.C (r.α p : ℚ_[p])) ^ (a - 2) *
        (Polynomial.X - Polynomial.C (r.β p : ℚ_[p])) ^ b
    have hq0 : q_poly ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
        (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
    have hC' : conductor r T p =
        Ideal.span {polyToB r ℚ_[p] ((Polynomial.X - Polynomial.C (r.α p : ℚ_[p])) ^ 2 * q_poly)} := by
      rw [hC_ab]
      congr 2
      have hpow : (Polynomial.X - Polynomial.C (r.α p : ℚ_[p])) ^ 2 *
          (Polynomial.X - Polynomial.C (r.α p : ℚ_[p])) ^ (a - 2) =
          (Polynomial.X - Polynomial.C (r.α p : ℚ_[p])) ^ a := by
        rw [← pow_add, Nat.add_sub_cancel' h2]
      dsimp only [q_poly]
      rw [← mul_assoc, hpow]
    exact no_sq_factor_in_conductor r T hTQ hseq_inf p (r.α p) (r.α_trans p)
      (fun d hd => (hd.2 p).1) (r.deriv_padic_α p) q_poly hq0 hC'
  have hb_lt_2 : b < 2 := by
    by_contra hge2
    have h2 : 2 ≤ b := by omega
    let q_poly : Polynomial ℚ_[p] :=
      (Polynomial.X - Polynomial.C (r.α p : ℚ_[p])) ^ a *
        (Polynomial.X - Polynomial.C (r.β p : ℚ_[p])) ^ (b - 2)
    have hq0 : q_poly ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
        (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
    have hC' : conductor r T p =
        Ideal.span {polyToB r ℚ_[p] ((Polynomial.X - Polynomial.C (r.β p : ℚ_[p])) ^ 2 * q_poly)} := by
      rw [hC_ab]
      congr 2
      have hpow : (Polynomial.X - Polynomial.C (r.β p : ℚ_[p])) ^ 2 *
          (Polynomial.X - Polynomial.C (r.β p : ℚ_[p])) ^ (b - 2) =
          (Polynomial.X - Polynomial.C (r.β p : ℚ_[p])) ^ b := by
        rw [← pow_add, Nat.add_sub_cancel' h2]
      dsimp only [q_poly]
      rw [mul_left_comm, hpow]
    exact no_sq_factor_in_conductor r T hTQ hseq_inf p (r.β p) (r.β_trans p)
      (fun d hd => (hd.2 p).2) (r.deriv_padic_β p) q_poly hq0 hC'
  have ha1 : a = 1 := by omega
  have hb1 : b = 1 := by omega
  rw [hC_ab, ha1, hb1, pow_one, pow_one]
  rfl
lemma β_sub_α_val_eq_zero (r : RealizationData) (p : ℕ) [Fact p.Prime] :
    ((r.β p : ℚ_[p]) - (r.α p : ℚ_[p])).valuation = 0 := by
  have hnonneg : 0 ≤ ((r.β p : ℚ_[p]) - (r.α p : ℚ_[p])).valuation := by
    have hsub : (r.β p : ℚ_[p]) - (r.α p : ℚ_[p]) = ((r.β p - r.α p : ℤ_[p]) : ℚ_[p]) := by
      simp
    rw [hsub, ← Padic.norm_le_one_iff_val_nonneg]
    exact (r.β p - r.α p).2
  have hle : ((r.β p : ℚ_[p]) - (r.α p : ℚ_[p])).valuation ≤ 0 := by
    by_contra hgt
    have hge1 : 1 ≤ ((r.β p : ℚ_[p]) - (r.α p : ℚ_[p])).valuation := by omega
    have hα_ge1 : 1 ≤ ((r.α p : ℚ_[p])).valuation := by
      rw [r.α_val p]; split_ifs <;> omega
    have hβ_ne : (r.β p : ℚ_[p]) ≠ 0 := by
      have := r.β_trans p Polynomial.X Polynomial.X_ne_zero
      simpa using this
    have hsum_eq : ((r.β p : ℚ_[p]) - (r.α p : ℚ_[p])) + (r.α p : ℚ_[p]) = (r.β p : ℚ_[p]) :=
      sub_add_cancel _ _
    have hmin := Padic.le_valuation_add (by rw [hsum_eq]; exact hβ_ne)
    rw [hsum_eq, r.β_val p] at hmin
    omega
  omega
lemma ratFuncMap_mul_mem_Tp (r : RealizationData) (T : Subring r.D)
    (hTQ : TQ r T = BQ r) (R : ℕ)
    (hseq_R : ∀ I : ℕ, ∃ i ≥ I, ∃ wp : WParam i, wp.a ≤ R ∧ wFunc r.F r.K i wp ∈ Tval r T)
    (m : ℕ) (hm_pos : 0 < m) (hmX : (m : RatFunc ℚ) * RatFunc.X ∈ Tval r T)
    (p : ℕ) [Fact p.Prime] {d : RatFunc ℚ} (hd : d ∈ r.D) :
    ratFuncMap ℚ_[p] ((m : RatFunc ℚ) * d) ∈ Tp r T p := by
  obtain ⟨zα, hzα⟩ := exists_padicInt_of_val_nonneg (hd.2 p).1
  obtain ⟨zβ, hzβ⟩ := exists_padicInt_of_val_nonneg (hd.2 p).2
  have hδ_ne : (r.β p : ℚ_[p]) - (r.α p : ℚ_[p]) ≠ 0 :=
    sub_ne_zero.mpr (α_ne_β r p).symm
  have hδinv_val : 0 ≤ (((r.β p : ℚ_[p]) - (r.α p : ℚ_[p]))⁻¹).valuation := by
    rw [Padic.valuation_inv, β_sub_α_val_eq_zero r p, neg_zero]
  obtain ⟨zinv, hzinv⟩ := exists_padicInt_of_val_nonneg hδinv_val
  let c1 : ℤ_[p] := zinv * (zβ - zα)
  let c0 : ℤ_[p] := zα - c1 * r.α p
  let lin : RatFunc ℚ_[p] :=
    (m : RatFunc ℚ_[p]) * (RatFunc.C (c0 : ℚ_[p]) + RatFunc.C (c1 : ℚ_[p]) * RatFunc.X)
  have hlin_Tp : lin ∈ Tp r T p := by
    have hmX_p : (m : RatFunc ℚ_[p]) * RatFunc.X ∈ Tp r T p := by
      have := ratFuncMap_mem_Tp r T p hmX
      rw [map_mul, map_natCast, ratFuncMap_X] at this
      exact this
    have hEq : lin = RatFunc.C (c0 : ℚ_[p]) * (m : RatFunc ℚ_[p]) +
        RatFunc.C (c1 : ℚ_[p]) * ((m : RatFunc ℚ_[p]) * RatFunc.X) := by
      unfold lin; ring
    rw [hEq]
    exact (Tp r T p).add_mem
      ((Tp r T p).mul_mem (padicInt_mem_Tp r T p c0) (natCast_ratFunc_mem_Tp r T p m))
      ((Tp r T p).mul_mem (padicInt_mem_Tp r T p c1) hmX_p)
  have hlin_Bp : lin ∈ Bp r p := Tp_le_Bp r T p lin hlin_Tp
  have hmd_BQ : (m : RatFunc ℚ) * d ∈ BQ r :=
    (BQ r).mul_mem (natCast_mem (BQ r) m) (D_le_B r hd)
  let diffB : Bp r p :=
    ⟨ratFuncMap ℚ_[p] ((m : RatFunc ℚ) * d), ratFuncMap_mem_subalgebraSpan ℚ_[p] hmd_BQ⟩ -
      ⟨lin, hlin_Bp⟩
  have hlin_poly : (⟨lin, hlin_Bp⟩ : Bp r p) =
      polyToB r ℚ_[p] (Polynomial.C (m : ℚ_[p]) *
        (Polynomial.C (c0 : ℚ_[p]) + Polynomial.C (c1 : ℚ_[p]) * Polynomial.X)) := by
    apply Subtype.ext
    change lin = algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) _
    rw [map_mul, map_add, map_mul]
    have hCm : algebraMap (Polynomial ℚ_[p]) (RatFunc ℚ_[p]) (Polynomial.C (m : ℚ_[p])) =
        (m : RatFunc ℚ_[p]) := by
      change RatFunc.C (m : ℚ_[p]) = _
      exact map_natCast RatFunc.C m
    rw [hCm]
    rfl
  have hevα : evalAtB r ℚ_[p] (r.α p : ℚ_[p])
      (fun j => r.α_trans p (r.F j) (r.F_monic j).ne_zero) diffB = 0 := by
    dsimp only [diffB]
    rw [map_sub, evalAtB_ratFuncMap_eq_evalTrans r p (r.α_trans p) hmd_BQ, hlin_poly,
      evalAtB_polyToB, map_mul, map_natCast, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_X, ← hzα]
    dsimp only [c0]
    rw [PadicInt.coe_sub, PadicInt.coe_mul]
    ring
  have hevβ : evalAtB r ℚ_[p] (r.β p : ℚ_[p])
      (fun j => r.β_trans p (r.F j) (r.F_monic j).ne_zero) diffB = 0 := by
    dsimp only [diffB]
    rw [map_sub, evalAtB_ratFuncMap_eq_evalTrans r p (r.β_trans p) hmd_BQ, hlin_poly,
      evalAtB_polyToB, map_mul, map_natCast, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_X, ← hzβ]
    have hc_eq : (c0 : ℚ_[p]) + (c1 : ℚ_[p]) * (r.β p : ℚ_[p]) = (zβ : ℚ_[p]) := by
      dsimp only [c0, c1]
      rw [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_sub, hzinv]
      have : (zα : ℚ_[p]) - ((r.β p : ℚ_[p]) - (r.α p : ℚ_[p]))⁻¹ * ((zβ : ℚ_[p]) - (zα : ℚ_[p])) *
            (r.α p : ℚ_[p]) +
          ((r.β p : ℚ_[p]) - (r.α p : ℚ_[p]))⁻¹ * ((zβ : ℚ_[p]) - (zα : ℚ_[p])) *
            (r.β p : ℚ_[p]) =
          (zα : ℚ_[p]) + (((r.β p : ℚ_[p]) - (r.α p : ℚ_[p]))⁻¹ *
            ((r.β p : ℚ_[p]) - (r.α p : ℚ_[p]))) * ((zβ : ℚ_[p]) - (zα : ℚ_[p])) := by ring
      rw [this, inv_mul_cancel₀ hδ_ne, one_mul]
      ring
    rw [hc_eq, sub_self]
  have hdiff_C : diffB ∈ conductor r T p := by
    rw [lemma_6_3_conductor_eq_Lp r T hTQ R hseq_R m hm_pos hmX p]
    exact mem_span_Lp_of_eval_zero r p diffB hevα hevβ
  have hdiff_Tp : diffB.1 ∈ Tp r T p := mem_Tp_of_mem_conductor r T p hdiff_C
  have hEq : ratFuncMap ℚ_[p] ((m : RatFunc ℚ) * d) = diffB.1 + lin := by
    change _ = (ratFuncMap ℚ_[p] ((m : RatFunc ℚ) * d) - lin) + lin
    ring
  rw [hEq]
  exact (Tp r T p).add_mem hdiff_Tp hlin_Tp
lemma linearIndependent_rat_of_int {ι : Type*} {e : ι → RatFunc ℚ}
    (he : LinearIndependent ℤ e) : LinearIndependent ℚ e := by
  rw [linearIndependent_iff']
  intro s q hsum i hi
  let D : ℕ := ∏ j ∈ s, (q j).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ => (q j).pos
  have hDq_int : ∀ j ∈ s, ∃ a : ℤ, (D : ℚ) * q j = (a : ℚ) := by
    intro j hj
    rcases Finset.dvd_prod_of_mem (fun k => (q k).den) hj with ⟨M, hM⟩
    refine ⟨(M : ℤ) * (q j).num, ?_⟩
    dsimp only [D]
    rw [hM, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]
    push_cast
    ring
  choose a ha using hDq_int
  classical
  have hsumZ : ∑ j ∈ s, (if hj : j ∈ s then a j hj else 0) • e j = 0 := by
    have hmul := congr_arg ((D : RatFunc ℚ) * ·) hsum
    rw [mul_zero, Finset.mul_sum] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [dif_pos hj, zsmul_eq_mul, Algebra.smul_def, ← mul_assoc]
    congr 1
    have hD_alg : (D : RatFunc ℚ) = algebraMap ℚ (RatFunc ℚ) (D : ℚ) := by simp
    have ha_alg : ((a j hj : ℤ) : RatFunc ℚ) = algebraMap ℚ (RatFunc ℚ) (a j hj : ℚ) := by simp
    rw [hD_alg, ha_alg, ← map_mul, ha j hj]
  have ha0 := (linearIndependent_iff'.mp he) s (fun j => if hj : j ∈ s then a j hj else 0) hsumZ i hi
  rw [dif_pos hi] at ha0
  have hDq0 : (D : ℚ) * q i = 0 := by rw [ha i hi, ha0, Int.cast_zero]
  exact (mul_eq_zero.mp hDq0).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos))
lemma not_dvd_den_of_padicInt {p : ℕ} [Fact p.Prime] {q : ℚ} {z : ℤ_[p]}
    (hqz : algebraMap ℚ ℚ_[p] q = (z : ℚ_[p])) : ¬ (p ∣ q.den) := by
  intro hdvd
  have hval_nonneg : 0 ≤ (algebraMap ℚ ℚ_[p] q).valuation := by
    rw [hqz, ← Padic.norm_le_one_iff_val_nonneg]
    exact z.2
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hndvd_num : ¬ (p ∣ q.num.natAbs) := by
    intro hpn
    have hp1 : p ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd hpn hdvd
    exact (Fact.out : p.Prime).not_dvd_one hp1
  have hnum_ne : q.num ≠ 0 := by
    intro h0
    rw [h0, Int.natAbs_zero] at hndvd_num
    exact hndvd_num (dvd_zero p)
  have hden_ne : q.den ≠ 0 := Nat.ne_of_gt q.pos
  have hq_div : algebraMap ℚ ℚ_[p] q = (q.num : ℚ_[p]) / (q.den : ℚ_[p]) := by
    have h1 : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    conv_lhs => rw [h1]
    rw [map_div₀, map_intCast, map_natCast]
  have hnum_padic_ne : (q.num : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hnum_ne
  have hden_padic_ne : (q.den : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hden_ne
  rw [hq_div, valuation_div_padic hnum_padic_ne hden_padic_ne,
    Padic.valuation_intCast, Padic.valuation_natCast] at hval_nonneg
  have hv_num : padicValInt p q.num = 0 := by
    rw [padicValInt, padicValNat.eq_zero_of_not_dvd hndvd_num]
  have hv_den : 1 ≤ padicValNat p q.den :=
    one_le_padicValNat_of_dvd hden_ne hdvd
  omega
lemma exists_coprime_mul_mem_Tval (r : RealizationData) (T : Subring r.D)
    (p : ℕ) [Fact p.Prime] {f : RatFunc ℚ} (hf : ratFuncMap ℚ_[p] f ∈ Tp r T p) :
    ∃ u : ℕ, ¬ (p ∣ u) ∧ (u : RatFunc ℚ) * f ∈ Tval r T := by
  obtain ⟨s, hs, z, hsum⟩ := mem_Tp_exists_finset r T p hf
  let L : Submodule ℤ (RatFunc ℚ) := Submodule.span ℤ (s : Set (RatFunc ℚ))
  have hL_le : ∀ x ∈ L, x ∈ Tval r T := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem u hu => exact hs u hu
    | zero => exact (Tval r T).zero_mem
    | add u v _ _ ihu ihv => exact (Tval r T).add_mem ihu ihv
    | smul a u _ ihu =>
      rw [zsmul_eq_mul]
      exact (Tval r T).mul_mem (intCast_mem (Tval r T) a) ihu
  have hL_fin : Module.Finite ℤ L :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span s.finite_toSet)
  have hL_free : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ L
  let ι := Module.Free.ChooseBasisIndex ℤ L
  let e : ι → RatFunc ℚ := fun j => (b j : RatFunc ℚ)
  have he_T : ∀ j : ι, e j ∈ Tval r T := fun j => hL_le (b j).1 (b j).2
  have he_Z : LinearIndependent ℤ e :=
    b.linearIndependent.map' L.subtype L.ker_subtype
  have he_Q : LinearIndependent ℚ e := linearIndependent_rat_of_int he_Z
  have ht_exp : ∀ t (ht : t ∈ s),
      t = ∑ j : ι, ((b.repr ⟨t, Submodule.subset_span ht⟩ j : ℤ) : RatFunc ℚ) * e j := by
    intro t ht
    have hrep := b.sum_repr ⟨t, Submodule.subset_span ht⟩
    have hval := congr_arg Subtype.val hrep
    rw [AddSubmonoidClass.coe_finsetSum] at hval
    change ∑ j : ι, ((b.repr ⟨t, Submodule.subset_span ht⟩ j : ℤ) • (b j : L) : RatFunc ℚ) = t at hval
    exact hval.symm.trans (Finset.sum_congr rfl fun j _ => zsmul_eq_mul _ _)
  classical
  let z' : ι → ℤ_[p] := fun j =>
    ∑ t ∈ s, z t * (if ht : t ∈ s then (b.repr ⟨t, Submodule.subset_span ht⟩ j : ℤ_[p]) else 0)
  have hcoe_sum : ∀ (u : Finset (RatFunc ℚ)) (g : RatFunc ℚ → ℤ_[p]),
      ((∑ x ∈ u, g x : ℤ_[p]) : ℚ_[p]) = ∑ x ∈ u, (g x : ℚ_[p]) := by
    intro u g
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PadicInt.coe_add, ih]
  have hrel : ratFuncMap ℚ_[p] f = ∑ j : ι, RatFunc.C (z' j : ℚ_[p]) * ratFuncMap ℚ_[p] (e j) := by
    rw [hsum]
    have hstep1 : ∑ t ∈ s, RatFunc.C (z t : ℚ_[p]) * ratFuncMap ℚ_[p] t =
        ∑ t ∈ s, ∑ j : ι, RatFunc.C ((z t *
          (if ht : t ∈ s then (b.repr ⟨t, Submodule.subset_span ht⟩ j : ℤ_[p]) else 0) : ℤ_[p]) :
            ℚ_[p]) * ratFuncMap ℚ_[p] (e j) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      conv_lhs => arg 2; rw [ht_exp t ht]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dif_pos ht, map_mul, map_intCast, PadicInt.coe_mul, PadicInt.coe_intCast, map_mul,
        map_intCast, mul_assoc]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    dsimp only [z']
    rw [hcoe_sum, map_sum]
  obtain ⟨q, hfq, hqz⟩ := descent_unique_coeffs ℚ_[p] he_Q (fun j => (z' j : ℚ_[p])) f hrel
  let u : ℕ := ∏ j : ι, (q j).den
  have hndvd_u : ¬ (p ∣ u) := by
    intro hdvd
    have hprime : Prime p := Nat.prime_iff.mp (Fact.out : p.Prime)
    obtain ⟨j, _, hj⟩ := (hprime.dvd_finsetProd_iff _).mp hdvd
    exact not_dvd_den_of_padicInt (hqz j) hj
  refine ⟨u, hndvd_u, ?_⟩
  rw [hfq, Finset.mul_sum]
  refine (Tval r T).sum_mem fun j _ => ?_
  rcases Finset.dvd_prod_of_mem (fun k : ι => (q k).den) (Finset.mem_univ j) with ⟨M, hM⟩
  have hterm : (u : RatFunc ℚ) * (RatFunc.C (q j) * e j) =
      (((M : ℤ) * (q j).num : ℤ) : RatFunc ℚ) * e j := by
    rw [← mul_assoc]
    congr 1
    have h1 : (u : RatFunc ℚ) = RatFunc.C (u : ℚ) := by simp
    have h2 : (((M : ℤ) * (q j).num : ℤ) : RatFunc ℚ) =
        RatFunc.C (((M : ℤ) * (q j).num : ℤ) : ℚ) := by simp
    rw [h1, h2, ← map_mul]
    congr 1
    dsimp only [u]
    rw [hM, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]
    push_cast
    ring
  rw [hterm]
  exact (Tval r T).mul_mem (intCast_mem (Tval r T) _) (he_T j)
end A2
theorem exists_conductor_of_seq (r : RealizationData) (T : Subring r.D)
    (R : ℕ)
    (hseq : ∀ I : ℕ, ∃ i ≥ I, ∃ wp : WParam i,
      wp.a ≤ R ∧ ∃ hw : wFunc r.F r.K i wp ∈ r.D, (⟨wFunc r.F r.K i wp, hw⟩ : r.D) ∈ T) :
    ∃ m : ℕ, 0 < m ∧ ∀ d : r.D,
      (⟨(m : RatFunc ℚ) * (d : RatFunc ℚ), r.D.mul_mem (natCast_mem r.D m) d.2⟩ : r.D) ∈ T := by
  have hseq_R : ∀ I : ℕ, ∃ i ≥ I, ∃ wp : WParam i,
      wp.a ≤ R ∧ wFunc r.F r.K i wp ∈ A2.Tval r T := by
    intro I
    obtain ⟨i, hi, wp, hwa, hw, hwT⟩ := hseq I
    exact ⟨i, hi, wp, hwa, (A2.mem_Tval_iff r T _).mpr ⟨hw, hwT⟩⟩
  have hseq_inf : ∀ I : ℕ, ∃ i ≥ I, ∃ wp : WParam i, wFunc r.F r.K i wp ∈ A2.Tval r T := by
    intro I
    obtain ⟨i, hi, wp, _, hwT⟩ := hseq_R I
    exact ⟨i, hi, wp, hwT⟩
  have hTQ : A2.TQ r T = A2.BQ r := A2.prop_6_2_TQ_eq_BQ r T hseq_inf
  have hX_BQ : (RatFunc.X : RatFunc ℚ) ∈ A2.BQ r :=
    Subring.subset_closure (Or.inl ⟨Polynomial.X, rfl⟩)
  have hX_TQ : (RatFunc.X : RatFunc ℚ) ∈ A2.TQ r T := by rw [hTQ]; exact hX_BQ
  obtain ⟨m, hm_pos, hmX⟩ := hX_TQ
  refine ⟨m, hm_pos, fun d => ?_⟩
  let f : RatFunc ℚ := (m : RatFunc ℚ) * (d : RatFunc ℚ)
  suffices hfT : f ∈ A2.Tval r T by
    rcases (A2.mem_Tval_iff r T f).mp hfT with ⟨_, hmem⟩
    exact hmem
  have hf_BQ : f ∈ A2.BQ r := (A2.BQ r).mul_mem (natCast_mem (A2.BQ r) m) (A2.D_le_B r d.2)
  have hf_TQ : f ∈ A2.TQ r T := by rw [hTQ]; exact hf_BQ
  obtain ⟨N, hN_pos, hNf⟩ := hf_TQ
  let I : Ideal ℤ :=
    { carrier := {a : ℤ | (a : RatFunc ℚ) * f ∈ A2.Tval r T}
      add_mem' := fun {a b} ha hb => by
        change ((a + b : ℤ) : RatFunc ℚ) * f ∈ A2.Tval r T
        rw [Int.cast_add, add_mul]
        exact (A2.Tval r T).add_mem ha hb
      zero_mem' := by
        change ((0 : ℤ) : RatFunc ℚ) * f ∈ A2.Tval r T
        rw [Int.cast_zero, zero_mul]
        exact (A2.Tval r T).zero_mem
      smul_mem' := fun c {a} ha => by
        change ((c * a : ℤ) : RatFunc ℚ) * f ∈ A2.Tval r T
        rw [Int.cast_mul, mul_assoc]
        exact (A2.Tval r T).mul_mem (intCast_mem (A2.Tval r T) c) ha }
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal I).principal
  let g0 : ℕ := g.natAbs
  have hN_mem : (N : ℤ) ∈ I := by
    change ((N : ℤ) : RatFunc ℚ) * f ∈ A2.Tval r T
    simpa using hNf
  have hg0_dvd_N : g0 ∣ N := by
    rw [hg, Ideal.mem_span_singleton] at hN_mem
    rcases hN_mem with ⟨k, hk⟩
    have := congr_arg Int.natAbs hk
    rw [Int.natAbs_natCast, Int.natAbs_mul] at this
    exact ⟨k.natAbs, this⟩
  have hg0_ne : g0 ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.ne_of_gt hN_pos) hg0_dvd_N
  have hg0_eq_1 : g0 = 1 := by
    by_contra hne1
    obtain ⟨p, hp, hpg0⟩ := Nat.exists_prime_and_dvd hne1
    have : Fact p.Prime := ⟨hp⟩
    have hfp : ratFuncMap ℚ_[p] f ∈ A2.Tp r T p :=
      A2.ratFuncMap_mul_mem_Tp r T hTQ R hseq_R m hm_pos hmX p d.2
    obtain ⟨u, hndvd_u, huf⟩ := A2.exists_coprime_mul_mem_Tval r T p hfp
    have hu_mem : (u : ℤ) ∈ I := by
      change ((u : ℤ) : RatFunc ℚ) * f ∈ A2.Tval r T
      simpa using huf
    rw [hg, Ideal.mem_span_singleton] at hu_mem
    rcases hu_mem with ⟨k, hk⟩
    have hg0_dvd_u : g0 ∣ u := by
      have := congr_arg Int.natAbs hk
      rw [Int.natAbs_natCast, Int.natAbs_mul] at this
      exact ⟨k.natAbs, this⟩
    exact hndvd_u (dvd_trans hpg0 hg0_dvd_u)
  have h1_mem : (1 : ℤ) ∈ I := by
    rw [hg, Ideal.mem_span_singleton]
    dsimp only [g0] at hg0_eq_1
    rcases Int.natAbs_eq g with h | h
    · exact ⟨1, by rw [h, hg0_eq_1]; simp⟩
    · exact ⟨-1, by rw [h, hg0_eq_1]; simp⟩
  change ((1 : ℤ) : RatFunc ℚ) * f ∈ A2.Tval r T at h1_mem
  simpa using h1_mem
end OMA.P_arxiv_2611_31549

namespace OMA.P_arxiv_2611_31549
namespace A1
open Polynomial RatFunc
lemma le_nthPrime (j : ℕ) : j ≤ nthPrime j := nthPrime_strictMono.id_le j
lemma ne_zero_of_dvd {R : Type*} [CommRing R] {x y : R} (hx : x ≠ 0) (hyx : y ∣ x) : y ≠ 0 := by
  intro h0
  rw [h0, zero_dvd_iff] at hyx
  exact hx hyx
lemma algebraMap_ne_zero {P : Polynomial ℚ} (hP : P ≠ 0) :
    algebraMap (Polynomial ℚ) (RatFunc ℚ) P ≠ 0 := by
  rw [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ))]
  exact hP
lemma algebraMap_eq_zero_iff {P : Polynomial ℚ} :
    algebraMap (Polynomial ℚ) (RatFunc ℚ) P = 0 ↔ P = 0 :=
  map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ))
lemma ratFunc_C_eq_algebraMap (c : ℚ) :
    (RatFunc.C c : RatFunc ℚ) = algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C c) := rfl
lemma ratFunc_C_ne_zero {c : ℚ} (hc : c ≠ 0) : (RatFunc.C c : RatFunc ℚ) ≠ 0 := by
  rw [ratFunc_C_eq_algebraMap]
  exact algebraMap_ne_zero (Polynomial.C_ne_zero.mpr hc)
lemma ordPoly_zero (h : Polynomial ℚ) : ordPoly h 0 = 0 := by
  simp [ordPoly]
lemma ordPoly_div_algebraMap {h P Q : Polynomial ℚ} (hh : Irreducible h)
    (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ordPoly h (algebraMap (Polynomial ℚ) (RatFunc ℚ) P /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) Q) =
      (multiplicity h P : ℤ) - (multiplicity h Q : ℤ) := by
  set f : RatFunc ℚ := algebraMap (Polynomial ℚ) (RatFunc ℚ) P /
    algebraMap (Polynomial ℚ) (RatFunc ℚ) Q
  have hf : f ≠ 0 := div_ne_zero (algebraMap_ne_zero hP) (algebraMap_ne_zero hQ)
  have hnum : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have hden : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have heq_rf : algebraMap (Polynomial ℚ) (RatFunc ℚ) (f.num * Q) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (P * f.denom) := by
    have h1 := RatFunc.num_div_denom f
    rw [map_mul, map_mul]
    have h2 : algebraMap (Polynomial ℚ) (RatFunc ℚ) f.num /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) f.denom =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) P /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) Q := h1
    have hden' := algebraMap_ne_zero hden
    have hQ' := algebraMap_ne_zero hQ
    field_simp [hden', hQ'] at h2
    rw [h2, mul_comm]
  have heq : f.num * Q = P * f.denom :=
    IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) heq_rf
  have hhp : Prime h := hh.prime
  have hm1 := multiplicity_mul hhp (FiniteMultiplicity.of_prime_left hhp (mul_ne_zero hnum hQ))
  have hm2 := multiplicity_mul hhp (FiniteMultiplicity.of_prime_left hhp (mul_ne_zero hP hden))
  have hm : multiplicity h f.num + multiplicity h Q =
      multiplicity h P + multiplicity h f.denom := by
    rw [← hm1, heq, hm2]
  simp only [ordPoly, hf, ↓reduceIte]
  omega
lemma ordPoly_algebraMap {h P : Polynomial ℚ} (hh : Irreducible h) (hP : P ≠ 0) :
    ordPoly h (algebraMap (Polynomial ℚ) (RatFunc ℚ) P) = (multiplicity h P : ℤ) := by
  have h1 := ordPoly_div_algebraMap hh hP one_ne_zero
  rw [map_one, div_one] at h1
  have hmult1 : multiplicity h (1 : Polynomial ℚ) = 0 := by
    rw [multiplicity_eq_zero]
    intro hdvd
    exact hh.not_isUnit (isUnit_of_dvd_one hdvd)
  rw [hmult1] at h1
  simpa using h1
lemma ordPoly_one {h : Polynomial ℚ} (hh : Irreducible h) : ordPoly h 1 = 0 := by
  have h1 := ordPoly_algebraMap hh (one_ne_zero (α := Polynomial ℚ))
  rw [map_one] at h1
  have hmult1 : multiplicity h (1 : Polynomial ℚ) = 0 := by
    rw [multiplicity_eq_zero]
    intro hdvd
    exact hh.not_isUnit (isUnit_of_dvd_one hdvd)
  rw [hmult1] at h1
  simpa using h1
lemma ordPoly_C {h : Polynomial ℚ} (hh : Irreducible h) {c : ℚ} (hc : c ≠ 0) :
    ordPoly h (RatFunc.C c) = 0 := by
  rw [ratFunc_C_eq_algebraMap, ordPoly_algebraMap hh (Polynomial.C_ne_zero.mpr hc)]
  have hmult : multiplicity h (Polynomial.C c) = 0 := by
    rw [multiplicity_eq_zero]
    intro hdvd
    have hu : IsUnit (Polynomial.C c) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
    exact hh.not_isUnit (isUnit_of_dvd_unit hdvd hu)
  simp [hmult]
lemma ordPoly_mul {h : Polynomial ℚ} (hh : Irreducible h) {f g : RatFunc ℚ}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    ordPoly h (f * g) = ordPoly h f + ordPoly h g := by
  have hfn : f.num ≠ 0 := RatFunc.num_ne_zero hf
  have hfd : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hgn : g.num ≠ 0 := RatFunc.num_ne_zero hg
  have hgd : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hfg : f * g = algebraMap (Polynomial ℚ) (RatFunc ℚ) (f.num * g.num) /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (f.denom * g.denom) := by
    rw [map_mul, map_mul, ← div_mul_div_comm, RatFunc.num_div_denom, RatFunc.num_div_denom]
  rw [hfg, ordPoly_div_algebraMap hh (mul_ne_zero hfn hgn) (mul_ne_zero hfd hgd)]
  have hhp : Prime h := hh.prime
  rw [multiplicity_mul hhp (FiniteMultiplicity.of_prime_left hhp (mul_ne_zero hfn hgn)),
      multiplicity_mul hhp (FiniteMultiplicity.of_prime_left hhp (mul_ne_zero hfd hgd))]
  simp only [ordPoly, hf, hg, ↓reduceIte]
  push_cast
  ring
lemma ordPoly_neg {h : Polynomial ℚ} (hh : Irreducible h) (f : RatFunc ℚ) :
    ordPoly h (-f) = ordPoly h f := by
  by_cases hf : f = 0
  · simp [hf]
  · have hm1 : RatFunc.C (-1 : ℚ) = (-1 : RatFunc ℚ) := by rw [map_neg, map_one]
    rw [show -f = RatFunc.C (-1 : ℚ) * f by rw [hm1]; ring,
        ordPoly_mul hh (ratFunc_C_ne_zero (by norm_num)) hf,
        ordPoly_C hh (by norm_num), zero_add]
lemma ordPoly_inv {h : Polynomial ℚ} (hh : Irreducible h) {f : RatFunc ℚ} (hf : f ≠ 0) :
    ordPoly h f⁻¹ = -ordPoly h f := by
  have h1 : ordPoly h (f⁻¹ * f) = ordPoly h f⁻¹ + ordPoly h f :=
    ordPoly_mul hh (inv_ne_zero hf) hf
  rw [inv_mul_cancel₀ hf, ordPoly_one hh] at h1
  omega
lemma ordPoly_div {h : Polynomial ℚ} (hh : Irreducible h) {f g : RatFunc ℚ}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    ordPoly h (f / g) = ordPoly h f - ordPoly h g := by
  rw [div_eq_mul_inv, ordPoly_mul hh hf (inv_ne_zero hg), ordPoly_inv hh hg]
  ring
lemma ordPoly_pow {h : Polynomial ℚ} (hh : Irreducible h) {f : RatFunc ℚ}
    (hf : f ≠ 0) (n : ℕ) :
    ordPoly h (f ^ n) = (n : ℤ) * ordPoly h f := by
  induction n with
  | zero => simp [ordPoly_one hh]
  | succ n ih =>
    rw [pow_succ, ordPoly_mul hh (pow_ne_zero n hf) hf, ih]
    push_cast
    ring
lemma ordPoly_zpow {h : Polynomial ℚ} (hh : Irreducible h) {f : RatFunc ℚ}
    (hf : f ≠ 0) (k : ℤ) :
    ordPoly h (f ^ k) = k * ordPoly h f := by
  cases k with
  | ofNat n =>
    simpa using ordPoly_pow hh hf n
  | negSucc n =>
    rw [zpow_negSucc, ordPoly_inv hh (pow_ne_zero _ hf), ordPoly_pow hh hf, Int.negSucc_eq]
    push_cast
    ring
lemma ordPoly_prod {ι : Type*} {h : Polynomial ℚ} (hh : Irreducible h)
    (s : Finset ι) (g : ι → RatFunc ℚ) (hg : ∀ x ∈ s, g x ≠ 0) :
    ordPoly h (∏ x ∈ s, g x) = ∑ x ∈ s, ordPoly h (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ordPoly_one hh]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hga : g a ≠ 0 := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ x ∈ s, g x ≠ 0 := fun x hx => hg x (Finset.mem_insert_of_mem hx)
    have hps : (∏ x ∈ s, g x) ≠ 0 := Finset.prod_ne_zero_iff.mpr hgs
    rw [ordPoly_mul hh hga hps, ih hgs]
lemma ordPoly_monic_irred {h h' : Polynomial ℚ}
    (hhm : h.Monic) (hhi : Irreducible h) (hh'm : h'.Monic) (hh'i : Irreducible h') :
    ordPoly h (algebraMap (Polynomial ℚ) (RatFunc ℚ) h') = if h = h' then 1 else 0 := by
  rw [ordPoly_algebraMap hhi hh'm.ne_zero]
  by_cases heq : h = h'
  · subst heq
    simp [multiplicity_self]
  · simp only [heq, ↓reduceIte]
    have hndvd : ¬ h ∣ h' := by
      intro hdvd
      rcases hh'i.dvd_iff.mp hdvd with hu | hassoc
      · exact hhi.not_isUnit hu
      · exact heq (Polynomial.eq_of_monic_of_associated hhm hh'm hassoc.symm)
    simp [multiplicity_eq_zero.mpr hndvd]
lemma ordPoly_nonneg_iff_not_dvd_denom {h : Polynomial ℚ} (hh : Irreducible h)
    {f : RatFunc ℚ} (hf : f ≠ 0) :
    0 ≤ ordPoly h f ↔ ¬ h ∣ f.denom := by
  simp only [ordPoly, hf, ↓reduceIte]
  have hcop : IsCoprime f.num f.denom := RatFunc.isCoprime_num_denom f
  constructor
  · intro hnn hdvd
    have hndvd_num : ¬ h ∣ f.num := by
      intro hnum
      obtain ⟨a, b, hab⟩ := hcop
      have h1 : h ∣ 1 := by
        rw [← hab]
        exact dvd_add (dvd_mul_of_dvd_right hnum a) (dvd_mul_of_dvd_right hdvd b)
      exact hh.not_isUnit (isUnit_of_dvd_one h1)
    have hm_num : multiplicity h f.num = 0 := multiplicity_eq_zero.mpr hndvd_num
    have hm_den : multiplicity h f.denom ≠ 0 := mt multiplicity_eq_zero.mp (not_not.mpr hdvd)
    omega
  · intro hndvd
    have hm_den : multiplicity h f.denom = 0 := multiplicity_eq_zero.mpr hndvd
    omega
lemma ordPoly_eq_zero_iff {h : Polynomial ℚ} (hh : Irreducible h)
    {f : RatFunc ℚ} (hf : f ≠ 0) :
    ordPoly h f = 0 ↔ ¬ h ∣ f.num ∧ ¬ h ∣ f.denom := by
  simp only [ordPoly, hf, ↓reduceIte]
  have hcop : IsCoprime f.num f.denom := RatFunc.isCoprime_num_denom f
  constructor
  · intro h0
    have heq : multiplicity h f.num = multiplicity h f.denom := by omega
    by_cases hdn : h ∣ f.num
    · have hmn : multiplicity h f.num ≠ 0 := mt multiplicity_eq_zero.mp (not_not.mpr hdn)
      have hmd : multiplicity h f.denom ≠ 0 := by omega
      have hdd : h ∣ f.denom := by
        by_contra hnd
        exact hmd (multiplicity_eq_zero.mpr hnd)
      obtain ⟨a, b, hab⟩ := hcop
      have h1 : h ∣ 1 := by
        rw [← hab]
        exact dvd_add (dvd_mul_of_dvd_right hdn a) (dvd_mul_of_dvd_right hdd b)
      exact False.elim (hh.not_isUnit (isUnit_of_dvd_one h1))
    · have hmn : multiplicity h f.num = 0 := multiplicity_eq_zero.mpr hdn
      have hmd : multiplicity h f.denom = 0 := by omega
      exact ⟨hdn, multiplicity_eq_zero.mp hmd⟩
  · rintro ⟨hdn, hdd⟩
    rw [multiplicity_eq_zero.mpr hdn, multiplicity_eq_zero.mpr hdd]
    simp
lemma ordPoly_add_nonneg {h : Polynomial ℚ} (hh : Irreducible h) {x y : RatFunc ℚ}
    (hx : 0 ≤ ordPoly h x) (hy : 0 ≤ ordPoly h y) :
    0 ≤ ordPoly h (x + y) := by
  by_cases hxy : x + y = 0
  · simp [hxy, ordPoly_zero]
  by_cases hx0 : x = 0
  · simpa [hx0] using hy
  by_cases hy0 : y = 0
  · simpa [hy0] using hx
  have hxd : ¬ h ∣ x.denom := (ordPoly_nonneg_iff_not_dvd_denom hh hx0).mp hx
  have hyd : ¬ h ∣ y.denom := (ordPoly_nonneg_iff_not_dvd_denom hh hy0).mp hy
  have hsum : x + y =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (x.num * y.denom + y.num * x.denom) /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (x.denom * y.denom) := by
    have hxd' := algebraMap_ne_zero (RatFunc.denom_ne_zero x)
    have hyd' := algebraMap_ne_zero (RatFunc.denom_ne_zero y)
    conv_lhs => rw [← RatFunc.num_div_denom x, ← RatFunc.num_div_denom y]
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp [hxd', hyd']
  have hnum_ne : x.num * y.denom + y.num * x.denom ≠ 0 := by
    intro h0
    apply hxy
    rw [hsum, h0, map_zero, zero_div]
  have hden_ne : x.denom * y.denom ≠ 0 :=
    mul_ne_zero (RatFunc.denom_ne_zero x) (RatFunc.denom_ne_zero y)
  rw [hsum, ordPoly_div_algebraMap hh hnum_ne hden_ne]
  have hnd : ¬ h ∣ x.denom * y.denom := fun hd =>
    (hh.prime.dvd_or_dvd hd).elim hxd hyd
  rw [multiplicity_eq_zero.mpr hnd]
  omega
lemma finite_monic_irred_dvd {P : Polynomial ℚ} (hP : P ≠ 0) :
    {h : Polynomial ℚ | h.Monic ∧ Irreducible h ∧ h ∣ P}.Finite := by
  classical
  have hsub : {h : Polynomial ℚ | h.Monic ∧ Irreducible h ∧ h ∣ P} ⊆
      (UniqueFactorizationMonoid.normalizedFactors P).toFinset := by
    intro h ⟨hhm, hhi, hdvd⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    obtain ⟨q, hq_mem, hq_assoc⟩ :=
      UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hP hhi hdvd
    have hq_norm : normalize q = q :=
      UniqueFactorizationMonoid.normalize_normalized_factor q hq_mem
    have hq_monic : q.Monic := by
      have hne : q ≠ 0 :=
        (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq_mem).ne_zero
      rw [← hq_norm]
      exact Polynomial.monic_normalize hne
    have heq : h = q := Polynomial.eq_of_monic_of_associated hhm hq_monic hq_assoc
    rwa [heq]
  exact Set.Finite.subset (Finset.finite_toSet _) hsub
lemma finite_ordPoly_ne_zero (f : RatFunc ℚ) :
    {h : Polynomial ℚ | h.Monic ∧ Irreducible h ∧ ordPoly h f ≠ 0}.Finite := by
  by_cases hf : f = 0
  · simp [hf, ordPoly_zero]
  · have hP : f.num * f.denom ≠ 0 :=
      mul_ne_zero (RatFunc.num_ne_zero hf) (RatFunc.denom_ne_zero f)
    refine (finite_monic_irred_dvd hP).subset ?_
    intro h ⟨hhm, hhi, hne⟩
    refine ⟨hhm, hhi, ?_⟩
    have hnot : ¬ (¬ h ∣ f.num ∧ ¬ h ∣ f.denom) := by
      rwa [← ordPoly_eq_zero_iff hhi hf]
    by_cases h1 : h ∣ f.num
    · exact dvd_mul_of_dvd_left h1 f.denom
    · have h2 : h ∣ f.denom := by tauto
      exact dvd_mul_of_dvd_right h2 f.num
lemma evalTrans_eq_zero_iff {p : ℕ} [Fact p.Prime] {γ : ℚ_[p]}
    (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0) {f : RatFunc ℚ} :
    evalTrans hγ f = 0 ↔ f = 0 :=
  map_eq_zero_iff _ (evalTrans hγ).injective
lemma evalTrans_ne_zero {p : ℕ} [Fact p.Prime] {γ : ℚ_[p]}
    (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0) {f : RatFunc ℚ}
    (hf : f ≠ 0) : evalTrans hγ f ≠ 0 :=
  mt (evalTrans_eq_zero_iff hγ).mp hf
lemma valTrans_one {p : ℕ} [Fact p.Prime] {γ : ℚ_[p]}
    (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0) :
    valTrans hγ 1 = 0 := by
  simp [valTrans]
lemma valTrans_mul {p : ℕ} [Fact p.Prime] {γ : ℚ_[p]}
    (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0)
    {f g : RatFunc ℚ} (hf : f ≠ 0) (hg : g ≠ 0) :
    valTrans hγ (f * g) = valTrans hγ f + valTrans hγ g := by
  simp only [valTrans, map_mul]
  exact Padic.valuation_mul (evalTrans_ne_zero hγ hf) (evalTrans_ne_zero hγ hg)
lemma valTrans_inv {p : ℕ} [Fact p.Prime] {γ : ℚ_[p]}
    (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0)
    {f : RatFunc ℚ} (hf : f ≠ 0) :
    valTrans hγ f⁻¹ = -valTrans hγ f := by
  have h1 := valTrans_mul hγ (inv_ne_zero hf) hf
  rw [inv_mul_cancel₀ hf, valTrans_one] at h1
  omega
lemma valTrans_div {p : ℕ} [Fact p.Prime] {γ : ℚ_[p]}
    (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0)
    {f g : RatFunc ℚ} (hf : f ≠ 0) (hg : g ≠ 0) :
    valTrans hγ (f / g) = valTrans hγ f - valTrans hγ g := by
  rw [div_eq_mul_inv, valTrans_mul hγ hf (inv_ne_zero hg), valTrans_inv hγ hg]
  ring
lemma valTrans_neg {p : ℕ} [Fact p.Prime] {γ : ℚ_[p]}
    (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0)
    (f : RatFunc ℚ) :
    valTrans hγ (-f) = valTrans hγ f := by
  by_cases hf : f = 0
  · simp [hf, valTrans]
  · have hm1 : valTrans hγ (-1 : RatFunc ℚ) = 0 := by
      have h1 := valTrans_mul hγ (neg_ne_zero.mpr (one_ne_zero (α := RatFunc ℚ)))
        (neg_ne_zero.mpr one_ne_zero)
      rw [neg_mul_neg, one_mul, valTrans_one] at h1
      omega
    rw [show -f = (-1) * f by ring, valTrans_mul hγ (by norm_num) hf, hm1, zero_add]
lemma valTrans_pow {p : ℕ} [Fact p.Prime] {γ : ℚ_[p]}
    (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0)
    {f : RatFunc ℚ} (hf : f ≠ 0) (n : ℕ) :
    valTrans hγ (f ^ n) = (n : ℤ) * valTrans hγ f := by
  induction n with
  | zero => simp [valTrans_one]
  | succ n ih =>
    rw [pow_succ, valTrans_mul hγ (pow_ne_zero n hf) hf, ih]
    push_cast
    ring
lemma valTrans_zpow {p : ℕ} [Fact p.Prime] {γ : ℚ_[p]}
    (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0)
    {f : RatFunc ℚ} (hf : f ≠ 0) (k : ℤ) :
    valTrans hγ (f ^ k) = k * valTrans hγ f := by
  cases k with
  | ofNat n => simpa using valTrans_pow hγ hf n
  | negSucc n =>
    rw [zpow_negSucc, valTrans_inv hγ (pow_ne_zero _ hf), valTrans_pow hγ hf, Int.negSucc_eq]
    push_cast
    ring
lemma valTrans_prod {ι : Type*} {p : ℕ} [Fact p.Prime] {γ : ℚ_[p]}
    (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0)
    (s : Finset ι) (g : ι → RatFunc ℚ) (hg : ∀ x ∈ s, g x ≠ 0) :
    valTrans hγ (∏ x ∈ s, g x) = ∑ x ∈ s, valTrans hγ (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [valTrans_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hga : g a ≠ 0 := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ x ∈ s, g x ≠ 0 := fun x hx => hg x (Finset.mem_insert_of_mem hx)
    have hps : (∏ x ∈ s, g x) ≠ 0 := Finset.prod_ne_zero_iff.mpr hgs
    rw [valTrans_mul hγ hga hps, ih hgs]
lemma valTrans_C {p : ℕ} [Fact p.Prime] {γ : ℚ_[p]}
    (hγ : ∀ P : Polynomial ℚ, P ≠ 0 → Polynomial.aeval γ P ≠ 0) (c : ℚ) :
    valTrans hγ (RatFunc.C c) = padicValRat p c := by
  unfold valTrans
  rw [evalTrans_C, eq_ratCast]
  exact Padic.valuation_ratCast (p := p) c
lemma rat_eq_one_or_neg_one_of_padicValRat_eq_zero {c : ℚ} (hc : c ≠ 0)
    (hval : ∀ (p : ℕ) [Fact p.Prime], padicValRat p c = 0) :
    c = 1 ∨ c = -1 := by
  have hnum_ne : c.num ≠ 0 := Rat.num_ne_zero.mpr hc
  have hden_ne : c.den ≠ 0 := c.den_nz
  have hval_eq : ∀ (p : ℕ) [Fact p.Prime],
      (padicValNat p c.num.natAbs : ℤ) = (padicValNat p c.den : ℤ) := by
    intro p _
    have h0 := hval p
    rw [← Padic.valuation_ratCast (p := p)] at h0
    have hc_div : (c : ℚ_[p]) = (c.num : ℚ_[p]) / (c.den : ℚ_[p]) := by
      have h1 : c = (c.num : ℚ) / (c.den : ℚ) := (Rat.num_div_den c).symm
      conv_lhs => rw [h1]
      push_cast
      rfl
    rw [hc_div] at h0
    have h1 : ((c.num : ℚ_[p]) / (c.den : ℚ_[p])).valuation =
        ((c.num : ℚ_[p])).valuation - ((c.den : ℚ_[p])).valuation := by
      have hn : (c.num : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hnum_ne
      have hd : (c.den : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hden_ne
      have hm := Padic.valuation_mul (div_ne_zero hn hd) hd
      rw [div_mul_cancel₀ _ hd] at hm
      omega
    rw [h1, Padic.valuation_intCast, Padic.valuation_natCast] at h0
    have hint : padicValInt p c.num = padicValNat p c.num.natAbs := rfl
    rw [hint] at h0
    omega
  have hden1 : c.den = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have : Fact p.Prime := ⟨hp⟩
    have hndvd : ¬ p ∣ c.num.natAbs := by
      intro hd
      have hcop := c.reduced
      have h1 : p ∣ Nat.gcd c.num.natAbs c.den := Nat.dvd_gcd hd hpdvd
      rw [hcop] at h1
      exact hp.not_dvd_one h1
    have h1 : padicValNat p c.num.natAbs = 0 := padicValNat.eq_zero_of_not_dvd hndvd
    have h2 : 1 ≤ padicValNat p c.den := one_le_padicValNat_of_dvd hden_ne hpdvd
    have h3 := hval_eq p
    omega
  have hnum1 : c.num.natAbs = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have : Fact p.Prime := ⟨hp⟩
    have h1 : 1 ≤ padicValNat p c.num.natAbs :=
      one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hnum_ne) hpdvd
    have h2 : padicValNat p c.den = 0 := by
      rw [hden1]
      exact padicValNat_one_right p
    have h3 := hval_eq p
    omega
  have hnum_pm : c.num = 1 ∨ c.num = -1 := Int.natAbs_eq_iff.mp hnum1
  have hc_eq : c = (c.num : ℚ) / (c.den : ℚ) := (Rat.num_div_den c).symm
  rw [hden1, Nat.cast_one, div_one] at hc_eq
  rcases hnum_pm with h1 | h2
  · left; rw [hc_eq, h1]; norm_num
  · right; rw [hc_eq, h2]; norm_num
lemma F_injective (r : RealizationData) : Function.Injective r.F := by
  intro i j hij
  exact r.F_deg_strictMono.injective (congrArg Polynomial.natDegree hij)
lemma F_ne_X (r : RealizationData) (i : ℕ) : r.F i ≠ Polynomial.X := by
  intro h
  have hd := r.F_deg_ge i
  rw [h, Polynomial.natDegree_X] at hd
  omega
lemma monic_eq_prod_F (r : RealizationData) :
    ∀ (d : ℕ) (P : Polynomial ℚ), P.natDegree = d → P.Monic →
      (∀ h : Polynomial ℚ, h.Monic → Irreducible h → h ∣ P → ∃ i, h = r.F i) →
      ∃ (N : ℕ) (e : ℕ → ℕ), (∀ i ≥ N, e i = 0) ∧ P = ∏ i ∈ Finset.range N, (r.F i) ^ (e i) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro P hd hPm hfac
    by_cases hd0 : d = 0
    · subst hd0
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPm hd
      refine ⟨0, fun _ => 0, fun _ _ => rfl, ?_⟩
      simp [hP1]
    · have hnotu : ¬ IsUnit P := by
        intro hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      obtain ⟨q, hqi, hqdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hPm.ne_zero
      have hqne : q ≠ 0 := hqi.ne_zero
      have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hqne
      set h : Polynomial ℚ := Polynomial.C q.leadingCoeff⁻¹ * q
      have hhm : h.Monic := by
        change (Polynomial.C q.leadingCoeff⁻¹ * q).leadingCoeff = 1
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hlc]
      have hCu : IsUnit (Polynomial.C q.leadingCoeff⁻¹) :=
        Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc))
      have hhi : Irreducible h := (Associated.irreducible_iff ⟨hCu.unit, mul_comm _ _⟩).mp hqi
      have hhdvd : h ∣ P := by
        obtain ⟨R, hR⟩ := hqdvd
        refine ⟨Polynomial.C q.leadingCoeff * R, ?_⟩
        have hCcancel : Polynomial.C q.leadingCoeff⁻¹ * Polynomial.C q.leadingCoeff = 1 := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ hlc, map_one]
        calc P = q * R := hR
          _ = (Polynomial.C q.leadingCoeff⁻¹ * Polynomial.C q.leadingCoeff) * (q * R) := by
              rw [hCcancel, one_mul]
          _ = (Polynomial.C q.leadingCoeff⁻¹ * q) * (Polynomial.C q.leadingCoeff * R) := by ring
      obtain ⟨i, hi⟩ := hfac h hhm hhi hhdvd
      rw [hi] at hhdvd
      obtain ⟨Q, hQ⟩ := hhdvd
      have hQne : Q ≠ 0 := by
        intro hQ0
        rw [hQ0, mul_zero] at hQ
        exact hPm.ne_zero hQ
      have hQm : Q.Monic := by
        have := congrArg Polynomial.leadingCoeff hQ
        rw [hPm.leadingCoeff, Polynomial.leadingCoeff_mul, (r.F_monic i).leadingCoeff, one_mul] at this
        exact this.symm
      have hQdeg : Q.natDegree < d := by
        have h1 := congrArg Polynomial.natDegree hQ
        rw [hd, Polynomial.natDegree_mul (r.F_monic i).ne_zero hQne] at h1
        have hFi := r.F_deg_ge i
        omega
      have hQfac : ∀ h' : Polynomial ℚ, h'.Monic → Irreducible h' → h' ∣ Q → ∃ j, h' = r.F j :=
        fun h' h'm h'i h'd => hfac h' h'm h'i (dvd_trans h'd ⟨r.F i, by rw [hQ, mul_comm]⟩)
      obtain ⟨M, e, he0, hQprod⟩ := ih Q.natDegree hQdeg Q rfl hQm hQfac
      set N := max M (i + 1)
      let e' : ℕ → ℕ := fun j => e j + if j = i then 1 else 0
      refine ⟨N, e', ?_, ?_⟩
      · intro j hj
        have hjM : j ≥ M := le_trans (le_max_left _ _) hj
        have hji : j ≠ i := by omega
        simp [e', he0 j hjM, hji]
      · have hQext : ∏ j ∈ Finset.range M, (r.F j) ^ (e j) =
            ∏ j ∈ Finset.range N, (r.F j) ^ (e j) := by
          refine Finset.prod_subset (Finset.range_mono (le_max_left _ _)) ?_
          intro j _ hjM
          rw [Finset.mem_range] at hjM
          rw [he0 j (Nat.not_lt.mp hjM), pow_zero]
        have hiN : i ∈ Finset.range N := Finset.mem_range.mpr (by omega)
        rw [hQ, hQprod, hQext]
        rw [← Finset.mul_prod_erase (Finset.range N) (fun j => (r.F j) ^ (e' j)) hiN]
        rw [← Finset.mul_prod_erase (Finset.range N) (fun j => (r.F j) ^ (e j)) hiN]
        have hhead : (r.F i) ^ (e' i) = r.F i * (r.F i) ^ (e i) := by
          simp [e', pow_succ']
        rw [hhead, mul_assoc]
        congr 2
        refine Finset.prod_congr rfl ?_
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [e', hji]
lemma mem_Bring_iff (r : RealizationData) {f : RatFunc ℚ} (hf : f ≠ 0) :
    f ∈ r.B ↔ ∀ h : Polynomial ℚ, h.Monic → Irreducible h → (∀ i, h ≠ r.F i) →
      0 ≤ ordPoly h f := by
  constructor
  · intro hfB
    let S : Subring (RatFunc ℚ) :=
      { carrier := {g | ∀ h : Polynomial ℚ, h.Monic → Irreducible h → (∀ i, h ≠ r.F i) →
          0 ≤ ordPoly h g}
        mul_mem' := fun {x y} hx hy h hhm hhi hne => by
          by_cases hx0 : x = 0
          · simp [hx0, ordPoly_zero]
          by_cases hy0 : y = 0
          · simp [hy0, ordPoly_zero]
          rw [ordPoly_mul hhi hx0 hy0]
          linarith [hx h hhm hhi hne, hy h hhm hhi hne]
        one_mem' := fun h _ hhi _ => by rw [ordPoly_one hhi]
        add_mem' := fun {x y} hx hy h hhm hhi hne =>
          ordPoly_add_nonneg hhi (hx h hhm hhi hne) (hy h hhm hhi hne)
        zero_mem' := fun h _ _ _ => by simp [ordPoly_zero]
        neg_mem' := fun {x} hx h hhm hhi hne => by
          rw [ordPoly_neg hhi]; exact hx h hhm hhi hne }
    have hle : r.B ≤ S := by
      rw [RealizationData.B, Bring, Subring.closure_le]
      rintro g (⟨P, rfl⟩ | ⟨i, rfl⟩) h hhm hhi hne
      · by_cases hP : P = 0
        · simp [hP, ordPoly_zero]
        · rw [ordPoly_algebraMap hhi hP]; omega
      · rw [ordPoly_inv hhi (algebraMap_ne_zero (r.F_monic i).ne_zero),
            ordPoly_monic_irred hhm hhi (r.F_monic i) (r.F_irred i)]
        simp [hne i]
    exact hle hfB
  · intro hord
    have hden_fac : ∀ h : Polynomial ℚ, h.Monic → Irreducible h → h ∣ f.denom → ∃ i, h = r.F i := by
      intro h hhm hhi hdvd
      by_contra hno
      push Not at hno
      have hnn := hord h hhm hhi hno
      exact (ordPoly_nonneg_iff_not_dvd_denom hhi hf).mp hnn hdvd
    obtain ⟨N, e, _, hden_prod⟩ :=
      monic_eq_prod_F r f.denom.natDegree f.denom rfl (RatFunc.monic_denom f) hden_fac
    have hnum_mem : algebraMap (Polynomial ℚ) (RatFunc ℚ) f.num ∈ r.B :=
      Subring.subset_closure (Or.inl ⟨f.num, rfl⟩)
    have hFinv_mem : ∀ i, (algebraMap (Polynomial ℚ) (RatFunc ℚ) (r.F i))⁻¹ ∈ r.B := fun i =>
      Subring.subset_closure (Or.inr ⟨i, rfl⟩)
    have hden_inv_mem : (algebraMap (Polynomial ℚ) (RatFunc ℚ) f.denom)⁻¹ ∈ r.B := by
      rw [hden_prod, map_prod, ← Finset.prod_inv_distrib]
      refine r.B.prod_mem ?_
      intro i _
      rw [map_pow, ← inv_pow]
      exact r.B.pow_mem (hFinv_mem i) (e i)
    rw [← RatFunc.num_div_denom f, div_eq_mul_inv]
    exact r.B.mul_mem hnum_mem hden_inv_mem
lemma mem_Dring_iff (r : RealizationData) {f : RatFunc ℚ} (hf : f ≠ 0) :
    f ∈ r.D ↔
      (∀ h : Polynomial ℚ, h.Monic → Irreducible h → (∀ i, h ≠ r.F i) → 0 ≤ ordPoly h f) ∧
      (∀ (p : ℕ) [Fact p.Prime], 0 ≤ valTrans (r.α_trans p) f ∧ 0 ≤ valTrans (r.β_trans p) f) := by
  change (f ∈ r.B ∧ _) ↔ _
  rw [mem_Bring_iff r hf]
lemma dvd_in_D_iff_div_mem (r : RealizationData) {x y : r.D} (hx : x ≠ 0) :
    x ∣ y ↔ (y : RatFunc ℚ) / (x : RatFunc ℚ) ∈ r.D := by
  have hx' : (x : RatFunc ℚ) ≠ 0 := by
    intro h; exact hx (Subtype.ext h)
  constructor
  · rintro ⟨z, hz⟩
    have hzeq : (z : RatFunc ℚ) = (y : RatFunc ℚ) / (x : RatFunc ℚ) := by
      have hz' : (y : RatFunc ℚ) = (x : RatFunc ℚ) * (z : RatFunc ℚ) := congrArg Subtype.val hz
      rw [hz', mul_div_cancel_left₀ _ hx']
    rw [← hzeq]
    exact z.2
  · intro hmem
    refine ⟨⟨(y : RatFunc ℚ) / (x : RatFunc ℚ), hmem⟩, Subtype.ext ?_⟩
    exact (mul_div_cancel₀ _ hx').symm
lemma dvd_in_D_iff_coords (r : RealizationData) {x y : r.D} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ∣ y ↔
      (∀ h : Polynomial ℚ, h.Monic → Irreducible h → (∀ i, h ≠ r.F i) →
        ordPoly h (x : RatFunc ℚ) ≤ ordPoly h (y : RatFunc ℚ)) ∧
      (∀ (p : ℕ) [Fact p.Prime],
        valTrans (r.α_trans p) (x : RatFunc ℚ) ≤ valTrans (r.α_trans p) (y : RatFunc ℚ) ∧
        valTrans (r.β_trans p) (x : RatFunc ℚ) ≤ valTrans (r.β_trans p) (y : RatFunc ℚ)) := by
  have hx' : (x : RatFunc ℚ) ≠ 0 := fun h => hx (Subtype.ext h)
  have hy' : (y : RatFunc ℚ) ≠ 0 := fun h => hy (Subtype.ext h)
  rw [dvd_in_D_iff_div_mem r hx, mem_Dring_iff r (div_ne_zero hy' hx')]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h hhm hhi hne => ?_, fun p _ => ?_⟩
    · have := h1 h hhm hhi hne
      rw [ordPoly_div hhi hy' hx'] at this
      omega
    · obtain ⟨ha, hb⟩ := h2 p
      rw [valTrans_div (r.α_trans p) hy' hx'] at ha
      rw [valTrans_div (r.β_trans p) hy' hx'] at hb
      omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun h hhm hhi hne => ?_, fun p _ => ?_⟩
    · rw [ordPoly_div hhi hy' hx']
      linarith [h1 h hhm hhi hne]
    · rw [valTrans_div (r.α_trans p) hy' hx', valTrans_div (r.β_trans p) hy' hx']
      obtain ⟨ha, hb⟩ := h2 p
      omega
lemma X_mem_D (r : RealizationData) : (RatFunc.X : RatFunc ℚ) ∈ r.D := by
  refine ⟨Subring.subset_closure (Or.inl ⟨Polynomial.X, rfl⟩), fun p _ => ?_⟩
  simp only [valTrans, evalTrans_X, r.α_val p, r.β_val p]
  split_ifs <;> omega
lemma intPoly_mem_D (r : RealizationData) (P : Polynomial ℤ) :
    algebraMap (Polynomial ℚ) (RatFunc ℚ) (P.map (Int.castRingHom ℚ)) ∈ r.D := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add]
    exact r.D.add_mem hp hq
  | monomial n a =>
    rw [Polynomial.map_monomial]
    have hmon : algebraMap (Polynomial ℚ) (RatFunc ℚ)
        (Polynomial.monomial n ((Int.castRingHom ℚ) a)) =
        (a : RatFunc ℚ) * (RatFunc.X : RatFunc ℚ) ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hC : algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C ((Int.castRingHom ℚ) a)) =
          (a : RatFunc ℚ) := by
        simp
      rw [hC]
      rfl
    rw [hmon]
    exact r.D.mul_mem (intCast_mem r.D a) (r.D.pow_mem (X_mem_D r) n)
lemma exists_nat_mul_poly_mem_D (r : RealizationData) (P : Polynomial ℚ) :
    ∃ d : ℕ, 0 < d ∧
      algebraMap (Polynomial ℚ) (RatFunc ℚ) ((d : Polynomial ℚ) * P) ∈ r.D := by
  classical
  set d : ℕ := ∏ k ∈ P.support, (P.coeff k).den
  have hd_pos : 0 < d := Finset.prod_pos (fun k _ => (P.coeff k).pos)
  refine ⟨d, hd_pos, ?_⟩
  let Q : Polynomial ℤ :=
    ∑ k ∈ P.support, Polynomial.monomial k (((d / (P.coeff k).den : ℕ) : ℤ) * (P.coeff k).num)
  have hQeq : Q.map (Int.castRingHom ℚ) = (d : Polynomial ℚ) * P := by
    ext k
    simp only [Q, Polynomial.map_sum, Polynomial.finsetSum_coeff, Polynomial.map_monomial,
      Polynomial.coeff_monomial, Polynomial.coeff_natCast_mul]
    rw [Finset.sum_ite_eq']
    split_ifs with hk
    · have hdvd : (P.coeff k).den ∣ d := Finset.dvd_prod_of_mem _ hk
      have hmul : ((d / (P.coeff k).den : ℕ) : ℚ) * ((P.coeff k).den : ℚ) = (d : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hrat : P.coeff k = ((P.coeff k).num : ℚ) / ((P.coeff k).den : ℚ) :=
        (Rat.num_div_den (P.coeff k)).symm
      simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
      conv_rhs => rw [hrat]
      have hden_ne : ((P.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (P.coeff k).den_nz
      field_simp [hden_ne]
      calc ((d / (P.coeff k).den : ℕ) : ℚ) * ((P.coeff k).num : ℚ) * ((P.coeff k).den : ℚ)
          = ((P.coeff k).num : ℚ) *
              (((d / (P.coeff k).den : ℕ) : ℚ) * ((P.coeff k).den : ℚ)) := by
              ring
        _ = ((P.coeff k).num : ℚ) * (d : ℚ) := by rw [hmul]
    · have hk0 : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      simp [hk0]
  rw [← hQeq]
  exact intPoly_mem_D r Q
lemma isFractionRing_D (r : RealizationData) : IsFractionRing r.D (RatFunc ℚ) := by
  refine
    { map_units := fun s => by
        have hs0 : (s.1 : RatFunc ℚ) ≠ 0 := by
          intro h
          have hs' : s.1 = 0 := Subtype.ext h
          exact nonZeroDivisors.ne_zero s.2 hs'
        exact isUnit_iff_ne_zero.mpr hs0
      surj := fun f => by
        obtain ⟨d1, hd1_pos, hd1_mem⟩ := exists_nat_mul_poly_mem_D r f.num
        obtain ⟨d2, hd2_pos, hd2_mem⟩ := exists_nat_mul_poly_mem_D r f.denom
        have ha_mem : algebraMap (Polynomial ℚ) (RatFunc ℚ)
            (((d1 * d2 : ℕ) : Polynomial ℚ) * f.num) ∈ r.D := by
          have : algebraMap (Polynomial ℚ) (RatFunc ℚ)
              (((d1 * d2 : ℕ) : Polynomial ℚ) * f.num) =
              (d2 : RatFunc ℚ) * algebraMap (Polynomial ℚ) (RatFunc ℚ)
                ((d1 : Polynomial ℚ) * f.num) := by
            push_cast; ring
          rw [this]
          exact r.D.mul_mem (natCast_mem r.D d2) hd1_mem
        have hb_mem : algebraMap (Polynomial ℚ) (RatFunc ℚ)
            (((d1 * d2 : ℕ) : Polynomial ℚ) * f.denom) ∈ r.D := by
          have : algebraMap (Polynomial ℚ) (RatFunc ℚ)
              (((d1 * d2 : ℕ) : Polynomial ℚ) * f.denom) =
              (d1 : RatFunc ℚ) * algebraMap (Polynomial ℚ) (RatFunc ℚ)
                ((d2 : Polynomial ℚ) * f.denom) := by
            push_cast; ring
          rw [this]
          exact r.D.mul_mem (natCast_mem r.D d1) hd2_mem
        let a : r.D := ⟨_, ha_mem⟩
        let b : r.D := ⟨_, hb_mem⟩
        have hd12 : (d1 * d2 : ℕ) ≠ 0 := mul_ne_zero hd1_pos.ne' hd2_pos.ne'
        have hb_ne : b ≠ 0 := by
          intro hb0
          have hb0' : algebraMap (Polynomial ℚ) (RatFunc ℚ)
              (((d1 * d2 : ℕ) : Polynomial ℚ) * f.denom) = 0 := congrArg Subtype.val hb0
          rw [algebraMap_eq_zero_iff] at hb0'
          have h1 : (((d1 * d2 : ℕ) : Polynomial ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr hd12
          exact mul_ne_zero h1 (RatFunc.denom_ne_zero f) hb0'
        have hb_nzd : b ∈ nonZeroDivisors r.D := mem_nonZeroDivisors_of_ne_zero hb_ne
        refine ⟨⟨a, ⟨b, hb_nzd⟩⟩, ?_⟩
        change f * (b : RatFunc ℚ) = (a : RatFunc ℚ)
        simp only [a, b, map_mul, map_natCast]
        conv_lhs => arg 1; rw [← RatFunc.num_div_denom f]
        have hden_ne : algebraMap (Polynomial ℚ) (RatFunc ℚ) f.denom ≠ 0 :=
          algebraMap_ne_zero (RatFunc.denom_ne_zero f)
        field_simp [hden_ne]
      exists_of_eq := fun {x y} hxy => by
        have h : x = y := Subtype.ext hxy
        exact ⟨1, by simp [h]⟩ }
noncomputable def nu (r : RealizationData) (j : ℕ) (f : RatFunc ℚ) : ℤ :=
  valTrans (r.α_trans (nthPrime j)) f
noncomputable def guardVal (r : RealizationData) (p : ℕ) (f : RatFunc ℚ) : ℤ :=
  if hp : p.Prime then
    let _ : Fact p.Prime := ⟨hp⟩
    valTrans (r.β_trans p) f
  else 0
lemma guardVal_of_prime (r : RealizationData) (p : ℕ) [hp : Fact p.Prime] (f : RatFunc ℚ) :
    guardVal r p f = valTrans (r.β_trans p) f := by
  simp only [guardVal, hp.out, ↓reduceDIte]
lemma guardVal_nonneg_of_mem_D (r : RealizationData) (p : ℕ) (x : r.D) :
    0 ≤ guardVal r p (x : RatFunc ℚ) := by
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [guardVal_of_prime]
    exact (x.2.2 p).2
  · simp [guardVal, hp]
lemma guardVal_le_of_dvd (r : RealizationData) (p : ℕ) {x y : r.D} (hx : x ≠ 0) (hy : y ≠ 0)
    (hdvd : x ∣ y) :
    guardVal r p (x : RatFunc ℚ) ≤ guardVal r p (y : RatFunc ℚ) := by
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [guardVal_of_prime, guardVal_of_prime]
    exact (((dvd_in_D_iff_coords r hx hy).mp hdvd).2 p).2
  · simp [guardVal, hp]
lemma guardVal_mul (r : RealizationData) (p : ℕ) {f g : RatFunc ℚ} (hf : f ≠ 0) (hg : g ≠ 0) :
    guardVal r p (f * g) = guardVal r p f + guardVal r p g := by
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [guardVal_of_prime, guardVal_of_prime, guardVal_of_prime]
    exact valTrans_mul (r.β_trans p) hf hg
  · simp [guardVal, hp]
lemma Bpoly_ne_zero (r : RealizationData) (i : ℕ) : Bpoly r.F r.K i ≠ 0 := by
  unfold Bpoly
  exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun h _ => (r.F_monic h).ne_zero)
lemma Ufunc_ne_zero (r : RealizationData) (i : ℕ) : Ufunc r.F r.K i ≠ 0 := by
  unfold Ufunc
  exact div_ne_zero (algebraMap_ne_zero (r.F_monic i).ne_zero)
    (algebraMap_ne_zero (Bpoly_ne_zero r i))
lemma bFunc_ne_zero (r : RealizationData) (n : ℕ) : bFunc r.F r.K n ≠ 0 :=
  Ufunc_ne_zero r (stageB n)
lemma qFunc_ne_zero (r : RealizationData) (n : ℕ) : qFunc r.F r.K n ≠ 0 :=
  Ufunc_ne_zero r (stageQ n)
lemma Ufunc_mem_B (r : RealizationData) (i : ℕ) : Ufunc r.F r.K i ∈ r.B := by
  unfold Ufunc Bpoly
  rw [div_eq_mul_inv, map_pow, map_prod, ← inv_pow, ← Finset.prod_inv_distrib]
  refine r.B.mul_mem (Subring.subset_closure (Or.inl ⟨r.F i, rfl⟩)) ?_
  refine r.B.pow_mem (r.B.prod_mem fun h _ => Subring.subset_closure (Or.inr ⟨h, rfl⟩)) _
lemma Ufunc_inv_mem_B (r : RealizationData) (i : ℕ) : (Ufunc r.F r.K i)⁻¹ ∈ r.B := by
  unfold Ufunc
  rw [inv_div, div_eq_mul_inv]
  exact r.B.mul_mem (Subring.subset_closure (Or.inl ⟨Bpoly r.F r.K i, rfl⟩))
    (Subring.subset_closure (Or.inr ⟨i, rfl⟩))
lemma ordPoly_Ufunc (r : RealizationData) {h : Polynomial ℚ}
    (hhm : h.Monic) (hhi : Irreducible h) (hne : ∀ i, h ≠ r.F i) (i : ℕ) :
    ordPoly h (Ufunc r.F r.K i) = 0 := by
  have h1 : 0 ≤ ordPoly h (Ufunc r.F r.K i) :=
    (mem_Bring_iff r (Ufunc_ne_zero r i)).mp (Ufunc_mem_B r i) h hhm hhi hne
  have h2 : 0 ≤ ordPoly h (Ufunc r.F r.K i)⁻¹ :=
    (mem_Bring_iff r (inv_ne_zero (Ufunc_ne_zero r i))).mp (Ufunc_inv_mem_B r i) h hhm hhi hne
  rw [ordPoly_inv hhi (Ufunc_ne_zero r i)] at h2
  omega
lemma stage_exhaust (i : ℕ) :
    i = stageB 0 ∨ (∃ k, i = stageB (k + 1)) ∨ (∃ k, i = stageQ k) := by
  rcases i with _ | i'
  · exact Or.inl rfl
  · rcases Nat.even_or_odd i' with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine Or.inr (Or.inl ⟨k, ?_⟩)
      simp [stageB]; omega
    · refine Or.inr (Or.inr ⟨k, ?_⟩)
      simp [stageQ]; omega
lemma Ufunc_val_β (r : RealizationData) (i : ℕ) (p : ℕ) [Fact p.Prime] :
    valTrans (r.β_trans p) (Ufunc r.F r.K i) = 0 := by
  rcases stage_exhaust i with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact r.b_val_β 0 p
  · exact r.b_val_β (k + 1) p
  · exact r.q_val_β k p
lemma poly_zero_eq_const_prod_F (r : RealizationData) {f : RatFunc ℚ} (hf : f ≠ 0)
    (hpoly : ∀ h : Polynomial ℚ, h.Monic → Irreducible h → (∀ i, h ≠ r.F i) → ordPoly h f = 0) :
    ∃ (c : ℚ) (_ : c ≠ 0) (N : ℕ) (e : ℕ → ℤ),
      (∀ i ≥ N, e i = 0) ∧
      f = RatFunc.C c * ∏ i ∈ Finset.range N,
        (algebraMap (Polynomial ℚ) (RatFunc ℚ) (r.F i)) ^ (e i) := by
  have hnum_ne : f.num ≠ 0 := RatFunc.num_ne_zero hf
  set c : ℚ := f.num.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hnum_ne
  set P : Polynomial ℚ := Polynomial.C c⁻¹ * f.num
  have hPm : P.Monic := by
    change (Polynomial.C c⁻¹ * f.num).leadingCoeff = 1
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hc]
  have hnum_fac : ∀ h : Polynomial ℚ, h.Monic → Irreducible h → h ∣ P → ∃ i, h = r.F i := by
    intro h hhm hhi hdvd
    have hdvd_num : h ∣ f.num := by
      have heq : f.num = Polynomial.C c * P := by
        simp only [P, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc, map_one, one_mul]
      rw [heq]
      exact dvd_mul_of_dvd_right hdvd _
    by_contra hno
    push Not at hno
    have h0 := hpoly h hhm hhi hno
    exact ((ordPoly_eq_zero_iff hhi hf).mp h0).1 hdvd_num
  have hden_fac : ∀ h : Polynomial ℚ, h.Monic → Irreducible h → h ∣ f.denom → ∃ i, h = r.F i := by
    intro h hhm hhi hdvd
    by_contra hno
    push Not at hno
    have h0 := hpoly h hhm hhi hno
    exact ((ordPoly_eq_zero_iff hhi hf).mp h0).2 hdvd
  obtain ⟨N1, e1, he10, hPprod⟩ := monic_eq_prod_F r P.natDegree P rfl hPm hnum_fac
  obtain ⟨N2, e2, he20, hDprod⟩ :=
    monic_eq_prod_F r f.denom.natDegree f.denom rfl (RatFunc.monic_denom f) hden_fac
  set N := max N1 N2
  refine ⟨c, hc, N, fun i => (e1 i : ℤ) - (e2 i : ℤ), ?_, ?_⟩
  · intro i hi
    dsimp only
    rw [he10 i (le_trans (le_max_left _ _) hi), he20 i (le_trans (le_max_right _ _) hi)]
    simp
  · have hnum_eq : f.num = Polynomial.C c * P := by
      simp only [P, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    have hPext : ∏ i ∈ Finset.range N1, (r.F i) ^ (e1 i) =
        ∏ i ∈ Finset.range N, (r.F i) ^ (e1 i) := by
      refine Finset.prod_subset (Finset.range_mono (le_max_left _ _)) ?_
      intro i _ hi
      rw [he10 i (Nat.not_lt.mp (Finset.mem_range.not.mp hi)), pow_zero]
    have hDext : ∏ i ∈ Finset.range N2, (r.F i) ^ (e2 i) =
        ∏ i ∈ Finset.range N, (r.F i) ^ (e2 i) := by
      refine Finset.prod_subset (Finset.range_mono (le_max_right _ _)) ?_
      intro i _ hi
      rw [he20 i (Nat.not_lt.mp (Finset.mem_range.not.mp hi)), pow_zero]
    rw [← RatFunc.num_div_denom f, hnum_eq, hPprod, hDprod, hPext, hDext]
    rw [map_mul, map_prod, map_prod, mul_div_assoc, ← Finset.prod_div_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow, zpow_sub₀ (algebraMap_ne_zero (r.F_monic i).ne_zero),
        zpow_natCast, zpow_natCast]
lemma prod_F_eq_prod_U (r : RealizationData) :
    ∀ (N : ℕ) (e : ℕ → ℤ),
      ∃ m : ℕ → ℤ, (∀ i ≥ N, m i = 0) ∧
        (∏ i ∈ Finset.range N, (algebraMap (Polynomial ℚ) (RatFunc ℚ) (r.F i)) ^ (e i)) =
        ∏ i ∈ Finset.range N, (Ufunc r.F r.K i) ^ (m i) := by
  intro N
  induction N with
  | zero =>
    intro _
    exact ⟨fun _ => 0, fun _ _ => rfl, by simp⟩
  | succ N ih =>
    intro e
    let e' : ℕ → ℤ := fun h => e h + (r.K N : ℤ) * e N
    obtain ⟨m', hm'0, hm'eq⟩ := ih e'
    let m : ℕ → ℤ := fun h => if h = N then e N else m' h
    refine ⟨m, ?_, ?_⟩
    · intro i hi
      have hiN : i ≠ N := by omega
      simp [m, hiN, hm'0 i (by omega)]
    · rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hFN : algebraMap (Polynomial ℚ) (RatFunc ℚ) (r.F N) =
          Ufunc r.F r.K N * algebraMap (Polynomial ℚ) (RatFunc ℚ) (Bpoly r.F r.K N) := by
        unfold Ufunc
        rw [div_mul_cancel₀ _ (algebraMap_ne_zero (Bpoly_ne_zero r N))]
      have hBN : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (Bpoly r.F r.K N)) ^ (e N) =
          ∏ h ∈ Finset.range N,
            (algebraMap (Polynomial ℚ) (RatFunc ℚ) (r.F h)) ^ ((r.K N : ℤ) * e N) := by
        unfold Bpoly
        rw [map_pow, map_prod, ← zpow_natCast, ← zpow_mul, Finset.prod_zpow]
      rw [hFN, mul_zpow, hBN, mul_left_comm, ← Finset.prod_mul_distrib]
      have hcomb : (∏ h ∈ Finset.range N,
            (algebraMap (Polynomial ℚ) (RatFunc ℚ) (r.F h)) ^ (e h) *
            (algebraMap (Polynomial ℚ) (RatFunc ℚ) (r.F h)) ^ ((r.K N : ℤ) * e N)) =
          ∏ h ∈ Finset.range N,
            (algebraMap (Polynomial ℚ) (RatFunc ℚ) (r.F h)) ^ (e' h) := by
        refine Finset.prod_congr rfl fun h _ => ?_
        rw [← zpow_add₀ (algebraMap_ne_zero (r.F_monic h).ne_zero)]
      rw [hcomb, hm'eq, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun h hh => ?_
        have hne : h ≠ N := ne_of_lt (Finset.mem_range.mp hh)
        simp [m, hne]
      · simp [m]
lemma prod_U_split_bq (r : RealizationData) (m : ℕ → ℤ) (M : ℕ) :
    (∏ i ∈ Finset.range (2 * M + 1), (Ufunc r.F r.K i) ^ (m i)) =
      (∏ n ∈ Finset.range (M + 1), (bFunc r.F r.K n) ^ (m (stageB n))) *
      (∏ n ∈ Finset.range M, (qFunc r.F r.K n) ^ (m (stageQ n))) := by
  induction M with
  | zero =>
    simp [bFunc, stageB]
  | succ M ih =>
    have h1 : 2 * (M + 1) + 1 = (2 * M + 1) + 1 + 1 := by omega
    rw [h1, Finset.prod_range_succ, Finset.prod_range_succ, ih]
    rw [Finset.prod_range_succ (f := fun n => bFunc r.F r.K n ^ m (stageB n)) (M + 1),
        Finset.prod_range_succ (f := fun n => qFunc r.F r.K n ^ m (stageQ n)) M]
    have hb : Ufunc r.F r.K (2 * M + 1) = bFunc r.F r.K (M + 1) := rfl
    have hq : Ufunc r.F r.K (2 * M + 2) = qFunc r.F r.K M := rfl
    have hsb : stageB (M + 1) = 2 * M + 1 := rfl
    have hsq : stageQ M = 2 * M + 2 := rfl
    rw [hb, hq, hsb, hsq]
    ring
lemma primary_supported_repr (r : RealizationData) {f : RatFunc ℚ} (hf : f ≠ 0)
    (hpoly : ∀ h : Polynomial ℚ, h.Monic → Irreducible h → (∀ i, h ≠ r.F i) → ordPoly h f = 0)
    (hguard : ∀ (p : ℕ) [Fact p.Prime], valTrans (r.β_trans p) f = 0) :
    ∃ (sign : ℚ) (_ : sign = 1 ∨ sign = -1) (N : ℕ) (m : ℕ → ℤ),
      (∀ i ≥ N, m i = 0) ∧
      f = RatFunc.C sign * ∏ i ∈ Finset.range N, (Ufunc r.F r.K i) ^ (m i) := by
  obtain ⟨c, hc, N, e, _, hfeq⟩ := poly_zero_eq_const_prod_F r hf hpoly
  obtain ⟨m, hm0, hprod⟩ := prod_F_eq_prod_U r N e
  rw [hprod] at hfeq
  have hc_val : ∀ (p : ℕ) [Fact p.Prime], padicValRat p c = 0 := by
    intro p _
    have h0 := hguard p
    rw [hfeq] at h0
    have hCne : (RatFunc.C c : RatFunc ℚ) ≠ 0 := ratFunc_C_ne_zero hc
    have hPne : (∏ i ∈ Finset.range N, (Ufunc r.F r.K i) ^ (m i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (Ufunc_ne_zero r i)
    rw [valTrans_mul (r.β_trans p) hCne hPne, valTrans_C,
        valTrans_prod (r.β_trans p) _ _ (fun i _ => zpow_ne_zero _ (Ufunc_ne_zero r i))] at h0
    have hsum : (∑ i ∈ Finset.range N, valTrans (r.β_trans p) ((Ufunc r.F r.K i) ^ (m i))) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [valTrans_zpow (r.β_trans p) (Ufunc_ne_zero r i), Ufunc_val_β r i p, mul_zero]
    rw [hsum, add_zero] at h0
    exact h0
  exact ⟨c, rat_eq_one_or_neg_one_of_padicValRat_eq_zero hc hc_val, N, m, hm0, hfeq⟩
lemma nu_of_prod_U (r : RealizationData) {sign : ℚ} (hsign : sign = 1 ∨ sign = -1)
    {N : ℕ} {m : ℕ → ℤ} (hm0 : ∀ i ≥ N, m i = 0)
    {f : RatFunc ℚ}
    (hf : f = RatFunc.C sign * ∏ i ∈ Finset.range N, (Ufunc r.F r.K i) ^ (m i)) :
    (∀ k, nu r (2 * k + 1) f = m (stageQ k)) ∧
    (∀ k, nu r (2 * k) f = 3 * m (stageB k) +
      2 * (if k = 0 then 0 else m (stageQ (k - 1))) + 2 * m (stageQ k)) := by
  have hsign_ne : sign ≠ 0 := by rcases hsign with rfl | rfl <;> norm_num
  have hCne : (RatFunc.C sign : RatFunc ℚ) ≠ 0 := ratFunc_C_ne_zero hsign_ne
  have hCval : ∀ j, nu r j (RatFunc.C sign) = 0 := by
    intro j
    rcases hsign with rfl | rfl
    · simpa [nu] using valTrans_one (r.α_trans (nthPrime j))
    · rw [map_neg, map_one]
      simpa [nu] using (valTrans_neg (r.α_trans (nthPrime j)) 1).trans
        (valTrans_one (r.α_trans (nthPrime j)))
  have hM_nu : ∀ (M j : ℕ), N ≤ 2 * M + 1 →
      nu r j f =
        (∑ n ∈ Finset.range (M + 1), m (stageB n) * nu r j (bFunc r.F r.K n)) +
        (∑ n ∈ Finset.range M, m (stageQ n) * nu r j (qFunc r.F r.K n)) := by
    intro M j hNM
    have hext : (∏ i ∈ Finset.range N, (Ufunc r.F r.K i) ^ (m i)) =
        ∏ i ∈ Finset.range (2 * M + 1), (Ufunc r.F r.K i) ^ (m i) := by
      refine Finset.prod_subset (Finset.range_mono hNM) ?_
      intro i _ hi
      rw [hm0 i (Nat.not_lt.mp (Finset.mem_range.not.mp hi)), zpow_zero]
    have hBne : (∏ n ∈ Finset.range (M + 1), (bFunc r.F r.K n) ^ (m (stageB n))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun n _ => zpow_ne_zero _ (bFunc_ne_zero r n)
    have hQne : (∏ n ∈ Finset.range M, (qFunc r.F r.K n) ^ (m (stageQ n))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun n _ => zpow_ne_zero _ (qFunc_ne_zero r n)
    rw [hf, hext, prod_U_split_bq r m M]
    unfold nu
    rw [valTrans_mul (r.α_trans (nthPrime j)) hCne (mul_ne_zero hBne hQne),
        show valTrans (r.α_trans (nthPrime j)) (RatFunc.C sign) = 0 from hCval j, zero_add,
        valTrans_mul (r.α_trans (nthPrime j)) hBne hQne,
        valTrans_prod (r.α_trans (nthPrime j)) _ _ (fun n _ => zpow_ne_zero _ (bFunc_ne_zero r n)),
        valTrans_prod (r.α_trans (nthPrime j)) _ _ (fun n _ => zpow_ne_zero _ (qFunc_ne_zero r n))]
    congr 1
    · refine Finset.sum_congr rfl fun n _ => valTrans_zpow _ (bFunc_ne_zero r n) _
    · refine Finset.sum_congr rfl fun n _ => valTrans_zpow _ (qFunc_ne_zero r n) _
  constructor
  · intro k
    set M := max N (k + 1)
    rw [hM_nu M (2 * k + 1) (by omega)]
    have hB0 : (∑ n ∈ Finset.range (M + 1),
        m (stageB n) * nu r (2 * k + 1) (bFunc r.F r.K n)) = 0 := by
      refine Finset.sum_eq_zero fun n _ => ?_
      unfold nu; rw [r.b_val_α n (2 * k + 1)]; split_ifs <;> omega
    have hQ : (∑ n ∈ Finset.range M,
        m (stageQ n) * nu r (2 * k + 1) (qFunc r.F r.K n)) = m (stageQ k) := by
      rw [Finset.sum_eq_single k]
      · unfold nu; rw [r.q_val_α k (2 * k + 1)]; split_ifs <;> omega
      · intro n _ hnk
        unfold nu; rw [r.q_val_α n (2 * k + 1)]; split_ifs <;> omega
      · intro hkM
        exfalso; exact hkM (Finset.mem_range.mpr (by omega))
    rw [hB0, zero_add, hQ]
  · intro k
    set M := max N (k + 1)
    rw [hM_nu M (2 * k) (by omega)]
    have hB : (∑ n ∈ Finset.range (M + 1),
        m (stageB n) * nu r (2 * k) (bFunc r.F r.K n)) = 3 * m (stageB k) := by
      rw [Finset.sum_eq_single k]
      · unfold nu; rw [r.b_val_α k (2 * k)]; simp; ring
      · intro n _ hnk
        unfold nu; rw [r.b_val_α n (2 * k)]; split_ifs <;> omega
      · intro hkM
        exfalso; exact hkM (Finset.mem_range.mpr (by omega))
    have hQ : (∑ n ∈ Finset.range M,
        m (stageQ n) * nu r (2 * k) (qFunc r.F r.K n)) =
        2 * (if k = 0 then 0 else m (stageQ (k - 1))) + 2 * m (stageQ k) := by
      cases k with
      | zero =>
        simp only [mul_zero, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single 0]
        · unfold nu; rw [r.q_val_α 0 0]; simp; ring
        · intro n _ hn0
          have h1 : 0 ≠ 2 * n := by omega
          have h2 : 0 ≠ 2 * n + 1 := by omega
          have h3 : 0 ≠ 2 * n + 2 := by omega
          have hv : nu r 0 (qFunc r.F r.K n) = 0 := by
            unfold nu
            rw [r.q_val_α n 0, if_neg h1, if_neg h2, if_neg h3]
          rw [hv, mul_zero]
        · intro h0M
          exfalso; exact h0M (Finset.mem_range.mpr (by omega))
      | succ k' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hk'M : k' ∈ Finset.range M := Finset.mem_range.mpr (by omega)
        have hkM : k' + 1 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ hkM]
        have hk'Mem : k' ∈ (Finset.range M).erase (k' + 1) :=
          Finset.mem_erase.mpr ⟨by omega, hk'M⟩
        rw [← Finset.add_sum_erase _ _ hk'Mem]
        have hrest : (∑ n ∈ ((Finset.range M).erase (k' + 1)).erase k',
            m (stageQ n) * nu r (2 * (k' + 1)) (qFunc r.F r.K n)) = 0 := by
          refine Finset.sum_eq_zero fun n hn => ?_
          have h1 : n ≠ k' := (Finset.mem_erase.mp hn).1
          have h2 : n ≠ k' + 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
          unfold nu; rw [r.q_val_α n (2 * (k' + 1))]; split_ifs <;> omega
        rw [hrest, add_zero]
        have hval1 : nu r (2 * (k' + 1)) (qFunc r.F r.K (k' + 1)) = 2 := by
          unfold nu; rw [r.q_val_α (k' + 1) (2 * (k' + 1))]; simp
        have hval2 : nu r (2 * (k' + 1)) (qFunc r.F r.K k') = 2 := by
          unfold nu; rw [r.q_val_α k' (2 * (k' + 1))]; split_ifs <;> omega
        rw [hval1, hval2]
        ring
    rw [hB, hQ]
    ring
lemma eq_one_or_neg_one_of_all_zero (r : RealizationData) {f : RatFunc ℚ} (hf : f ≠ 0)
    (hpoly : ∀ h : Polynomial ℚ, h.Monic → Irreducible h → (∀ i, h ≠ r.F i) → ordPoly h f = 0)
    (hα : ∀ (p : ℕ) [Fact p.Prime], valTrans (r.α_trans p) f = 0)
    (hβ : ∀ (p : ℕ) [Fact p.Prime], valTrans (r.β_trans p) f = 0) :
    f = 1 ∨ f = -1 := by
  obtain ⟨sign, hsign, N, m, hm0, hfeq⟩ := primary_supported_repr r hf hpoly hβ
  obtain ⟨hodd, heven⟩ := nu_of_prod_U r hsign hm0 hfeq
  have hmQ : ∀ k, m (stageQ k) = 0 := fun k => by
    rw [← hodd k]; exact hα (nthPrime (2 * k + 1))
  have hmB : ∀ k, m (stageB k) = 0 := fun k => by
    have h := heven k
    have h0 : nu r (2 * k) f = 0 := hα (nthPrime (2 * k))
    rw [h0, hmQ k] at h
    split_ifs at h
    · omega
    · rw [hmQ (k - 1)] at h; omega
  have hm_all : ∀ i, m i = 0 := fun i => by
    rcases stage_exhaust i with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact hmB 0
    · exact hmB (k + 1)
    · exact hmQ k
  have hprod1 : (∏ i ∈ Finset.range N, (Ufunc r.F r.K i) ^ (m i)) = 1 :=
    Finset.prod_eq_one fun i _ => by rw [hm_all i, zpow_zero]
  rw [hprod1, mul_one] at hfeq
  rcases hsign with rfl | rfl
  · left; simpa using hfeq
  · right; simpa using hfeq
lemma isUnit_D_iff (r : RealizationData) (x : r.D) :
    IsUnit x ↔ (x : RatFunc ℚ) = 1 ∨ (x : RatFunc ℚ) = -1 := by
  constructor
  · intro hx
    obtain ⟨u, rfl⟩ := hx
    have hu_ne : (u : r.D) ≠ 0 := u.ne_zero
    have hu' : ((u : r.D) : RatFunc ℚ) ≠ 0 := fun h => hu_ne (Subtype.ext h)
    have hinv_mem : ((u : r.D) : RatFunc ℚ)⁻¹ ∈ r.D := by
      have h : (((u⁻¹ : r.Dˣ) : r.D) : RatFunc ℚ) = ((u : r.D) : RatFunc ℚ)⁻¹ := by
        have hmul : ((u : r.D) : RatFunc ℚ) * (((u⁻¹ : r.Dˣ) : r.D) : RatFunc ℚ) = 1 := by
          exact_mod_cast congrArg Subtype.val u.mul_inv
        exact eq_inv_of_mul_eq_one_right hmul
      rw [← h]
      exact ((u⁻¹ : r.Dˣ) : r.D).2
    have hm1 := (mem_Dring_iff r hu').mp (u : r.D).2
    have hm2 := (mem_Dring_iff r (inv_ne_zero hu')).mp hinv_mem
    refine eq_one_or_neg_one_of_all_zero r hu' ?_ ?_ ?_
    · intro h hhm hhi hne
      have a := hm1.1 h hhm hhi hne
      have b := hm2.1 h hhm hhi hne
      rw [ordPoly_inv hhi hu'] at b
      omega
    · intro p _
      have a := (hm1.2 p).1
      have b := (hm2.2 p).1
      rw [valTrans_inv (r.α_trans p) hu'] at b
      omega
    · intro p _
      have a := (hm1.2 p).2
      have b := (hm2.2 p).2
      rw [valTrans_inv (r.β_trans p) hu'] at b
      omega
  · rintro (h | h)
    · have hx : x = 1 := Subtype.ext h
      rw [hx]; exact isUnit_one
    · have hx : x = -1 := Subtype.ext h
      rw [hx]; exact isUnit_one.neg
lemma isUnit_subring_iff (r : RealizationData) (S : Subring r.D) (x : S) :
    IsUnit x ↔ IsUnit (x : r.D) := by
  constructor
  · intro hx
    exact hx.map S.subtype
  · intro hx
    rw [isUnit_D_iff] at hx
    rcases hx with h | h
    · have hx1 : x = 1 := Subtype.ext (Subtype.ext h)
      rw [hx1]; exact isUnit_one
    · have hx1 : x = -1 := Subtype.ext (Subtype.ext h)
      rw [hx1]; exact isUnit_one.neg
lemma eq_or_neg_of_same_profile (r : RealizationData) {x y : r.D} (hx : x ≠ 0) (hy : y ≠ 0)
    (hpoly : ∀ h : Polynomial ℚ, h.Monic → Irreducible h → (∀ i, h ≠ r.F i) →
      ordPoly h (x : RatFunc ℚ) = ordPoly h (y : RatFunc ℚ))
    (hα : ∀ (p : ℕ) [Fact p.Prime],
      valTrans (r.α_trans p) (x : RatFunc ℚ) = valTrans (r.α_trans p) (y : RatFunc ℚ))
    (hβ : ∀ (p : ℕ) [Fact p.Prime],
      valTrans (r.β_trans p) (x : RatFunc ℚ) = valTrans (r.β_trans p) (y : RatFunc ℚ)) :
    y = x ∨ y = -x := by
  have hx' : (x : RatFunc ℚ) ≠ 0 := fun h => hx (Subtype.ext h)
  have hy' : (y : RatFunc ℚ) ≠ 0 := fun h => hy (Subtype.ext h)
  have hdiv := eq_one_or_neg_one_of_all_zero r (div_ne_zero hy' hx')
    (fun h hhm hhi hne => by rw [ordPoly_div hhi hy' hx', hpoly h hhm hhi hne, sub_self])
    (fun p _ => by rw [valTrans_div (r.α_trans p) hy' hx', hα p, sub_self])
    (fun p _ => by rw [valTrans_div (r.β_trans p) hy' hx', hβ p, sub_self])
  rcases hdiv with h1 | h2
  · left
    exact Subtype.ext (eq_of_div_eq_one h1)
  · right
    apply Subtype.ext
    change (y : RatFunc ℚ) = -(x : RatFunc ℚ)
    have hmul : (y : RatFunc ℚ) = (-1 : RatFunc ℚ) * (x : RatFunc ℚ) := by
      rw [← h2, div_mul_cancel₀ _ hx']
    rw [hmul]; ring
lemma triple_mod_three (r : RealizationData) {f : RatFunc ℚ} (hf : f ≠ 0)
    (hpoly : ∀ h : Polynomial ℚ, h.Monic → Irreducible h → (∀ i, h ≠ r.F i) → ordPoly h f = 0)
    (hguard : ∀ (p : ℕ) [Fact p.Prime], valTrans (r.β_trans p) f = 0) :
    (∀ k : ℕ, 3 ∣ ((if k = 0 then 0 else nu r (2 * k - 1) f) +
      nu r (2 * k) f + nu r (2 * k + 1) f)) ∧
    (∃ M : ℕ, ∀ j ≥ 2 * M, nu r j f = 0) := by
  obtain ⟨sign, hsign, N, m, hm0, hfeq⟩ := primary_supported_repr r hf hpoly hguard
  obtain ⟨hodd, heven⟩ := nu_of_prod_U r hsign hm0 hfeq
  constructor
  · intro k
    refine ⟨m (stageB k) + (if k = 0 then 0 else m (stageQ (k - 1))) + m (stageQ k), ?_⟩
    have h1 := heven k
    have h2 := hodd k
    cases k with
    | zero =>
      simp only [↓reduceIte, zero_add] at h1 ⊢
      linarith
    | succ k' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h1 ⊢
      have hprev : nu r (2 * (k' + 1) - 1) f = m (stageQ k') := by
        have : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
        rw [this, hodd k']
      rw [hprev]
      linarith
  · refine ⟨N + 1, fun j hj => ?_⟩
    rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hj' : j = 2 * k := by omega
      rw [hj', heven k]
      have hk_ge : k ≥ N + 1 := by omega
      have hB : m (stageB k) = 0 := by
        apply hm0
        cases k with
        | zero => omega
        | succ k' => simp [stageB]; omega
      have hQ1 : m (stageQ k) = 0 := hm0 _ (by simp [stageQ]; omega)
      have hQ0 : (if k = 0 then 0 else m (stageQ (k - 1))) = 0 := by
        split_ifs with hk0
        · rfl
        · exact hm0 _ (by simp [stageQ]; omega)
      rw [hB, hQ0, hQ1]; ring
    · rw [hk, hodd k]
      exact hm0 _ (by simp [stageQ]; omega)
lemma nu_tail_zero_of_zero_one (r : RealizationData) {f : RatFunc ℚ} (hf : f ≠ 0)
    (hpoly : ∀ h : Polynomial ℚ, h.Monic → Irreducible h → (∀ i, h ≠ r.F i) → ordPoly h f = 0)
    (hguard : ∀ (p : ℕ) [Fact p.Prime], valTrans (r.β_trans p) f = 0)
    {N : ℕ} (hN : 1 ≤ N)
    (h01 : ∀ j ≥ 2 * N - 1, nu r j f = 0 ∨ nu r j f = 1) :
    ∀ j ≥ 2 * N - 1, nu r j f = 0 := by
  obtain ⟨hmod, M, hvan⟩ := triple_mod_three r hf hpoly hguard
  have htriple_eq : ∀ k ≥ N,
      nu r (2 * k - 1) f = nu r (2 * k) f ∧ nu r (2 * k) f = nu r (2 * k + 1) f := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    have hdvd := hmod k
    simp only [hk0, ↓reduceIte] at hdvd
    have ha := h01 (2 * k - 1) (by omega)
    have hb := h01 (2 * k) (by omega)
    have hc := h01 (2 * k + 1) (by omega)
    obtain ⟨q, hq⟩ := hdvd
    omega
  have hall_eq : ∀ t : ℕ,
      nu r (2 * (N + t) - 1) f = nu r (2 * N - 1) f ∧
      nu r (2 * (N + t)) f = nu r (2 * N - 1) f ∧
      nu r (2 * (N + t) + 1) f = nu r (2 * N - 1) f := by
    intro t
    induction t with
    | zero =>
      simp only [add_zero]
      obtain ⟨h1, h2⟩ := htriple_eq N (le_refl N)
      exact ⟨trivial, h1.symm, (h1.trans h2).symm⟩
    | succ t ih =>
      obtain ⟨h1, h2⟩ := htriple_eq (N + (t + 1)) (by omega)
      have hlink : 2 * (N + (t + 1)) - 1 = 2 * (N + t) + 1 := by omega
      rw [hlink] at h1
      have hstart : nu r (2 * (N + t) + 1) f = nu r (2 * N - 1) f := ih.2.2
      refine ⟨by rw [hlink]; exact hstart, h1.symm.trans hstart, h2.symm.trans (h1.symm.trans hstart)⟩
  have hbase0 : nu r (2 * N - 1) f = 0 := by
    have h1 := (hall_eq M).2.1
    have h2 := hvan (2 * (N + M)) (by omega)
    omega
  intro j hj
  by_cases hj0 : j = 2 * N - 1
  · rw [hj0]; exact hbase0
  · have hge : j ≥ 2 * N := by omega
    rcases Nat.even_or_odd (j - 2 * N) with ⟨s, hs⟩ | ⟨s, hs⟩
    · have hj_eq : j = 2 * (N + s) := by omega
      rw [hj_eq, (hall_eq s).2.1, hbase0]
    · have hj_eq : j = 2 * (N + s) + 1 := by omega
      rw [hj_eq, (hall_eq s).2.2, hbase0]
lemma aFunc_ne_zero (r : RealizationData) (n : ℕ) : aFunc r.F r.K n ≠ 0 := by
  induction n with
  | zero =>
    change algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X ≠ 0
    exact algebraMap_ne_zero Polynomial.X_ne_zero
  | succ n ih =>
    unfold aFunc
    exact div_ne_zero (mul_ne_zero ih (bFunc_ne_zero r (n + 1))) (qFunc_ne_zero r n)
lemma aFunc_mem_B (r : RealizationData) (n : ℕ) : aFunc r.F r.K n ∈ r.B := by
  induction n with
  | zero =>
    exact Subring.subset_closure (Or.inl ⟨Polynomial.X, rfl⟩)
  | succ n ih =>
    unfold aFunc
    rw [div_eq_mul_inv]
    exact r.B.mul_mem (r.B.mul_mem ih (Ufunc_mem_B r (stageB (n + 1))))
      (Ufunc_inv_mem_B r (stageQ n))
lemma ordPoly_aFunc (r : RealizationData) {h : Polynomial ℚ}
    (hhm : h.Monic) (hhi : Irreducible h) (hne : ∀ i, h ≠ r.F i) (n : ℕ) :
    ordPoly h (aFunc r.F r.K n) = if h = Polynomial.X then 1 else 0 := by
  induction n with
  | zero =>
    exact ordPoly_monic_irred hhm hhi Polynomial.monic_X Polynomial.irreducible_X
  | succ n ih =>
    unfold aFunc bFunc qFunc
    rw [ordPoly_div hhi (mul_ne_zero (aFunc_ne_zero r n) (Ufunc_ne_zero r (stageB (n + 1))))
          (Ufunc_ne_zero r (stageQ n)),
        ordPoly_mul hhi (aFunc_ne_zero r n) (Ufunc_ne_zero r (stageB (n + 1))),
        ih, ordPoly_Ufunc r hhm hhi hne (stageB (n + 1)),
        ordPoly_Ufunc r hhm hhi hne (stageQ n)]
    ring
lemma valTrans_β_aFunc (r : RealizationData) (n : ℕ) (p : ℕ) [Fact p.Prime] :
    valTrans (r.β_trans p) (aFunc r.F r.K n) = 0 := by
  induction n with
  | zero =>
    simp [aFunc, valTrans, evalTrans_X, r.β_val p]
  | succ n ih =>
    unfold aFunc
    rw [valTrans_div (r.β_trans p) (mul_ne_zero (aFunc_ne_zero r n) (bFunc_ne_zero r (n + 1)))
          (qFunc_ne_zero r n),
        valTrans_mul (r.β_trans p) (aFunc_ne_zero r n) (bFunc_ne_zero r (n + 1)),
        ih, r.b_val_β (n + 1) p, r.q_val_β n p]
    ring
lemma nu_aFunc (r : RealizationData) (n j : ℕ) :
    nu r j (aFunc r.F r.K n) = if j < 2 * n then 0 else if j = 2 * n then 2 else 1 := by
  induction n with
  | zero =>
    simp only [aFunc, nu, valTrans, evalTrans_X, r.α_val (nthPrime j), mul_zero,
      Nat.not_lt_zero, ↓reduceIte]
    have h2 : nthPrime j = 2 ↔ j = 0 := by
      rw [← nthPrime_zero]
      exact nthPrime_injective.eq_iff
    simp [h2]
  | succ n ih =>
    unfold aFunc nu
    rw [valTrans_div (r.α_trans (nthPrime j))
          (mul_ne_zero (aFunc_ne_zero r n) (bFunc_ne_zero r (n + 1))) (qFunc_ne_zero r n),
        valTrans_mul (r.α_trans (nthPrime j)) (aFunc_ne_zero r n) (bFunc_ne_zero r (n + 1)),
        show valTrans (r.α_trans (nthPrime j)) (aFunc r.F r.K n) = _ from ih,
        r.b_val_α (n + 1) j, r.q_val_α n j]
    split_ifs <;> omega
lemma aFunc_mem_D (r : RealizationData) (n : ℕ) : aFunc r.F r.K n ∈ r.D := by
  refine ⟨aFunc_mem_B r n, fun p hp => ?_⟩
  obtain ⟨j, rfl⟩ := exists_nthPrime_eq hp.out
  have h1 := nu_aFunc r n j
  have h2 := valTrans_β_aFunc r n (nthPrime j)
  unfold nu at h1
  refine ⟨?_, by omega⟩
  rw [h1]
  split_ifs <;> omega
lemma irreducible_aFunc_D (r : RealizationData) (n : ℕ) :
    Irreducible (⟨aFunc r.F r.K n, aFunc_mem_D r n⟩ : r.D) := by
  set a : r.D := ⟨aFunc r.F r.K n, aFunc_mem_D r n⟩
  have ha_ne : a ≠ 0 := fun h => aFunc_ne_zero r n (congrArg Subtype.val h)
  have hX_ne_F : ∀ i, (Polynomial.X : Polynomial ℚ) ≠ r.F i := fun i => (F_ne_X r i).symm
  have hordX_a : ordPoly Polynomial.X (a : RatFunc ℚ) = 1 := by
    have := ordPoly_aFunc r Polynomial.monic_X Polynomial.irreducible_X hX_ne_F n
    simpa [a] using this
  have hnotu : ¬ IsUnit a := by
    intro hu
    rw [isUnit_D_iff] at hu
    rcases hu with h1 | h2
    · rw [h1, ordPoly_one Polynomial.irreducible_X] at hordX_a
      omega
    · rw [h2, ordPoly_neg Polynomial.irreducible_X, ordPoly_one Polynomial.irreducible_X] at hordX_a
      omega
  have hunit_of_ord0 : ∀ w : r.D, w ∣ a → ordPoly Polynomial.X (w : RatFunc ℚ) = 0 → IsUnit w := by
    intro w hwa hwX
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [h0, zero_dvd_iff] at hwa
      exact ha_ne hwa
    have hw' : (w : RatFunc ℚ) ≠ 0 := fun h => hw_ne (Subtype.ext h)
    have hcoords := (dvd_in_D_iff_coords r hw_ne ha_ne).mp hwa
    have hmem := (mem_Dring_iff r hw').mp w.2
    have hpoly : ∀ h : Polynomial ℚ, h.Monic → Irreducible h → (∀ i, h ≠ r.F i) →
        ordPoly h (w : RatFunc ℚ) = 0 := by
      intro h hhm hhi hne
      by_cases hhX : h = Polynomial.X
      · rwa [hhX]
      · have hle := hcoords.1 h hhm hhi hne
        have hge := hmem.1 h hhm hhi hne
        have ha0 := ordPoly_aFunc r hhm hhi hne n
        simp only [hhX, ↓reduceIte] at ha0
        change ordPoly h (w : RatFunc ℚ) ≤ ordPoly h (aFunc r.F r.K n) at hle
        omega
    have hβ : ∀ (p : ℕ) [Fact p.Prime], valTrans (r.β_trans p) (w : RatFunc ℚ) = 0 := by
      intro p _
      have hle := (hcoords.2 p).2
      have hge := (hmem.2 p).2
      have ha0 := valTrans_β_aFunc r n p
      change valTrans (r.β_trans p) (w : RatFunc ℚ) ≤ valTrans (r.β_trans p) (aFunc r.F r.K n) at hle
      omega
    have hnu_bounds : ∀ j, 0 ≤ nu r j (w : RatFunc ℚ) ∧
        nu r j (w : RatFunc ℚ) ≤ nu r j (aFunc r.F r.K n) := fun j =>
      ⟨(hmem.2 (nthPrime j)).1, (hcoords.2 (nthPrime j)).1⟩
    have htail : ∀ j ≥ 2 * (n + 1) - 1, nu r j (w : RatFunc ℚ) = 0 := by
      refine nu_tail_zero_of_zero_one r hw' hpoly hβ (by omega) ?_
      intro j hj
      obtain ⟨hge, hle⟩ := hnu_bounds j
      rw [nu_aFunc] at hle
      split_ifs at hle <;> omega
    have hmid : nu r (2 * n) (w : RatFunc ℚ) = 0 := by
      have hmod := (triple_mod_three r hw' hpoly hβ).1 n
      have hprev : (if n = 0 then (0 : ℤ) else nu r (2 * n - 1) (w : RatFunc ℚ)) = 0 := by
        split_ifs with hn0
        · rfl
        · obtain ⟨hge, hle⟩ := hnu_bounds (2 * n - 1)
          rw [nu_aFunc] at hle
          split_ifs at hle <;> omega
      have hnext : nu r (2 * n + 1) (w : RatFunc ℚ) = 0 := htail (2 * n + 1) (by omega)
      obtain ⟨hge, hle⟩ := hnu_bounds (2 * n)
      rw [nu_aFunc] at hle
      rw [hprev, hnext] at hmod
      obtain ⟨q, hq⟩ := hmod
      split_ifs at hle <;> omega
    have hα : ∀ (p : ℕ) [Fact p.Prime], valTrans (r.α_trans p) (w : RatFunc ℚ) = 0 := by
      intro p hp
      obtain ⟨j, rfl⟩ := exists_nthPrime_eq hp.out
      change nu r j (w : RatFunc ℚ) = 0
      by_cases hlt : j < 2 * n
      · obtain ⟨hge, hle⟩ := hnu_bounds j
        rw [nu_aFunc] at hle
        simp only [hlt, ↓reduceIte] at hle
        omega
      · by_cases heq : j = 2 * n
        · rw [heq]; exact hmid
        · exact htail j (by omega)
    exact (isUnit_D_iff r w).mpr (eq_one_or_neg_one_of_all_zero r hw' hpoly hα hβ)
  refine ⟨hnotu, fun {y z} hyz => ?_⟩
  have hy_ne : y ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hyz; exact ha_ne hyz
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hyz; exact ha_ne hyz
  have hy' : (y : RatFunc ℚ) ≠ 0 := fun h => hy_ne (Subtype.ext h)
  have hz' : (z : RatFunc ℚ) ≠ 0 := fun h => hz_ne (Subtype.ext h)
  have hy_nn : 0 ≤ ordPoly Polynomial.X (y : RatFunc ℚ) :=
    ((mem_Dring_iff r hy').mp y.2).1 Polynomial.X Polynomial.monic_X Polynomial.irreducible_X hX_ne_F
  have hz_nn : 0 ≤ ordPoly Polynomial.X (z : RatFunc ℚ) :=
    ((mem_Dring_iff r hz').mp z.2).1 Polynomial.X Polynomial.monic_X Polynomial.irreducible_X hX_ne_F
  have hsum : ordPoly Polynomial.X (y : RatFunc ℚ) + ordPoly Polynomial.X (z : RatFunc ℚ) = 1 := by
    rw [← ordPoly_mul Polynomial.irreducible_X hy' hz']
    have hval : (a : RatFunc ℚ) = (y : RatFunc ℚ) * (z : RatFunc ℚ) := congrArg Subtype.val hyz
    rw [← hval, hordX_a]
  by_cases hy0 : ordPoly Polynomial.X (y : RatFunc ℚ) = 0
  · exact Or.inl (hunit_of_ord0 y ⟨z, hyz⟩ hy0)
  · have hz0 : ordPoly Polynomial.X (z : RatFunc ℚ) = 0 := by omega
    exact Or.inr (hunit_of_ord0 z ⟨y, by rw [hyz, mul_comm]⟩ hz0)
lemma irreducible_subring_of_irreducible_D (r : RealizationData) (S : Subring r.D) (x : S)
    (hx : Irreducible (x : r.D)) : Irreducible x := by
  refine ⟨fun hu => hx.not_isUnit ((isUnit_subring_iff r S x).mp hu), fun {y z} hyz => ?_⟩
  have hval : (x : r.D) = (y : r.D) * (z : r.D) := congrArg Subtype.val hyz
  rcases hx.isUnit_or_isUnit hval with hy | hz
  · exact Or.inl ((isUnit_subring_iff r S y).mpr hy)
  · exact Or.inr ((isUnit_subring_iff r S z).mpr hz)
lemma finite_divisors_of_prim_vanish (r : RealizationData) (x : r.D) (hx : x ≠ 0) (J : ℕ) :
    {y : r.D | y ∣ x ∧ ∀ j ≥ J, nu r j (y : RatFunc ℚ) = 0}.Finite := by
  classical
  have hx' : (x : RatFunc ℚ) ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨P_bound, hP⟩ := r.val_eventually (x : RatFunc ℚ) hx'
  let H : Finset (Polynomial ℚ) :=
    ((finite_ordPoly_ne_zero (x : RatFunc ℚ)).toFinset).filter (fun h => ∀ i, h ≠ r.F i)
  let E : Set r.D := {y : r.D | y ∣ x ∧ ∀ j ≥ J, nu r j (y : RatFunc ℚ) = 0}
  let Φ : r.D → (H → ℤ) × (Fin P_bound → ℤ) × (Fin J → ℤ) := fun y =>
    (fun h => ordPoly h.1 (y : RatFunc ℚ),
     fun p => guardVal r p.1 (y : RatFunc ℚ),
     fun j => nu r j.1 (y : RatFunc ℚ))
  have himg_fin : (Φ '' E).Finite := by
    let box1 : Set (H → ℤ) :=
      Set.pi Set.univ fun h : H => Set.Icc (0 : ℤ) (ordPoly h.1 (x : RatFunc ℚ))
    let box2 : Set (Fin P_bound → ℤ) :=
      Set.pi Set.univ fun p : Fin P_bound => Set.Icc (0 : ℤ) (guardVal r p.1 (x : RatFunc ℚ))
    let box3 : Set (Fin J → ℤ) :=
      Set.pi Set.univ fun j : Fin J => Set.Icc (0 : ℤ) (nu r j.1 (x : RatFunc ℚ))
    have hbox_fin : (box1 ×ˢ (box2 ×ˢ box3)).Finite :=
      (Set.Finite.pi fun _ => Set.finite_Icc _ _).prod
        ((Set.Finite.pi fun _ => Set.finite_Icc _ _).prod
          (Set.Finite.pi fun _ => Set.finite_Icc _ _))
    refine hbox_fin.subset ?_
    rintro _ ⟨y, ⟨hyx, _⟩, rfl⟩
    have hy_ne : y ≠ 0 := fun h0 => hx (by rw [h0, zero_dvd_iff] at hyx; exact hyx)
    have hy' : (y : RatFunc ℚ) ≠ 0 := fun h => hy_ne (Subtype.ext h)
    have hcoords := (dvd_in_D_iff_coords r hy_ne hx).mp hyx
    have hmem := (mem_Dring_iff r hy').mp y.2
    refine ⟨fun h _ => ?_, fun p _ => ?_, fun j _ => ?_⟩
    · have hh := Finset.mem_filter.mp h.2
      have hh' := (Set.Finite.mem_toFinset _).mp hh.1
      exact ⟨hmem.1 h.1 hh'.1 hh'.2.1 hh.2, hcoords.1 h.1 hh'.1 hh'.2.1 hh.2⟩
    · exact ⟨guardVal_nonneg_of_mem_D r p.1 y, guardVal_le_of_dvd r p.1 hy_ne hx hyx⟩
    · exact ⟨(hmem.2 (nthPrime j.1)).1, (hcoords.2 (nthPrime j.1)).1⟩
  have hfiber_fin : ∀ v ∈ Φ '' E, {y : r.D | y ∈ E ∧ Φ y = v}.Finite := by
    rintro v ⟨y1, hy1E, rfl⟩
    have hy1_ne : y1 ≠ 0 := ne_zero_of_dvd hx hy1E.1
    have hsub : {y : r.D | y ∈ E ∧ Φ y = Φ y1} ⊆ ({y1, -y1} : Set r.D) := by
      intro y2 ⟨hy2E, hΦeq⟩
      have hy2_ne : y2 ≠ 0 := ne_zero_of_dvd hx hy2E.1
      have hy1' : (y1 : RatFunc ℚ) ≠ 0 := fun h => hy1_ne (Subtype.ext h)
      have hy2' : (y2 : RatFunc ℚ) ≠ 0 := fun h => hy2_ne (Subtype.ext h)
      have hc1 := (dvd_in_D_iff_coords r hy1_ne hx).mp hy1E.1
      have hc2 := (dvd_in_D_iff_coords r hy2_ne hx).mp hy2E.1
      have hm1 := (mem_Dring_iff r hy1').mp y1.2
      have hm2 := (mem_Dring_iff r hy2').mp y2.2
      have hsame := eq_or_neg_of_same_profile r hy1_ne hy2_ne
        (fun h hhm hhi hne => by
          by_cases hhH : h ∈ H
          · exact (congrFun (congrArg Prod.fst hΦeq) ⟨h, hhH⟩).symm
          · have hx0 : ordPoly h (x : RatFunc ℚ) = 0 := by
              by_contra hne0
              apply hhH
              exact Finset.mem_filter.mpr
                ⟨(Set.Finite.mem_toFinset _).mpr ⟨hhm, hhi, hne0⟩, hne⟩
            have a1 := hm1.1 h hhm hhi hne
            have b1 := hc1.1 h hhm hhi hne
            have a2 := hm2.1 h hhm hhi hne
            have b2 := hc2.1 h hhm hhi hne
            omega)
        (fun p hp => by
          obtain ⟨j, rfl⟩ := exists_nthPrime_eq hp.out
          change nu r j (y1 : RatFunc ℚ) = nu r j (y2 : RatFunc ℚ)
          by_cases hj : j < J
          · exact (congrFun (congrArg (fun t => t.2.2) hΦeq) ⟨j, hj⟩).symm
          · rw [hy1E.2 j (Nat.not_lt.mp hj), hy2E.2 j (Nat.not_lt.mp hj)])
        (fun p _ => by
          by_cases hp : p < P_bound
          · have h := congrFun (congrArg (fun t => t.2.1) hΦeq) ⟨p, hp⟩
            dsimp only [Φ] at h
            rw [guardVal_of_prime, guardVal_of_prime] at h
            exact h.symm
          · have hx0 : valTrans (r.β_trans p) (x : RatFunc ℚ) = 0 := (hP p (Nat.not_lt.mp hp)).2
            have a1 := (hm1.2 p).2
            have b1 := (hc1.2 p).2
            have a2 := (hm2.2 p).2
            have b2 := (hc2.2 p).2
            omega)
      rcases hsame with rfl | rfl
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    exact (Set.finite_singleton (-y1)).insert y1 |>.subset hsub
  have hE_eq : E = ⋃ v ∈ Φ '' E, {y : r.D | y ∈ E ∧ Φ y = v} := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hy; exact ⟨Φ y, ⟨y, hy, rfl⟩, hy, rfl⟩
    · rintro ⟨_, _, hy, _⟩; exact hy
  rw [show {y : r.D | y ∣ x ∧ ∀ j ≥ J, nu r j (y : RatFunc ℚ) = 0} = E from rfl, hE_eq]
  exact himg_fin.biUnion hfiber_fin
lemma finite_divisors_of_ordPoly_X_le_one (r : RealizationData) (x : r.D) (hx : x ≠ 0)
    (hord : ordPoly Polynomial.X (x : RatFunc ℚ) ≤ 1) :
    {y : r.D | y ∣ x}.Finite := by
  classical
  have hx' : (x : RatFunc ℚ) ≠ 0 := fun h => hx (Subtype.ext h)
  have hX_ne_F : ∀ i, (Polynomial.X : Polynomial ℚ) ≠ r.F i := fun i => (F_ne_X r i).symm
  have hord_nn : 0 ≤ ordPoly Polynomial.X (x : RatFunc ℚ) :=
    ((mem_Dring_iff r hx').mp x.2).1 Polynomial.X Polynomial.monic_X Polynomial.irreducible_X hX_ne_F
  obtain ⟨P_bound, hP⟩ := r.val_eventually (x : RatFunc ℚ) hx'
  by_cases hord0 : ordPoly Polynomial.X (x : RatFunc ℚ) = 0
  · refine (finite_divisors_of_prim_vanish r x hx P_bound).subset ?_
    intro y hyx
    refine ⟨hyx, fun j hj => ?_⟩
    have hy_ne : y ≠ 0 := ne_zero_of_dvd hx hyx
    have hy' : (y : RatFunc ℚ) ≠ 0 := fun h => hy_ne (Subtype.ext h)
    have hpj : P_bound ≤ nthPrime j := le_trans hj (le_nthPrime j)
    have hxnu : nu r j (x : RatFunc ℚ) = 0 := by
      unfold nu; rw [(hP (nthPrime j) hpj).1, hord0]
    have hge := (((mem_Dring_iff r hy').mp y.2).2 (nthPrime j)).1
    have hle := (((dvd_in_D_iff_coords r hy_ne hx).mp hyx).2 (nthPrime j)).1
    change 0 ≤ nu r j (y : RatFunc ℚ) at hge
    change nu r j (y : RatFunc ℚ) ≤ nu r j (x : RatFunc ℚ) at hle
    omega
  · have hord1 : ordPoly Polynomial.X (x : RatFunc ℚ) = 1 := by omega
    let H : Finset (Polynomial ℚ) :=
      ((finite_ordPoly_ne_zero (x : RatFunc ℚ)).toFinset).filter (fun h => ∀ i, h ≠ r.F i)
    let E0 : Set r.D := {y : r.D | y ∣ x ∧ ordPoly Polynomial.X (y : RatFunc ℚ) = 0}
    let E1 : Set r.D := {y : r.D | y ∣ x ∧ ordPoly Polynomial.X (y : RatFunc ℚ) = 1}
    have hE0_fin : E0.Finite := by
      let Ψ : r.D → (H → ℤ) × (Fin P_bound → ℤ) := fun y =>
        (fun h => ordPoly h.1 (y : RatFunc ℚ),
         fun p => guardVal r p.1 (y : RatFunc ℚ))
      have himg_fin : (Ψ '' E0).Finite := by
        let box1 : Set (H → ℤ) :=
          Set.pi Set.univ fun h : H => Set.Icc (0 : ℤ) (ordPoly h.1 (x : RatFunc ℚ))
        let box2 : Set (Fin P_bound → ℤ) :=
          Set.pi Set.univ fun p : Fin P_bound => Set.Icc (0 : ℤ) (guardVal r p.1 (x : RatFunc ℚ))
        have hbox_fin : (box1 ×ˢ box2).Finite :=
          (Set.Finite.pi fun _ => Set.finite_Icc _ _).prod
            (Set.Finite.pi fun _ => Set.finite_Icc _ _)
        refine hbox_fin.subset ?_
        rintro _ ⟨y, ⟨hyx, _⟩, rfl⟩
        have hy_ne : y ≠ 0 := fun h0 => hx (by rw [h0, zero_dvd_iff] at hyx; exact hyx)
        have hy' : (y : RatFunc ℚ) ≠ 0 := fun h => hy_ne (Subtype.ext h)
        have hcoords := (dvd_in_D_iff_coords r hy_ne hx).mp hyx
        have hmem := (mem_Dring_iff r hy').mp y.2
        refine ⟨fun h _ => ?_, fun p _ => ?_⟩
        · have hh := Finset.mem_filter.mp h.2
          have hh' := (Set.Finite.mem_toFinset _).mp hh.1
          exact ⟨hmem.1 h.1 hh'.1 hh'.2.1 hh.2, hcoords.1 h.1 hh'.1 hh'.2.1 hh.2⟩
        · exact ⟨guardVal_nonneg_of_mem_D r p.1 y, guardVal_le_of_dvd r p.1 hy_ne hx hyx⟩
      have hfiber_fin : ∀ v ∈ Ψ '' E0, {y : r.D | y ∈ E0 ∧ Ψ y = v}.Finite := by
        rintro v ⟨u, huE0, rfl⟩
        have hu_ne : u ≠ 0 := ne_zero_of_dvd hx huE0.1
        have hu' : (u : RatFunc ℚ) ≠ 0 := fun h => hu_ne (Subtype.ext h)
        obtain ⟨P_u, hPu⟩ := r.val_eventually (u : RatFunc ℚ) hu'
        set N : ℕ := max P_bound P_u + 1
        refine (finite_divisors_of_prim_vanish r x hx (2 * N - 1)).subset ?_
        intro z ⟨hzE0, hΨeq⟩
        refine ⟨hzE0.1, ?_⟩
        have hz_ne : z ≠ 0 := ne_zero_of_dvd hx hzE0.1
        have hz' : (z : RatFunc ℚ) ≠ 0 := fun h => hz_ne (Subtype.ext h)
        have hcu := (dvd_in_D_iff_coords r hu_ne hx).mp huE0.1
        have hcz := (dvd_in_D_iff_coords r hz_ne hx).mp hzE0.1
        have hmu := (mem_Dring_iff r hu').mp u.2
        have hmz := (mem_Dring_iff r hz').mp z.2
        set f : RatFunc ℚ := (z : RatFunc ℚ) / (u : RatFunc ℚ)
        have hf_ne : f ≠ 0 := div_ne_zero hz' hu'
        have hf_poly : ∀ h : Polynomial ℚ, h.Monic → Irreducible h → (∀ i, h ≠ r.F i) →
            ordPoly h f = 0 := by
          intro h hhm hhi hne
          rw [ordPoly_div hhi hz' hu']
          by_cases hhH : h ∈ H
          · have h1 := congrFun (congrArg Prod.fst hΨeq) ⟨h, hhH⟩
            dsimp only [Ψ] at h1
            omega
          · have hx0 : ordPoly h (x : RatFunc ℚ) = 0 := by
              by_contra hne0
              exact hhH (Finset.mem_filter.mpr
                ⟨(Set.Finite.mem_toFinset _).mpr ⟨hhm, hhi, hne0⟩, hne⟩)
            have a1 := hmu.1 h hhm hhi hne
            have b1 := hcu.1 h hhm hhi hne
            have a2 := hmz.1 h hhm hhi hne
            have b2 := hcz.1 h hhm hhi hne
            omega
        have hf_guard : ∀ (p : ℕ) [Fact p.Prime], valTrans (r.β_trans p) f = 0 := by
          intro p _
          rw [valTrans_div (r.β_trans p) hz' hu']
          by_cases hp : p < P_bound
          · have h1 := congrFun (congrArg Prod.snd hΨeq) ⟨p, hp⟩
            dsimp only [Ψ] at h1
            rw [guardVal_of_prime, guardVal_of_prime] at h1
            omega
          · have hx0 := (hP p (Nat.not_lt.mp hp)).2
            have a1 := (hmu.2 p).2
            have b1 := (hcu.2 p).2
            have a2 := (hmz.2 p).2
            have b2 := (hcz.2 p).2
            omega
        have hf_tail : ∀ j ≥ 2 * N - 1, nu r j f = 0 := by
          refine nu_tail_zero_of_zero_one r hf_ne hf_poly hf_guard (by omega) ?_
          intro j hj
          have hjp : max P_bound P_u ≤ nthPrime j :=
            le_trans (by omega) (le_nthPrime j)
          have hxu : nu r j (u : RatFunc ℚ) = 0 := by
            unfold nu; rw [(hPu (nthPrime j) (le_trans (le_max_right _ _) hjp)).1, huE0.2]
          have hxx : nu r j (x : RatFunc ℚ) = 1 := by
            unfold nu; rw [(hP (nthPrime j) (le_trans (le_max_left _ _) hjp)).1, hord1]
          have hzf : nu r j f = nu r j (z : RatFunc ℚ) := by
            unfold nu at hxu ⊢
            rw [valTrans_div (r.α_trans (nthPrime j)) hz' hu']
            omega
          have hge : 0 ≤ nu r j (z : RatFunc ℚ) := (hmz.2 (nthPrime j)).1
          have hle : nu r j (z : RatFunc ℚ) ≤ nu r j (x : RatFunc ℚ) := (hcz.2 (nthPrime j)).1
          omega
        intro j hj
        have hjp : P_u ≤ nthPrime j :=
          le_trans (by omega) (le_nthPrime j)
        have hxu : nu r j (u : RatFunc ℚ) = 0 := by
          unfold nu; rw [(hPu (nthPrime j) hjp).1, huE0.2]
        have h1 := hf_tail j hj
        unfold nu at h1 hxu ⊢
        rw [valTrans_div (r.α_trans (nthPrime j)) hz' hu'] at h1
        omega
      have hE0_eq : E0 = ⋃ v ∈ Ψ '' E0, {y : r.D | y ∈ E0 ∧ Ψ y = v} := by
        ext y
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
        constructor
        · intro hy; exact ⟨Ψ y, ⟨y, hy, rfl⟩, hy, rfl⟩
        · rintro ⟨_, _, hy, _⟩; exact hy
      rw [hE0_eq]
      exact himg_fin.biUnion hfiber_fin
    have hE1_fin : E1.Finite := by
      let g : r.D → r.D := fun y =>
        if h : (x : RatFunc ℚ) / (y : RatFunc ℚ) ∈ r.D then ⟨_, h⟩ else 0
      have hmaps : Set.MapsTo g E1 E0 := by
        intro y ⟨hyx, hy1⟩
        have hy_ne : y ≠ 0 := ne_zero_of_dvd hx hyx
        have hy' : (y : RatFunc ℚ) ≠ 0 := fun h => hy_ne (Subtype.ext h)
        have hdiv_mem : (x : RatFunc ℚ) / (y : RatFunc ℚ) ∈ r.D :=
          (dvd_in_D_iff_div_mem r hy_ne).mp hyx
        have hgy : (g y : RatFunc ℚ) = (x : RatFunc ℚ) / (y : RatFunc ℚ) := by
          simp [g, hdiv_mem]
        refine ⟨⟨y, Subtype.ext ?_⟩, ?_⟩
        · change (x : RatFunc ℚ) = (g y : RatFunc ℚ) * (y : RatFunc ℚ)
          rw [hgy, div_mul_cancel₀ _ hy']
        · rw [hgy, ordPoly_div Polynomial.irreducible_X hx' hy', hord1, hy1, sub_self]
      have hinj : Set.InjOn g E1 := by
        intro y1 hy1 y2 hy2 hgeq
        have hy1_ne : y1 ≠ 0 := ne_zero_of_dvd hx hy1.1
        have hy2_ne : y2 ≠ 0 := ne_zero_of_dvd hx hy2.1
        have hy1' : (y1 : RatFunc ℚ) ≠ 0 := fun h => hy1_ne (Subtype.ext h)
        have hy2' : (y2 : RatFunc ℚ) ≠ 0 := fun h => hy2_ne (Subtype.ext h)
        have hd1 := (dvd_in_D_iff_div_mem r hy1_ne).mp hy1.1
        have hd2 := (dvd_in_D_iff_div_mem r hy2_ne).mp hy2.1
        have hval : (x : RatFunc ℚ) / (y1 : RatFunc ℚ) = (x : RatFunc ℚ) / (y2 : RatFunc ℚ) := by
          have := congrArg Subtype.val hgeq
          simpa [g, hd1, hd2] using this
        apply Subtype.ext
        field_simp [hy1', hy2'] at hval
        exact hval.symm
      exact Set.Finite.of_finite_image (hE0_fin.subset hmaps.image_subset) hinj
    have hsub : {y : r.D | y ∣ x} ⊆ E0 ∪ E1 := by
      intro y hyx
      have hy_ne : y ≠ 0 := ne_zero_of_dvd hx hyx
      have hy' : (y : RatFunc ℚ) ≠ 0 := fun h => hy_ne (Subtype.ext h)
      have hge := ((mem_Dring_iff r hy').mp y.2).1 Polynomial.X Polynomial.monic_X
        Polynomial.irreducible_X hX_ne_F
      have hle := ((dvd_in_D_iff_coords r hy_ne hx).mp hyx).1 Polynomial.X Polynomial.monic_X
        Polynomial.irreducible_X hX_ne_F
      by_cases h0 : ordPoly Polynomial.X (y : RatFunc ℚ) = 0
      · exact Or.inl ⟨hyx, h0⟩
      · exact Or.inr ⟨hyx, by omega⟩
    exact (hE0_fin.union hE1_fin).subset hsub
def HasDecomp {R : Type*} [CommRing R] (x : R) (L : ℕ) : Prop :=
  ∃ (u : Rˣ) (p : List R), p.length = L ∧ (∀ a ∈ p, ¬ IsUnit a) ∧ x = (u : R) * p.prod
lemma list_take_add {α : Type*} : ∀ (k m : ℕ) (l : List α),
    l.take (k + m) = l.take k ++ (l.drop k).take m
  | 0, _, _ => by simp
  | _ + 1, _, [] => by simp
  | k + 1, m, a :: l => by
    simp only [Nat.succ_add, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    congr 1
    exact list_take_add k m l
lemma atomic_of_bounded_decomp {R : Type*} [CommRing R] {x : R}
    (hnu : ¬ IsUnit x) (hbd : ∃ B : ℕ, ∀ L, HasDecomp x L → L ≤ B) :
    ∃ (u : Rˣ) (p : List R), (∀ a ∈ p, Irreducible a) ∧ x = (u : R) * p.prod := by
  classical
  obtain ⟨B, hB⟩ := hbd
  have h1 : HasDecomp x 1 := ⟨1, [x], rfl, by simp [hnu], by simp⟩
  have h1B : 1 ≤ B := hB 1 h1
  set L := Nat.findGreatest (HasDecomp x) B
  have hL : HasDecomp x L := Nat.findGreatest_spec (P := HasDecomp x) h1B h1
  have hnot_succ : ¬ HasDecomp x (L + 1) := by
    intro hsucc
    have hleB := hB (L + 1) hsucc
    have hleL : L + 1 ≤ L := Nat.le_findGreatest hleB hsucc
    omega
  obtain ⟨u, p, hp_len, hp_nu, hxeq⟩ := hL
  refine ⟨u, p, fun a ha => ?_, hxeq⟩
  refine ⟨hp_nu a ha, fun {b c} habc => ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨hb, hc⟩ := hboth
  obtain ⟨p1, p2, rfl⟩ := List.append_of_mem ha
  let p' : List R := p1 ++ b :: c :: p2
  apply hnot_succ
  refine ⟨u, p', ?_, ?_, ?_⟩
  · simp only [p', List.length_append, List.length_cons] at hp_len ⊢
    omega
  · intro t ht
    simp only [p', List.mem_append, List.mem_cons] at ht
    rcases ht with ht1 | rfl | rfl | ht2
    · exact hp_nu t (List.mem_append_left _ ht1)
    · exact hb
    · exact hc
    · exact hp_nu t (List.mem_append_right _ (List.mem_cons_of_mem _ ht2))
  · rw [hxeq]
    simp only [p', List.prod_append, List.prod_cons, habc, mul_assoc]
lemma bounded_decomp_of_finite_divisors_D (r : RealizationData) (S : Subring r.D) {x : S}
    (hx : x ≠ 0) (hfin : {y : r.D | y ∣ (x : r.D)}.Finite) :
    ∃ B : ℕ, ∀ L, HasDecomp x L → L ≤ B := by
  classical
  let F : Finset r.D := hfin.toFinset
  refine ⟨F.card, fun L ⟨u, p, hp_len, hp_nu, hxeq⟩ => ?_⟩
  have hpref_dvd : ∀ k : Fin L, ((p.take k.1).prod : r.D) ∈ F := by
    intro k
    rw [Set.Finite.mem_toFinset]
    refine ⟨((u : S) * (p.drop k.1).prod : r.D), ?_⟩
    have hp_split : p = p.take k.1 ++ p.drop k.1 := (List.take_append_drop k.1 p).symm
    have h1 : x = (p.take k.1).prod * ((u : S) * (p.drop k.1).prod) := by
      rw [hxeq]
      conv_lhs => rw [hp_split, List.prod_append]
      ring
    exact congrArg Subtype.val h1
  let f : Fin L → F := fun k => ⟨((p.take k.1).prod : r.D), hpref_dvd k⟩
  have hinj : Function.Injective f := by
    intro k1 k2 hfeq
    by_contra hne
    have hcase : ∀ (a b : Fin L), a.1 < b.1 → f a = f b → False := by
      intro a b hab hfab
      have heqS : (p.take a.1).prod = (p.take b.1).prod :=
        Subtype.ext (congrArg (fun z : F => (z : r.D)) hfab)
      have hsplit : p.take b.1 = p.take a.1 ++ (p.drop a.1).take (b.1 - a.1) := by
        have hb : b.1 = a.1 + (b.1 - a.1) := by omega
        conv_lhs => rw [hb]
        exact list_take_add a.1 (b.1 - a.1) p
      set q : List S := (p.drop a.1).take (b.1 - a.1)
      have hq_len : q.length ≥ 1 := by
        simp only [q, List.length_take, List.length_drop, hp_len]
        omega
      have hq_ne : q ≠ [] := by
        intro h0; rw [h0] at hq_len; simp at hq_len
      obtain ⟨c, q', hqeq⟩ := List.exists_cons_of_ne_nil hq_ne
      have hc_mem : c ∈ p :=
        List.mem_of_mem_drop (List.mem_of_mem_take (hqeq ▸ List.mem_cons_self))
      have hprod_eq : (p.take a.1).prod * 1 = (p.take a.1).prod * q.prod := by
        calc (p.take a.1).prod * 1 = (p.take a.1).prod := mul_one _
          _ = (p.take b.1).prod := heqS
          _ = (p.take a.1).prod * q.prod := by rw [hsplit, List.prod_append]
      have hpa_ne : (p.take a.1).prod ≠ 0 := by
        intro h0
        apply hx
        rw [hxeq, ← List.take_append_drop a.1 p, List.prod_append, h0, zero_mul, mul_zero]
      have hq1 : q.prod = 1 := (mul_left_cancel₀ hpa_ne hprod_eq).symm
      rw [hqeq, List.prod_cons] at hq1
      exact hp_nu c hc_mem (isUnit_iff_exists_inv.mpr ⟨q'.prod, hq1⟩)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hcase k1 k2 hlt hfeq
    · exact hcase k2 k1 hgt hfeq.symm
  have hcard := Fintype.card_le_of_injective f hinj
  simpa using hcard
lemma Ufunc_nu_vanish (r : RealizationData) (M h j : ℕ) (hh : h ≤ M) (hj : 2 * M + 3 ≤ j) :
    nu r j (Ufunc r.F r.K h) = 0 := by
  rcases stage_exhaust h with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · change nu r j (bFunc r.F r.K 0) = 0
    unfold nu; rw [r.b_val_α 0 j]; split_ifs <;> omega
  · change nu r j (bFunc r.F r.K (k + 1)) = 0
    simp only [stageB] at hh
    unfold nu; rw [r.b_val_α (k + 1) j]; split_ifs <;> omega
  · change nu r j (qFunc r.F r.K k) = 0
    simp only [stageQ] at hh
    unfold nu; rw [r.q_val_α k j]; split_ifs <;> omega
lemma subring_divisors_wFunc (r : RealizationData) (T : Subring r.D) (x : T) (hx : x ≠ 0)
    (hunb : ∀ B : ℕ, ∃ L > B, HasDecomp x L) :
    ∃ R : ℕ, ∀ I : ℕ, ∃ i ≥ I, ∃ wp : WParam i,
      wp.a ≤ R ∧ ∃ hw : wFunc r.F r.K i wp ∈ r.D, (⟨wFunc r.F r.K i wp, hw⟩ : r.D) ∈ T := by
  classical
  have hxD : (x : r.D) ≠ 0 := fun h => hx (Subtype.ext h)
  have hx' : ((x : r.D) : RatFunc ℚ) ≠ 0 := fun h => hxD (Subtype.ext h)
  have hX_ne_F : ∀ i, (Polynomial.X : Polynomial ℚ) ≠ r.F i := fun i => (F_ne_X r i).symm
  obtain ⟨P_bound, hP⟩ := r.val_eventually ((x : r.D) : RatFunc ℚ) hx'
  set r0 : ℕ := max (ordPoly Polynomial.X ((x : r.D) : RatFunc ℚ)).toNat
    ((Finset.range P_bound).sup fun j => (nu r j ((x : r.D) : RatFunc ℚ)).toNat)
  have hnu_le_r0 : ∀ j, nu r j ((x : r.D) : RatFunc ℚ) ≤ (r0 : ℤ) := by
    intro j
    by_cases hj : j < P_bound
    · have hle : (nu r j ((x : r.D) : RatFunc ℚ)).toNat ≤ r0 :=
        le_trans (Finset.le_sup (f := fun j => (nu r j ((x : r.D) : RatFunc ℚ)).toNat)
          (Finset.mem_range.mpr hj)) (le_max_right _ _)
      have hnn : 0 ≤ nu r j ((x : r.D) : RatFunc ℚ) := ((x : r.D).2.2 (nthPrime j)).1
      omega
    · have hjp : P_bound ≤ nthPrime j := le_trans (Nat.not_lt.mp hj) (nthPrime_strictMono.id_le j)
      have hxeq : nu r j ((x : r.D) : RatFunc ℚ) =
          ordPoly Polynomial.X ((x : r.D) : RatFunc ℚ) := (hP (nthPrime j) hjp).1
      have hnn : 0 ≤ ordPoly Polynomial.X ((x : r.D) : RatFunc ℚ) :=
        ((mem_Dring_iff r hx').mp (x : r.D).2).1 Polynomial.X Polynomial.monic_X
          Polynomial.irreducible_X hX_ne_F
      have hle : (ordPoly Polynomial.X ((x : r.D) : RatFunc ℚ)).toNat ≤ r0 := le_max_left _ _
      omega
  set R : ℕ := 2 * r0
  refine ⟨R, fun I => ?_⟩
  set M_cut : ℕ := max I R
  set J_cut : ℕ := 2 * M_cut + 3
  let H_x : Finset (Polynomial ℚ) := insert Polynomial.X
    (((finite_ordPoly_ne_zero ((x : r.D) : RatFunc ℚ)).toFinset).filter (fun h => ∀ i, h ≠ r.F i))
  have hHx_props : ∀ h ∈ H_x, h.Monic ∧ Irreducible h ∧ ∀ i, h ≠ r.F i := by
    intro h hh
    rcases Finset.mem_insert.mp hh with rfl | hh'
    · exact ⟨Polynomial.monic_X, Polynomial.irreducible_X, hX_ne_F⟩
    · have hf := Finset.mem_filter.mp hh'
      have hf2 := (Set.Finite.mem_toFinset _).mp hf.1
      exact ⟨hf2.1, hf2.2.1, hf.2⟩
  let wt : r.D → ℕ := fun z =>
    (∑ j ∈ Finset.range J_cut, (nu r j (z : RatFunc ℚ)).toNat) +
    (∑ p ∈ Finset.range P_bound, (guardVal r p (z : RatFunc ℚ)).toNat) +
    (∑ h ∈ H_x, (ordPoly h (z : RatFunc ℚ)).toNat)
  have hwt_mul : ∀ {z1 z2 : r.D}, z1 ≠ 0 → z2 ≠ 0 → wt (z1 * z2) = wt z1 + wt z2 := by
    intro z1 z2 hz1 hz2
    have hz1' : (z1 : RatFunc ℚ) ≠ 0 := fun h => hz1 (Subtype.ext h)
    have hz2' : (z2 : RatFunc ℚ) ≠ 0 := fun h => hz2 (Subtype.ext h)
    have h1 : (∑ j ∈ Finset.range J_cut, (nu r j ((z1 * z2 : r.D) : RatFunc ℚ)).toNat) =
        (∑ j ∈ Finset.range J_cut, (nu r j (z1 : RatFunc ℚ)).toNat) +
        (∑ j ∈ Finset.range J_cut, (nu r j (z2 : RatFunc ℚ)).toNat) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (nu r j ((z1 : RatFunc ℚ) * (z2 : RatFunc ℚ))).toNat = _
      have ha : 0 ≤ nu r j (z1 : RatFunc ℚ) := (z1.2.2 (nthPrime j)).1
      have hb : 0 ≤ nu r j (z2 : RatFunc ℚ) := (z2.2.2 (nthPrime j)).1
      unfold nu at ha hb ⊢
      rw [valTrans_mul (r.α_trans (nthPrime j)) hz1' hz2']
      omega
    have h2 : (∑ p ∈ Finset.range P_bound, (guardVal r p ((z1 * z2 : r.D) : RatFunc ℚ)).toNat) =
        (∑ p ∈ Finset.range P_bound, (guardVal r p (z1 : RatFunc ℚ)).toNat) +
        (∑ p ∈ Finset.range P_bound, (guardVal r p (z2 : RatFunc ℚ)).toNat) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      change (guardVal r p ((z1 : RatFunc ℚ) * (z2 : RatFunc ℚ))).toNat = _
      have ha := guardVal_nonneg_of_mem_D r p z1
      have hb := guardVal_nonneg_of_mem_D r p z2
      rw [guardVal_mul r p hz1' hz2']
      omega
    have h3 : (∑ h ∈ H_x, (ordPoly h ((z1 * z2 : r.D) : RatFunc ℚ)).toNat) =
        (∑ h ∈ H_x, (ordPoly h (z1 : RatFunc ℚ)).toNat) +
        (∑ h ∈ H_x, (ordPoly h (z2 : RatFunc ℚ)).toNat) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h hh => ?_
      obtain ⟨hhm, hhi, hne⟩ := hHx_props h hh
      change (ordPoly h ((z1 : RatFunc ℚ) * (z2 : RatFunc ℚ))).toNat = _
      have ha := ((mem_Dring_iff r hz1').mp z1.2).1 h hhm hhi hne
      have hb := ((mem_Dring_iff r hz2').mp z2.2).1 h hhm hhi hne
      rw [ordPoly_mul hhi hz1' hz2']
      omega
    simp only [wt, h1, h2, h3]
    omega
  have hwt_unit : ∀ u : r.Dˣ, wt (u : r.D) = 0 := by
    intro u
    have hu := (isUnit_D_iff r (u : r.D)).mp u.isUnit
    have hnu0 : ∀ j, nu r j ((u : r.D) : RatFunc ℚ) = 0 := fun j => by
      rcases hu with h | h <;> simp [nu, h, valTrans_neg, valTrans_one]
    have hg0 : ∀ p, guardVal r p ((u : r.D) : RatFunc ℚ) = 0 := fun p => by
      by_cases hp : p.Prime
      · have : Fact p.Prime := ⟨hp⟩
        rw [guardVal_of_prime]
        rcases hu with h | h <;> simp [h, valTrans_neg, valTrans_one]
      · simp [guardVal, hp]
    have ho0 : ∀ h ∈ H_x, ordPoly h ((u : r.D) : RatFunc ℚ) = 0 := fun h hh => by
      obtain ⟨_, hhi, _⟩ := hHx_props h hh
      rcases hu with h1 | h1 <;> simp [h1, ordPoly_neg hhi, ordPoly_one hhi]
    simp only [wt]
    have s1 : (∑ j ∈ Finset.range J_cut, (nu r j ((u : r.D) : RatFunc ℚ)).toNat) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [hnu0 j]
    have s2 : (∑ p ∈ Finset.range P_bound, (guardVal r p ((u : r.D) : RatFunc ℚ)).toNat) = 0 :=
      Finset.sum_eq_zero fun p _ => by simp [hg0 p]
    have s3 : (∑ h ∈ H_x, (ordPoly h ((u : r.D) : RatFunc ℚ)).toNat) = 0 :=
      Finset.sum_eq_zero fun h hh => by simp [ho0 h hh]
    omega
  have hwt_list : ∀ (l : List T), l.prod ≠ 0 →
      wt (l.prod : r.D) = (l.map fun a : T => wt (a : r.D)).sum := by
    intro l
    induction l with
    | nil =>
      intro _
      simpa using hwt_unit 1
    | cons a l ih =>
      intro hne
      rw [List.prod_cons] at hne ⊢
      have ha : (a : r.D) ≠ 0 := fun h0 =>
        hne (Subtype.ext (by change (a : r.D) * (l.prod : r.D) = 0; rw [h0, zero_mul]))
      have hl : l.prod ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
      have hlD : (l.prod : r.D) ≠ 0 := fun h0 => hl (Subtype.ext h0)
      change wt ((a : r.D) * (l.prod : r.D)) = _
      rw [hwt_mul ha hlD, ih hl, List.map_cons, List.sum_cons]
  obtain ⟨L, hL_gt, u, p, hp_len, hp_nu, hxeq⟩ := hunb (wt (x : r.D))
  have hp_ne : p.prod ≠ 0 := fun h0 => hx (by rw [hxeq, h0, mul_zero])
  have hsum_wt : (p.map fun a : T => wt (a : r.D)).sum = wt (x : r.D) := by
    have huD : IsUnit ((u : T) : r.D) := (isUnit_subring_iff r T (u : T)).mp u.isUnit
    obtain ⟨uD, huDeq⟩ := huD
    have hxD_eq : (x : r.D) = (uD : r.D) * (p.prod : r.D) := by
      have := congrArg Subtype.val hxeq
      simpa [huDeq] using this
    have hpD_ne : (p.prod : r.D) ≠ 0 := fun h0 => hp_ne (Subtype.ext h0)
    rw [hxD_eq, hwt_mul uD.ne_zero hpD_ne, hwt_unit uD, zero_add, hwt_list p hp_ne]
  have hex_y : ∃ y ∈ p, wt (y : r.D) = 0 := by
    by_contra hall
    push Not at hall
    have hge : ∀ a ∈ p, 1 ≤ wt (a : r.D) := fun a ha => Nat.pos_of_ne_zero (hall a ha)
    have hsum_ge : p.length ≤ (p.map fun a : T => wt (a : r.D)).sum := by
      clear hall hsum_wt hp_len hL_gt hxeq hp_ne hp_nu
      induction p with
      | nil => simp
      | cons a l ih =>
        rw [List.length_cons, List.map_cons, List.sum_cons]
        have h1 := hge a List.mem_cons_self
        have h2 := ih (fun b hb => hge b (List.mem_cons_of_mem _ hb))
        omega
    omega
  obtain ⟨y, hyp, hwt_y⟩ := hex_y
  have hy_dvd_x_T : y ∣ x := by
    obtain ⟨p1, p2, rfl⟩ := List.append_of_mem hyp
    refine ⟨(u : T) * (p1.prod * p2.prod), ?_⟩
    rw [hxeq, List.prod_append, List.prod_cons]
    ring
  have hy_dvd_x : (y : r.D) ∣ (x : r.D) := by
    obtain ⟨c, hc⟩ := hy_dvd_x_T
    exact ⟨(c : r.D), congrArg Subtype.val hc⟩
  have hyD_ne : (y : r.D) ≠ 0 := fun h0 => hxD (by rw [h0, zero_dvd_iff] at hy_dvd_x; exact hy_dvd_x)
  have hy' : ((y : r.D) : RatFunc ℚ) ≠ 0 := fun h => hyD_ne (Subtype.ext h)
  have hy_nu : ¬ IsUnit (y : r.D) := mt (isUnit_subring_iff r T y).mpr (hp_nu y hyp)
  have hcoords := (dvd_in_D_iff_coords r hyD_ne hxD).mp hy_dvd_x
  have hmem := (mem_Dring_iff r hy').mp (y : r.D).2
  have hwt1 : ∀ j < J_cut, nu r j ((y : r.D) : RatFunc ℚ) = 0 := by
    intro j hj
    have hsum0 : (∑ j ∈ Finset.range J_cut, (nu r j ((y : r.D) : RatFunc ℚ)).toNat) = 0 := by
      simp only [wt] at hwt_y; omega
    have hj0 := (Finset.sum_eq_zero_iff.mp hsum0) j (Finset.mem_range.mpr hj)
    have hnn : 0 ≤ nu r j ((y : r.D) : RatFunc ℚ) := (hmem.2 (nthPrime j)).1
    omega
  have hwt2 : ∀ p < P_bound, guardVal r p ((y : r.D) : RatFunc ℚ) = 0 := by
    intro p hp
    have hsum0 : (∑ p ∈ Finset.range P_bound, (guardVal r p ((y : r.D) : RatFunc ℚ)).toNat) = 0 := by
      simp only [wt] at hwt_y; omega
    have hp0 := (Finset.sum_eq_zero_iff.mp hsum0) p (Finset.mem_range.mpr hp)
    have hnn := guardVal_nonneg_of_mem_D r p (y : r.D)
    omega
  have hwt3 : ∀ h ∈ H_x, ordPoly h ((y : r.D) : RatFunc ℚ) = 0 := by
    intro h hh
    have hsum0 : (∑ h ∈ H_x, (ordPoly h ((y : r.D) : RatFunc ℚ)).toNat) = 0 := by
      simp only [wt] at hwt_y; omega
    have hh0 := (Finset.sum_eq_zero_iff.mp hsum0) h hh
    obtain ⟨hhm, hhi, hne⟩ := hHx_props h hh
    have hnn := hmem.1 h hhm hhi hne
    omega
  have hy_poly : ∀ h : Polynomial ℚ, h.Monic → Irreducible h → (∀ i, h ≠ r.F i) →
      ordPoly h ((y : r.D) : RatFunc ℚ) = 0 := by
    intro h hhm hhi hne
    by_cases hh : h ∈ H_x
    · exact hwt3 h hh
    · have hx0 : ordPoly h ((x : r.D) : RatFunc ℚ) = 0 := by
        by_contra hne0
        apply hh
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset _).mpr ⟨hhm, hhi, hne0⟩, hne⟩)
      have hge := hmem.1 h hhm hhi hne
      have hle := hcoords.1 h hhm hhi hne
      omega
  have hy_guard : ∀ (p : ℕ) [Fact p.Prime], valTrans (r.β_trans p) ((y : r.D) : RatFunc ℚ) = 0 := by
    intro p _
    by_cases hp : p < P_bound
    · rw [← guardVal_of_prime]; exact hwt2 p hp
    · have hx0 := (hP p (Nat.not_lt.mp hp)).2
      have hge := (hmem.2 p).2
      have hle := (hcoords.2 p).2
      omega
  obtain ⟨sign, hsign, N, m, hm0, hyeq⟩ := primary_supported_repr r hy' hy_poly hy_guard
  obtain ⟨hodd, heven⟩ := nu_of_prod_U r hsign hm0 hyeq
  have hy_nu_le : ∀ j, 0 ≤ nu r j ((y : r.D) : RatFunc ℚ) ∧
      nu r j ((y : r.D) : RatFunc ℚ) ≤ (r0 : ℤ) := fun j =>
    ⟨(hmem.2 (nthPrime j)).1, le_trans (hcoords.2 (nthPrime j)).1 (hnu_le_r0 j)⟩
  have hm_abs : ∀ h : ℕ, |m h| ≤ (R : ℤ) := by
    intro h
    rcases stage_exhaust h with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h0 := heven 0
      simp only [mul_zero, ↓reduceIte, add_zero] at h0
      have hb0 := hy_nu_le 0
      have hu0 := hy_nu_le 1
      rw [hodd 0] at hu0
      have : (R : ℤ) = 2 * (r0 : ℤ) := by push_cast [R]; ring
      rw [abs_le]; omega
    · have hk := heven (k + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hk
      have hbk := hy_nu_le (2 * (k + 1))
      have huk0 := hy_nu_le (2 * k + 1)
      have huk1 := hy_nu_le (2 * (k + 1) + 1)
      rw [hodd k] at huk0
      rw [hodd (k + 1)] at huk1
      have : (R : ℤ) = 2 * (r0 : ℤ) := by push_cast [R]; ring
      rw [abs_le]; omega
    · have huk := hy_nu_le (2 * k + 1)
      rw [hodd k] at huk
      have : (R : ℤ) = 2 * (r0 : ℤ) := by push_cast [R]; ring
      rw [abs_le]; omega
  let supp : Finset ℕ := (Finset.range N).filter (fun h => m h ≠ 0)
  have hsupp_ne : supp.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ h ∈ Finset.range N, m h = 0 := by
      intro h hh
      by_contra hne0
      have : h ∈ supp := Finset.mem_filter.mpr ⟨hh, hne0⟩
      rw [hemp] at this
      exact Finset.notMem_empty h this
    have hprod1 : (∏ h ∈ Finset.range N, (Ufunc r.F r.K h) ^ (m h)) = 1 :=
      Finset.prod_eq_one fun h hh => by rw [hall0 h hh, zpow_zero]
    rw [hprod1, mul_one] at hyeq
    have hu : IsUnit (y : r.D) := by
      rw [isUnit_D_iff]
      rcases hsign with rfl | rfl
      · left; simpa using hyeq
      · right; simpa using hyeq
    exact hy_nu hu
  set i : ℕ := supp.max' hsupp_ne
  have hi_mem : i ∈ supp := Finset.max'_mem supp hsupp_ne
  have hi_lt_N : i < N := Finset.mem_range.mp (Finset.mem_filter.mp hi_mem).1
  have hmi_ne : m i ≠ 0 := (Finset.mem_filter.mp hi_mem).2
  have hm_above : ∀ h > i, m h = 0 := by
    intro h hh
    by_cases hlt : h < N
    · by_contra hne0
      have hmem_s : h ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hne0⟩
      have hle := Finset.le_max' supp h hmem_s
      omega
    · exact hm0 h (Nat.not_lt.mp hlt)
  have hi_gt_M : M_cut < i := by
    by_contra hle
    have hi_le : i ≤ M_cut := Nat.not_lt.mp hle
    have hall_nu0 : ∀ j, nu r j ((y : r.D) : RatFunc ℚ) = 0 := by
      intro j
      by_cases hj : j < J_cut
      · exact hwt1 j hj
      · have hj_ge : 2 * M_cut + 3 ≤ j := Nat.not_lt.mp hj
        have hsign_ne : sign ≠ 0 := by rcases hsign with rfl | rfl <;> norm_num
        have hCne : (RatFunc.C sign : RatFunc ℚ) ≠ 0 := ratFunc_C_ne_zero hsign_ne
        have hPne : (∏ h ∈ Finset.range N, (Ufunc r.F r.K h) ^ (m h)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun h _ => zpow_ne_zero _ (Ufunc_ne_zero r h)
        rw [hyeq]
        unfold nu
        rw [valTrans_mul (r.α_trans (nthPrime j)) hCne hPne,
            valTrans_prod (r.α_trans (nthPrime j)) _ _ (fun h _ => zpow_ne_zero _ (Ufunc_ne_zero r h))]
        have hC0 : valTrans (r.α_trans (nthPrime j)) (RatFunc.C sign) = 0 := by
          rcases hsign with rfl | rfl
          · simpa using valTrans_one (r.α_trans (nthPrime j))
          · rw [map_neg, map_one, valTrans_neg, valTrans_one]
        have hS0 : (∑ h ∈ Finset.range N,
            valTrans (r.α_trans (nthPrime j)) ((Ufunc r.F r.K h) ^ (m h))) = 0 := by
          refine Finset.sum_eq_zero fun h _ => ?_
          rw [valTrans_zpow (r.α_trans (nthPrime j)) (Ufunc_ne_zero r h)]
          by_cases hhi : h ≤ i
          · change m h * nu r j (Ufunc r.F r.K h) = 0
            rw [Ufunc_nu_vanish r M_cut h j (le_trans hhi hi_le) hj_ge, mul_zero]
          · rw [hm_above h (Nat.not_le.mp hhi), zero_mul]
        rw [hC0, hS0, add_zero]
    have hα0 : ∀ (p : ℕ) [Fact p.Prime], valTrans (r.α_trans p) ((y : r.D) : RatFunc ℚ) = 0 := by
      intro p hp
      obtain ⟨j, rfl⟩ := exists_nthPrime_eq hp.out
      exact hall_nu0 j
    exact hy_nu ((isUnit_D_iff r (y : r.D)).mpr
      (eq_one_or_neg_one_of_all_zero r hy' hy_poly hα0 hy_guard))
  have hmi_pos : 1 ≤ m i := by
    rcases stage_exhaust i with hi0 | ⟨k, hik⟩ | ⟨k, hik⟩
    · have hu0 : m (stageQ 0) = 0 := hm_above (stageQ 0) (by simp [stageQ, stageB] at hi0 ⊢; omega)
      have h0 := heven 0
      simp only [mul_zero, ↓reduceIte, add_zero] at h0
      rw [hu0, mul_zero, add_zero] at h0
      have hnn := (hy_nu_le 0).1
      rw [← hi0] at h0
      omega
    · have hu0 : m (stageQ k) = 0 :=
        hm_above (stageQ k) (by simp [stageQ, stageB] at hik ⊢; omega)
      have hu1 : m (stageQ (k + 1)) = 0 :=
        hm_above (stageQ (k + 1)) (by simp [stageQ, stageB] at hik ⊢; omega)
      have hk := heven (k + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hk
      rw [hu0, hu1] at hk
      have hnn := (hy_nu_le (2 * (k + 1))).1
      rw [← hik] at hk
      omega
    · have hk := hodd k
      have hnn := (hy_nu_le (2 * k + 1)).1
      rw [← hik] at hk
      omega
  have hmi_le_R : m i ≤ (R : ℤ) := (abs_le.mp (hm_abs i)).2
  let wp : WParam i :=
    { a := (m i).toNat
      ha_pos := by omega
      ha_le := by omega
      k := fun h => m h.1
      hk_abs := fun h => by
        have := hm_abs h.1
        omega }
  have hw_eq : wFunc r.F r.K i wp = ∏ h ∈ Finset.range N, (Ufunc r.F r.K h) ^ (m h) := by
    have htrim : (∏ h ∈ Finset.range N, (Ufunc r.F r.K h) ^ (m h)) =
        ∏ h ∈ Finset.range (i + 1), (Ufunc r.F r.K h) ^ (m h) := by
      refine (Finset.prod_subset (Finset.range_mono (by omega)) ?_).symm
      intro h _ hh
      rw [Finset.mem_range] at hh
      rw [hm_above h (by omega), zpow_zero]
    rw [htrim, Finset.prod_range_succ, mul_comm]
    unfold wFunc
    congr 1
    · have h1 : ((wp.a : ℕ) : ℤ) = m i := Int.toNat_of_nonneg (by omega)
      rw [← zpow_natCast, h1]
    · exact Fin.prod_univ_eq_prod_range (fun h => (Ufunc r.F r.K h) ^ (m h)) i
  refine ⟨i, by omega, wp, show (m i).toNat ≤ R by omega, ?_⟩
  rcases hsign with rfl | rfl
  · have hwy : wFunc r.F r.K i wp = ((y : r.D) : RatFunc ℚ) := by
      rw [hyeq, map_one, one_mul, hw_eq]
    refine ⟨hwy ▸ (y : r.D).2, ?_⟩
    have : (⟨wFunc r.F r.K i wp, hwy ▸ (y : r.D).2⟩ : r.D) = (y : r.D) := Subtype.ext hwy
    rw [this]
    exact y.2
  · have hwy : wFunc r.F r.K i wp = -((y : r.D) : RatFunc ℚ) := by
      rw [hyeq, map_neg, map_one, neg_one_mul, neg_neg, hw_eq]
    refine ⟨hwy ▸ r.D.neg_mem (y : r.D).2, ?_⟩
    have : (⟨wFunc r.F r.K i wp, hwy ▸ r.D.neg_mem (y : r.D).2⟩ : r.D) = -(y : r.D) :=
      Subtype.ext hwy
    rw [this]
    exact T.neg_mem y.2
lemma subring_atomic_of_conductor (r : RealizationData) (S : Subring r.D)
    (m : ℕ) (hm : 2 ≤ m)
    (hcond : ∀ d : r.D,
      (⟨(m : RatFunc ℚ) * (d : RatFunc ℚ), r.D.mul_mem (natCast_mem r.D m) d.2⟩ : r.D) ∈ S) :
    ∀ (k : ℕ) (z : S), z ≠ 0 → ¬ IsUnit z →
      (ordPoly Polynomial.X ((z : r.D) : RatFunc ℚ)).toNat = k →
      ∃ (u : Sˣ) (p : List S), (∀ a ∈ p, Irreducible a) ∧ z = (u : S) * p.prod := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro z hz hnu hk
    have hzD : (z : r.D) ≠ 0 := fun h => hz (Subtype.ext h)
    have hz' : ((z : r.D) : RatFunc ℚ) ≠ 0 := fun h => hzD (Subtype.ext h)
    have hX_ne_F : ∀ i, (Polynomial.X : Polynomial ℚ) ≠ r.F i := fun i => (F_ne_X r i).symm
    have hord_nn : 0 ≤ ordPoly Polynomial.X ((z : r.D) : RatFunc ℚ) :=
      ((mem_Dring_iff r hz').mp (z : r.D).2).1 Polynomial.X Polynomial.monic_X
        Polynomial.irreducible_X hX_ne_F
    by_cases hk1 : k ≤ 1
    · have hord1 : ordPoly Polynomial.X ((z : r.D) : RatFunc ℚ) ≤ 1 := by omega
      have hfin := finite_divisors_of_ordPoly_X_le_one r (z : r.D) hzD hord1
      exact atomic_of_bounded_decomp hnu (bounded_decomp_of_finite_divisors_D r S hz hfin)
    · have hk2 : 2 ≤ k := by omega
      have hord_ge2 : 2 ≤ ordPoly Polynomial.X ((z : r.D) : RatFunc ℚ) := by omega
      obtain ⟨P_z, hPz⟩ := r.val_eventually ((z : r.D) : RatFunc ℚ) hz'
      obtain ⟨N_m, hNm⟩ := r.a_congr m hm
      set n : ℕ := max P_z N_m
      have hd_mem : (aFunc r.F r.K n - 1) / (m : RatFunc ℚ) ∈ r.D := hNm n (le_max_right _ _)
      let d_a : r.D := ⟨(aFunc r.F r.K n - 1) / (m : RatFunc ℚ), hd_mem⟩
      have hm_ne : (m : RatFunc ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have ha_eq : aFunc r.F r.K n = 1 + (m : RatFunc ℚ) * (d_a : RatFunc ℚ) := by
        simp only [d_a]
        field_simp [hm_ne]
        ring
      let a_D : r.D := ⟨aFunc r.F r.K n, aFunc_mem_D r n⟩
      have ha_mem_S : a_D ∈ S := by
        have hmd := hcond d_a
        have h1 : a_D = 1 + ⟨(m : RatFunc ℚ) * (d_a : RatFunc ℚ),
            r.D.mul_mem (natCast_mem r.D m) d_a.2⟩ := Subtype.ext ha_eq
        rw [h1]
        exact S.add_mem S.one_mem hmd
      let a_S : S := ⟨a_D, ha_mem_S⟩
      have ha_irred : Irreducible a_S :=
        irreducible_subring_of_irreducible_D r S a_S (irreducible_aFunc_D r n)
      have ha_dvd_z : a_D ∣ (z : r.D) := by
        have haD_ne : a_D ≠ 0 := fun h => aFunc_ne_zero r n (congrArg Subtype.val h)
        rw [dvd_in_D_iff_coords r haD_ne hzD]
        have hz_mem := (mem_Dring_iff r hz').mp (z : r.D).2
        refine ⟨fun h hhm hhi hne => ?_, fun p hp => ?_⟩
        · change ordPoly h (aFunc r.F r.K n) ≤ _
          rw [ordPoly_aFunc r hhm hhi hne n]
          split_ifs with hhX
          · rw [hhX]; omega
          · exact hz_mem.1 h hhm hhi hne
        · refine ⟨?_, ?_⟩
          · obtain ⟨j, rfl⟩ := exists_nthPrime_eq hp.out
            change nu r j (aFunc r.F r.K n) ≤ nu r j ((z : r.D) : RatFunc ℚ)
            rw [nu_aFunc]
            split_ifs with hlt heq
            · exact (hz_mem.2 (nthPrime j)).1
            · have hjp : P_z ≤ nthPrime j :=
                le_trans (by omega) (le_nthPrime j)
              have hzeq : nu r j ((z : r.D) : RatFunc ℚ) =
                  ordPoly Polynomial.X ((z : r.D) : RatFunc ℚ) := (hPz (nthPrime j) hjp).1
              omega
            · have hjp : P_z ≤ nthPrime j :=
                le_trans (by omega) (le_nthPrime j)
              have hzeq : nu r j ((z : r.D) : RatFunc ℚ) =
                  ordPoly Polynomial.X ((z : r.D) : RatFunc ℚ) := (hPz (nthPrime j) hjp).1
              omega
          · change valTrans (r.β_trans p) (aFunc r.F r.K n) ≤ _
            rw [valTrans_β_aFunc r n p]
            exact (hz_mem.2 p).2
      have haD_ne : a_D ≠ 0 := fun h => aFunc_ne_zero r n (congrArg Subtype.val h)
      have hy_mem_D : ((z : r.D) : RatFunc ℚ) / aFunc r.F r.K n ∈ r.D :=
        (dvd_in_D_iff_div_mem r haD_ne).mp ha_dvd_z
      let y_D : r.D := ⟨((z : r.D) : RatFunc ℚ) / aFunc r.F r.K n, hy_mem_D⟩
      have hzy_eq : (z : r.D) = a_D * y_D := by
        apply Subtype.ext
        change ((z : r.D) : RatFunc ℚ) = aFunc r.F r.K n * (((z : r.D) : RatFunc ℚ) / aFunc r.F r.K n)
        exact (mul_div_cancel₀ _ (aFunc_ne_zero r n)).symm
      have hy_mem_S : y_D ∈ S := by
        have hdiff_eq : y_D - (z : r.D) =
            ⟨(m : RatFunc ℚ) * ((-(y_D * d_a) : r.D) : RatFunc ℚ),
              r.D.mul_mem (natCast_mem r.D m) (-(y_D * d_a)).2⟩ := by
          apply Subtype.ext
          change (y_D : RatFunc ℚ) - ((z : r.D) : RatFunc ℚ) =
            (m : RatFunc ℚ) * -((y_D : RatFunc ℚ) * (d_a : RatFunc ℚ))
          have h1 : ((z : r.D) : RatFunc ℚ) = aFunc r.F r.K n * (y_D : RatFunc ℚ) :=
            congrArg Subtype.val hzy_eq
          rw [h1, ha_eq]
          ring
        have hdiff_mem : y_D - (z : r.D) ∈ S := by
          rw [hdiff_eq]
          exact hcond (-(y_D * d_a))
        have hy_eq : y_D = (y_D - (z : r.D)) + (z : r.D) := by ring
        rw [hy_eq]
        exact S.add_mem hdiff_mem z.2
      let y_S : S := ⟨y_D, hy_mem_S⟩
      have hzy_S : z = a_S * y_S := Subtype.ext hzy_eq
      have hy_ne : y_S ≠ 0 := fun h0 => hz (by rw [hzy_S, h0, mul_zero])
      have hy_ord : ordPoly Polynomial.X ((y_S : r.D) : RatFunc ℚ) =
          ordPoly Polynomial.X ((z : r.D) : RatFunc ℚ) - 1 := by
        change ordPoly Polynomial.X (((z : r.D) : RatFunc ℚ) / aFunc r.F r.K n) = _
        rw [ordPoly_div Polynomial.irreducible_X hz' (aFunc_ne_zero r n),
            ordPoly_aFunc r Polynomial.monic_X Polynomial.irreducible_X hX_ne_F n]
        simp
      have hy_nu : ¬ IsUnit y_S := by
        intro hu
        have huD := (isUnit_subring_iff r S y_S).mp hu
        rw [isUnit_D_iff] at huD
        rcases huD with h1 | h2
        · rw [h1, ordPoly_one Polynomial.irreducible_X] at hy_ord; omega
        · rw [h2, ordPoly_neg Polynomial.irreducible_X,
              ordPoly_one Polynomial.irreducible_X] at hy_ord; omega
      have hy_k : (ordPoly Polynomial.X ((y_S : r.D) : RatFunc ℚ)).toNat = k - 1 := by omega
      obtain ⟨u, p, hp_irred, hy_eq⟩ := ih (k - 1) (by omega) y_S hy_ne hy_nu hy_k
      refine ⟨u, a_S :: p, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hcp
        · exact ha_irred
        · exact hp_irred c hcp
      · rw [hzy_S, hy_eq, List.prod_cons]
        ring
lemma qFunc_mem_D (r : RealizationData) (m : ℕ) : qFunc r.F r.K m ∈ r.D := by
  refine ⟨Ufunc_mem_B r (stageQ m), fun p hp => ?_⟩
  obtain ⟨j, rfl⟩ := exists_nthPrime_eq hp.out
  refine ⟨?_, by rw [r.q_val_β m (nthPrime j)]⟩
  rw [r.q_val_α m j]
  split_ifs <;> omega
lemma qFunc_not_isUnit_D (r : RealizationData) (m : ℕ) :
    ¬ IsUnit (⟨qFunc r.F r.K m, qFunc_mem_D r m⟩ : r.D) := by
  intro hu
  rw [isUnit_D_iff] at hu
  have h2 := r.q_val_α m (2 * m)
  simp only [↓reduceIte] at h2
  rcases hu with h | h
  · change qFunc r.F r.K m = 1 at h
    rw [h, valTrans_one] at h2
    omega
  · change qFunc r.F r.K m = -1 at h
    rw [h, valTrans_neg, valTrans_one] at h2
    omega
noncomputable def chainFunc (r : RealizationData) (n : ℕ) : RatFunc ℚ :=
  RatFunc.X ^ 2 / ∏ j ∈ Finset.range n, qFunc r.F r.K (2 * j)
lemma chainFunc_ne_zero (r : RealizationData) (n : ℕ) : chainFunc r n ≠ 0 := by
  unfold chainFunc
  refine div_ne_zero (pow_ne_zero 2 (algebraMap_ne_zero Polynomial.X_ne_zero)) ?_
  exact Finset.prod_ne_zero_iff.mpr fun j _ => qFunc_ne_zero r (2 * j)
lemma chainFunc_mem_D (r : RealizationData) (n : ℕ) : chainFunc r n ∈ r.D := by
  have hB : chainFunc r n ∈ r.B := by
    unfold chainFunc
    rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
    refine r.B.mul_mem (r.B.pow_mem (Subring.subset_closure (Or.inl ⟨Polynomial.X, rfl⟩)) 2) ?_
    exact r.B.prod_mem fun j _ => Ufunc_inv_mem_B r (stageQ (2 * j))
  refine ⟨hB, fun p hp => ?_⟩
  have hXne : (RatFunc.X : RatFunc ℚ) ≠ 0 := algebraMap_ne_zero Polynomial.X_ne_zero
  have hPne : (∏ j ∈ Finset.range n, qFunc r.F r.K (2 * j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => qFunc_ne_zero r (2 * j)
  constructor
  · obtain ⟨k, rfl⟩ := exists_nthPrime_eq hp.out
    unfold chainFunc
    rw [valTrans_div (r.α_trans (nthPrime k)) (pow_ne_zero 2 hXne) hPne,
        valTrans_pow (r.α_trans (nthPrime k)) hXne 2,
        valTrans_prod (r.α_trans (nthPrime k)) _ _ (fun j _ => qFunc_ne_zero r (2 * j))]
    have hXval : 1 ≤ valTrans (r.α_trans (nthPrime k)) RatFunc.X := by
      simp only [valTrans, evalTrans_X, r.α_val (nthPrime k)]
      split_ifs <;> omega
    have hsum_le : (∑ j ∈ Finset.range n,
        valTrans (r.α_trans (nthPrime k)) (qFunc r.F r.K (2 * j))) ≤ 2 := by
      by_cases hk4 : k / 4 ∈ Finset.range n
      · rw [Finset.sum_eq_single (k / 4)]
        · rw [r.q_val_α (2 * (k / 4)) k]
          split_ifs <;> omega
        · intro j _ hjk
          rw [r.q_val_α (2 * j) k]
          split_ifs <;> omega
        · intro hno; exact False.elim (hno hk4)
      · have h0 : (∑ j ∈ Finset.range n,
            valTrans (r.α_trans (nthPrime k)) (qFunc r.F r.K (2 * j))) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjk : j ≠ k / 4 := fun heq => hk4 (heq ▸ hj)
          rw [r.q_val_α (2 * j) k]
          split_ifs <;> omega
        omega
    omega
  · unfold chainFunc
    rw [valTrans_div (r.β_trans p) (pow_ne_zero 2 hXne) hPne,
        valTrans_pow (r.β_trans p) hXne 2,
        valTrans_prod (r.β_trans p) _ _ (fun j _ => qFunc_ne_zero r (2 * j))]
    have hX0 : valTrans (r.β_trans p) RatFunc.X = 0 := by
      simp [valTrans, evalTrans_X, r.β_val p]
    have hS0 : (∑ j ∈ Finset.range n, valTrans (r.β_trans p) (qFunc r.F r.K (2 * j))) = 0 :=
      Finset.sum_eq_zero fun j _ => r.q_val_β (2 * j) p
    rw [hX0, hS0]
    norm_num
lemma exists_strictMono_ideal_chain (r : RealizationData) :
    ∃ a : ℕ → r.D, StrictMono (fun n => Ideal.span ({a n} : Set r.D)) := by
  let a : ℕ → r.D := fun n => ⟨chainFunc r n, chainFunc_mem_D r n⟩
  refine ⟨a, strictMono_nat_of_lt_succ fun n => ?_⟩
  let qn : r.D := ⟨qFunc r.F r.K (2 * n), qFunc_mem_D r (2 * n)⟩
  have hrec : a n = qn * a (n + 1) := by
    apply Subtype.ext
    change chainFunc r n = qFunc r.F r.K (2 * n) * chainFunc r (n + 1)
    unfold chainFunc
    rw [Finset.prod_range_succ]
    have hqne := qFunc_ne_zero r (2 * n)
    have hPne : (∏ j ∈ Finset.range n, qFunc r.F r.K (2 * j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => qFunc_ne_zero r (2 * j)
    field_simp [hqne, hPne]
  have hle : Ideal.span ({a n} : Set r.D) ≤ Ideal.span ({a (n + 1)} : Set r.D) := by
    rw [Ideal.span_singleton_le_span_singleton]
    exact ⟨qn, by rw [hrec, mul_comm]⟩
  refine lt_of_le_not_ge hle ?_
  intro hge
  rw [Ideal.span_singleton_le_span_singleton] at hge
  obtain ⟨d, hd⟩ := hge
  have han1_ne : a (n + 1) ≠ 0 := fun h0 => chainFunc_ne_zero r (n + 1) (congrArg Subtype.val h0)
  have h1 : a (n + 1) * 1 = a (n + 1) * (qn * d) := by
    calc a (n + 1) * 1 = a (n + 1) := mul_one _
      _ = a n * d := hd
      _ = a (n + 1) * (qn * d) := by rw [hrec]; ring
  have hqnd : qn * d = 1 := (mul_left_cancel₀ han1_ne h1).symm
  exact qFunc_not_isUnit_D r (2 * n) (isUnit_iff_exists_inv.mpr ⟨d, hqnd⟩)
end A1
theorem main_of_realization_and_conductor
    (r : RealizationData)
    (hcond : ∀ (T : Subring r.D) (R : ℕ),
      (∀ I : ℕ, ∃ i ≥ I, ∃ wp : WParam i,
        wp.a ≤ R ∧ ∃ hw : wFunc r.F r.K i wp ∈ r.D, (⟨wFunc r.F r.K i wp, hw⟩ : r.D) ∈ T) →
      ∃ m : ℕ, 0 < m ∧ ∀ d : r.D,
        (⟨(m : RatFunc ℚ) * (d : RatFunc ℚ), r.D.mul_mem (natCast_mem r.D m) d.2⟩ : r.D) ∈ T) :
    IsFractionRing r.D (RatFunc ℚ) ∧
    (∀ S : Subring r.D,
      ∀ x : S, x ≠ 0 → ¬ IsUnit x →
        ∃ (u : Sˣ) (p : List S), (∀ a ∈ p, Irreducible a) ∧ x = (u : S) * p.prod) ∧
    ∃ a : ℕ → r.D, StrictMono (fun n => Ideal.span ({a n} : Set r.D)) := by
  refine ⟨A1.isFractionRing_D r, fun S => ?_, A1.exists_strictMono_ideal_chain r⟩
  by_cases hbd : ∀ x : S, x ≠ 0 → ∃ B : ℕ, ∀ L, A1.HasDecomp x L → L ≤ B
  · intro x hx hnu
    exact A1.atomic_of_bounded_decomp hnu (hbd x hx)
  · push Not at hbd
    obtain ⟨x0, hx0, hunb⟩ := hbd
    obtain ⟨R, hR⟩ := A1.subring_divisors_wFunc r S x0 hx0
      (fun B => let ⟨L, h1, h2⟩ := hunb B; ⟨L, h2, h1⟩)
    obtain ⟨m, hm_pos, hm_cond⟩ := hcond S R hR
    have hm'_cond : ∀ d : r.D,
        (⟨((2 * m : ℕ) : RatFunc ℚ) * (d : RatFunc ℚ),
          r.D.mul_mem (natCast_mem r.D (2 * m)) d.2⟩ : r.D) ∈ S := by
      intro d
      let d2 : r.D := ⟨(2 : RatFunc ℚ) * (d : RatFunc ℚ),
        r.D.mul_mem (natCast_mem r.D 2) d.2⟩
      have h1 := hm_cond d2
      have heq : (⟨((2 * m : ℕ) : RatFunc ℚ) * (d : RatFunc ℚ),
            r.D.mul_mem (natCast_mem r.D (2 * m)) d.2⟩ : r.D) =
          ⟨(m : RatFunc ℚ) * (d2 : RatFunc ℚ),
            r.D.mul_mem (natCast_mem r.D m) d2.2⟩ := by
        apply Subtype.ext
        change ((2 * m : ℕ) : RatFunc ℚ) * (d : RatFunc ℚ) =
          (m : RatFunc ℚ) * ((2 : RatFunc ℚ) * (d : RatFunc ℚ))
        push_cast; ring
      rw [heq]
      exact h1
    intro z hz hnu
    exact A1.subring_atomic_of_conductor r S (2 * m) (by omega) hm'_cond
      (ordPoly Polynomial.X ((z : r.D) : RatFunc ℚ)).toNat z hz hnu rfl
end OMA.P_arxiv_2611_31549

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_31549.main := by
  obtain ⟨r⟩ := OMA.P_arxiv_2611_31549.exists_realizationData
  exact ⟨r.D, OMA.P_arxiv_2611_31549.main_of_realization_and_conductor r
    (OMA.P_arxiv_2611_31549.exists_conductor_of_seq r)⟩
