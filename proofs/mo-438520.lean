import OMAStatements.S_mo_438520

namespace OMA.S_mo_438520

open scoped BigOperators
open MvPolynomial Filter Topology

private noncomputable def simpleModes (L n T : ℕ) : Fin L ↪ Mode (n + 1) :=
  ⟨fun i => (i.val, Finsupp.single 0 (min i.val T)),
    fun _ _ h => Fin.ext (congrArg Prod.fst h)⟩

private theorem simpleModes_spec (L n T : ℕ) (i : Fin L) :
    (simpleModes L n T i).1 ≤ L * L ∧
      (simpleModes L n T i).2.degree = min (simpleModes L n T i).1 T :=
  ⟨i.isLt.le.trans (Nat.le_mul_of_pos_right L (Nat.zero_lt_of_lt i.isLt)),
    Finsupp.degree_single _ _⟩

private theorem bound_le {L n T : ℕ} (m : Fin L ↪ Mode (n + 1))
    (hm : ∀ i, (m i).2.degree = min (m i).1 T) :
    bound L (n + 1) T ≤ ∑ i, (m i).1 := by
  by_cases hc : ∀ i, (m i).1 ≤ L * L
  · exact Nat.sInf_le ⟨m, fun i => ⟨hc i, hm i⟩, rfl⟩
  · obtain ⟨i, hi⟩ := not_forall.mp hc
    have hs : (m i).1 ≤ ∑ j, (m j).1 :=
      Finset.single_le_sum (f := fun j => (m j).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hsimple : bound L (n + 1) T ≤ ∑ j, (simpleModes L n T j).1 :=
      Nat.sInf_le ⟨simpleModes L n T, simpleModes_spec L n T, rfl⟩
    have hsum : (∑ j, (simpleModes L n T j).1) ≤ L * L := by
      calc
        _ ≤ ∑ _j : Fin L, L := Finset.sum_le_sum (fun j _ => j.isLt.le)
        _ = _ := by simp
    omega

private theorem bound_witness (L n T : ℕ) :
    ∃ m : Fin L ↪ Mode (n + 1), (∀ i, (m i).2.degree = min (m i).1 T) ∧
      bound L (n + 1) T = ∑ i, (m i).1 := by
  obtain ⟨m, hm, hb⟩ := Nat.sInf_mem (s := {b : ℕ | ∃ m : Fin L ↪ Mode (n + 1),
    (∀ i, (m i).1 ≤ L * L ∧ (m i).2.degree = min (m i).1 T) ∧
      b = ∑ i, (m i).1}) ⟨_, simpleModes L n T, simpleModes_spec L n T, rfl⟩
  exact ⟨m, fun i => (hm i).2, hb⟩

private theorem eval_good {n : ℕ} {p : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (x : Fin n → ℂ) (z : ℂ) :
    eval (fun i => x i * z) p = eval x p * z ^ d := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, eval_monomial, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show ∑ i ∈ a.support, a i = d from (hp.degree_eq_sum_deg_support ha).symm]
  ring

private noncomputable def rayPoly {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (T : ℕ) : Polynomial (MvPolynomial (Fin n) ℂ) :=
  ∑ e ∈ Finset.range (T + 1), Polynomial.monomial e (homogeneousComponent e p)

private noncomputable def direction {n : ℕ} (θ : Fin n → ℂ) :
    MvPolynomial (Fin n) ℂ := ∑ v, C (θ v) * X v

private noncomputable def taylorPoly {n : ℕ}
    (ell : MvPolynomial (Fin n) ℂ) (c : ℕ → ℂ) (B : ℕ) :
    Polynomial (MvPolynomial (Fin n) ℂ) :=
  ∑ k ∈ Finset.range B, Polynomial.monomial k (C (c k) * ell ^ k)

private noncomputable def reducedCoeff {n : ℕ}
    (p ell : MvPolynomial (Fin n) ℂ) (c : ℕ → ℂ) (T d : ℕ) :
    MvPolynomial (Fin n) ℂ :=
  ∑ e ∈ Finset.range (min d T + 1),
    C (c (d - e)) * (homogeneousComponent e p * ell ^ (min d T - e))

private theorem direction_homogeneous {n : ℕ} (θ : Fin n → ℂ) :
    (direction θ).IsHomogeneous 1 := by
  exact (homogeneousSubmodule (Fin n) ℂ 1).sum_mem
    (fun v _ => isHomogeneous_C_mul_X _ _)

private theorem reduced_homogeneous {n : ℕ}
    (p ell : MvPolynomial (Fin n) ℂ) (c : ℕ → ℂ) (T d : ℕ)
    (hell : ell.IsHomogeneous 1) :
    (reducedCoeff p ell c T d).IsHomogeneous (min d T) := by
  refine (homogeneousSubmodule (Fin n) ℂ _).sum_mem (fun e he => ?_)
  have he' : e ≤ min d T := by simpa using Finset.mem_range.mp he
  have hh := (homogeneousComponent_isHomogeneous (n := e) (φ := p)).mul
    (hell.pow (min d T - e))
  simpa [Nat.add_sub_of_le he'] using hh.C_mul (c (d - e))

private theorem rayPoly_eval {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (T : ℕ) (hp : p.totalDegree ≤ T) (x : Fin n → ℂ) (z : ℂ) :
    (rayPoly p T).eval₂ (eval x) z = eval (fun i => x i * z) p := by
  have hsum : (∑ e ∈ Finset.range (T + 1), homogeneousComponent e p) = p := by
    refine (Finset.sum_subset (f := fun e => homogeneousComponent e p)
      (Finset.range_mono (Nat.succ_le_succ hp)) ?_).symm.trans (sum_homogeneousComponent p)
    intro e _ he
    exact homogeneousComponent_eq_zero e p (by simpa using he)
  conv_rhs => rw [← hsum]
  simp [rayPoly, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial,
    eval_good (homogeneousComponent_isHomogeneous ..)]

private theorem taylorPoly_eval {n : ℕ} (θ : Fin n → ℂ) (c : ℕ → ℂ) (B : ℕ)
    (x : Fin n → ℂ) (z : ℂ) :
    (taylorPoly (direction θ) c B).eval₂ (eval x) z =
      ∑ k ∈ Finset.range B, c k * ((∑ v, θ v * x v) * z) ^ k := by
  simp [taylorPoly, direction, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial,
    map_sum, mul_pow, mul_assoc]

private theorem rayPoly_coeff {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (T e : ℕ) :
    (rayPoly p T).coeff e = if e ≤ T then homogeneousComponent e p else 0 := by
  classical
  simp [rayPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']

private theorem taylorPoly_coeff {n : ℕ} (ell : MvPolynomial (Fin n) ℂ)
    (c : ℕ → ℂ) {B k : ℕ} (hk : k < B) :
    (taylorPoly ell c B).coeff k = C (c k) * ell ^ k := by
  classical
  simp [taylorPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', hk]

/-- Extract the common power of the direction form from each Taylor coefficient. -/
private theorem coeff_product {n : ℕ} (p ell : MvPolynomial (Fin n) ℂ)
    (c : ℕ → ℂ) (T B d : ℕ) (hd : d < B) :
    (rayPoly p T * taylorPoly ell c B).coeff d =
      ell ^ (d - min d T) * reducedCoeff p ell c T d := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hsub : Finset.range (min d T + 1) ⊆ Finset.range (d + 1) :=
    Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub (fun e he hnot => by
    rw [rayPoly_coeff, if_neg, zero_mul]
    simp only [Finset.mem_range] at he hnot
    omega)]
  simp only [reducedCoeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Finset.mem_range] at he
  rw [rayPoly_coeff, if_pos (by omega), taylorPoly_coeff _ _ (by omega)]
  have hpow : ell ^ (d - e) = ell ^ (d - min d T) * ell ^ (min d T - e) := by
    rw [← pow_add, show d - min d T + (min d T - e) = d - e by omega]
  rw [hpow]
  ring


private noncomputable def exponents (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.Nat.antidiagonalTuple n d).map Finsupp.equivFunOnFinite.symm.toEmbedding

private theorem mem_exponents {n d : ℕ} {a : Fin n →₀ ℕ} :
    a ∈ exponents n d ↔ a.degree = d := by
  simp [exponents, Finsupp.degree_eq_sum, Finset.Nat.mem_antidiagonalTuple]

private def modeEmbedding (n d : ℕ) : (Fin n →₀ ℕ) ↪ Mode n :=
  ⟨fun a => (d, a), fun _ _ h => congrArg Prod.snd h⟩

private theorem modeEmbedding_apply {n d : ℕ} (a : Fin n →₀ ℕ) :
    modeEmbedding n d a = (d, a) := rfl

private noncomputable def modes (n T B : ℕ) : Finset (Mode n) := by
  classical
  exact (Finset.range B).biUnion fun d => (exponents n (min d T)).map (modeEmbedding n d)

private theorem mem_modes {n T B : ℕ} {m : Mode n} :
    m ∈ modes n T B ↔ m.1 < B ∧ m.2.degree = min m.1 T := by
  classical
  rcases m with ⟨d, a⟩
  simp [modes, Finset.mem_biUnion, Finset.mem_map, modeEmbedding_apply, mem_exponents]

private theorem sum_modes {n T B : ℕ} (f : Mode n → ℂ) :
    (∑ m ∈ modes n T B, f m) =
      ∑ d ∈ Finset.range B, ∑ a ∈ exponents n (min d T), f (d, a) := by
  classical
  unfold modes
  rw [Finset.sum_biUnion]
  · simp [Finset.sum_map, modeEmbedding_apply]
  · intro d _ e _ hde
    refine Finset.disjoint_left.mpr fun m h₁ h₂ => hde ?_
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h₁
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp h₂
    exact congrArg Prod.fst (ha.trans hb.symm)

private theorem eval_homogeneous_sum {n d : ℕ} {q : MvPolynomial (Fin n) ℂ}
    (hq : q.IsHomogeneous d) (x : Fin n → ℂ) :
    eval x q = ∑ a ∈ exponents n d, coeff a q * eval x (monomial a 1) := by
  classical
  have hs : q.support ⊆ exponents n d := by
    intro a ha
    rw [mem_exponents, Finsupp.degree]
    exact (hq.degree_eq_sum_deg_support ha).symm
  conv_lhs => rw [q.as_sum]
  simp only [map_sum, eval_monomial, one_mul]
  exact Finset.sum_subset hs fun a _ ha => by
    rw [notMem_support_iff.mp ha, zero_mul]

private noncomputable def basisEval {n : ℕ} (ell : MvPolynomial (Fin n) ℂ)
    (T : ℕ) (m : Mode n) (x : Fin n → ℂ) : ℂ :=
  eval x ell ^ (m.1 - min m.1 T) * eval x (monomial m.2 1)

private theorem poly_split {n : ℕ} (q : Polynomial (MvPolynomial (Fin n) ℂ))
    (B N : ℕ) (hq : q.natDegree < B + N) (x : Fin n → ℂ) (z : ℂ) :
    q.eval₂ (eval x) z =
      (∑ d ∈ Finset.range B, eval x (q.coeff d) * z ^ d) +
      z ^ B * ∑ d ∈ Finset.range N, eval x (q.coeff (B + d)) * z ^ d := by
  conv_lhs => rw [q.as_sum_range' _ hq]
  simp only [Finset.sum_range_add, Polynomial.eval₂_add, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_monomial, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  rw [pow_add]
  ring

private theorem poly_degree {n : ℕ} (p ell : MvPolynomial (Fin n) ℂ)
    (c : ℕ → ℂ) (T B : ℕ) :
    (rayPoly p T * taylorPoly ell c B).natDegree < B + (T + 1) := by
  have h₁ : (rayPoly p T).natDegree ≤ T := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have h₂ : (taylorPoly ell c B).natDegree ≤ B := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    exact (Polynomial.natDegree_monomial_le _).trans (Finset.mem_range.mp hi).le
  exact Polynomial.natDegree_mul_le.trans_lt (by omega)

private theorem poly_low {n : ℕ} (p ell : MvPolynomial (Fin n) ℂ)
    (hell : ell.IsHomogeneous 1) (c : ℕ → ℂ) (T B : ℕ) (x : Fin n → ℂ) (z : ℂ) :
    (∑ d ∈ Finset.range B, eval x ((rayPoly p T * taylorPoly ell c B).coeff d) * z ^ d) =
      ∑ m ∈ modes n T B, (coeff m.2 (reducedCoeff p ell c T m.1) * z ^ m.1) *
        basisEval ell T m x := by
  rw [sum_modes]
  apply Finset.sum_congr rfl
  intro d hd
  rw [coeff_product _ _ _ _ _ _ (Finset.mem_range.mp hd), map_mul, map_pow,
    eval_homogeneous_sum (reduced_homogeneous p ell c T d hell),
    Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  unfold basisEval
  ring

private noncomputable def taylorCoeff (φ : ℂ → ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k φ 0 / (k.factorial : ℂ)

private theorem eval_ray_analytic {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) :
    AnalyticAt ℂ (fun z : ℂ => eval (fun v => x v * z) p) 0 := by
  conv in eval _ p => rw [p.as_sum]
  simp only [map_sum, eval_monomial, Finsupp.prod]
  apply Finset.analyticAt_fun_sum
  intro a _
  have h := (a.support).analyticAt_fun_prod
    (𝕜 := ℂ) (f := fun v (z : ℂ) => (x v * z) ^ a v) (c := 0) (fun _ _ => by fun_prop)
  fun_prop

private theorem entry_expansion {n : ℕ} (p : MvPolynomial (Fin n) ℂ)
    (φ : ℂ → ℂ) (T B : ℕ) (hp : p.totalDegree ≤ T) (hφ : AnalyticAt ℂ φ 0)
    (x θ : Fin n → ℂ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ z,
      eval (fun v => x v * z) p * φ ((∑ v, θ v * x v) * z) =
        (∑ m ∈ modes n T B,
          (coeff m.2 (reducedCoeff p (direction θ) (taylorCoeff φ) T m.1) * z ^ m.1) *
            basisEval (direction θ) T m x) + z ^ B * H z := by
  let v : ℂ := ∑ j, θ j * x j
  let q := rayPoly p T * taylorPoly (direction θ) (taylorCoeff φ) B
  obtain ⟨F, hFa, hF⟩ := hφ.exists_eq_sum_add_pow_mul B
  have hF' (z : ℂ) :
      φ z = (∑ k ∈ Finset.range B, taylorCoeff φ k * z ^ k) + z ^ B * F z := by
    rw [hF z]
    simp only [smul_eq_mul, taylorCoeff]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  let H₁ (z : ℂ) := ∑ d ∈ Finset.range (T + 1), eval x (q.coeff (B + d)) * z ^ d
  let H₂ (z : ℂ) := eval (fun j => x j * z) p * (v ^ B * F (v * z))
  have h₁ : AnalyticAt ℂ H₁ 0 := by
    apply Finset.analyticAt_fun_sum
    intro d _
    fun_prop
  have h₂ : AnalyticAt ℂ H₂ 0 := by
    have hg : AnalyticAt ℂ (fun z : ℂ => F (v * z)) 0 := by
      apply AnalyticAt.comp (f := fun z : ℂ => v * z)
      · simpa using hFa
      · fun_prop
    have hP := eval_ray_analytic p x
    change AnalyticAt ℂ
      (fun z : ℂ => eval (fun j => x j * z) p * (v ^ B * F (v * z))) 0
    exact hP.fun_mul ((analyticAt_const (v := v ^ B)).fun_mul hg)
  refine ⟨fun z => H₁ z + H₂ z, by fun_prop, fun z => ?_⟩
  have hq : q.eval₂ (eval x) z =
      eval (fun j => x j * z) p * ∑ k ∈ Finset.range B, taylorCoeff φ k * (v * z) ^ k := by
    simp [q, v, Polynomial.eval₂_mul, rayPoly_eval p T hp, taylorPoly_eval]
  have hsplit := poly_split q B (T + 1) (poly_degree p _ _ T B) x z
  rw [poly_low p (direction θ) (direction_homogeneous θ)] at hsplit
  change eval (fun j => x j * z) p * φ (v * z) = _
  rw [hF', mul_add, ← hq, hsplit, mul_pow]
  change _ + z ^ B * H₁ z + _ = _
  dsimp only [H₂]
  ring

private theorem analytic_det {L : ℕ} {f : Fin L → Fin L → ℂ → ℂ}
    (hf : ∀ i j, AnalyticAt ℂ (f i j) 0) :
    AnalyticAt ℂ (fun z => (Matrix.of fun i j => f i j z).det) 0 := by
  simp only [Matrix.det_apply', Matrix.of_apply]
  apply Finset.analyticAt_fun_sum
  intro σ _
  have h := Finset.univ.analyticAt_fun_prod (f := fun i => f (σ i) i)
    (fun i _ => hf (σ i) i)
  fun_prop


private theorem det_sum_rows {L : ℕ} {M : Type} (S : Finset M)
    (u : Fin L → M → Fin L → ℂ) :
    (Matrix.of fun i j => ∑ m ∈ S, u i m j).det =
      ∑ r ∈ Fintype.piFinset (fun _ : Fin L => S), (Matrix.of fun i j => u i (r i) j).det := by
  have h := (Matrix.detRowAlternating (R := ℂ) (n := Fin L)).toMultilinearMap.map_sum_finset
    u (fun _ => S)
  change (Matrix.of fun i : Fin L => ∑ m ∈ S, u i m).det =
    ∑ r ∈ Fintype.piFinset (fun _ : Fin L => S), (Matrix.of fun i => u i (r i)).det at h
  have hL : (fun i j => ∑ m ∈ S, u i m j) = (fun i => ∑ m ∈ S, u i m) := by
    funext i j
    exact (Finset.sum_apply j S (u i)).symm
  rw [hL]
  exact h

private theorem det_scale_rows {L : ℕ} (v : Fin L → ℂ) (u : Fin L → Fin L → ℂ) :
    (Matrix.of fun i j => v i * u i j).det = (∏ i, v i) * (Matrix.of u).det := by
  simpa only [Matrix.of_apply] using Matrix.det_mul_column v (Matrix.of u)

/-- Expand the determinant by choosing one Taylor term or remainder in each row. -/
private theorem lower_bound {L n T : ℕ}
    (p : Fin L → MvPolynomial (Fin (n + 1)) ℂ) (φ : Fin L → ℂ → ℂ)
    (ζ : Fin L → Fin (n + 1) → ℂ) (θ : Fin (n + 1) → ℂ)
    (hp : ∀ i, (p i).totalDegree ≤ T) (hφ : ∀ i, AnalyticAt ℂ (φ i) 0) :
    (bound L (n + 1) T : ℕ∞) ≤ analyticOrderAt (rayDet p φ ζ θ) 0 := by
  classical
  let B := bound L (n + 1) T
  let ell := direction θ
  let c (i : Fin L) (m : Mode (n + 1)) :=
    coeff m.2 (reducedCoeff (p i) ell (taylorCoeff (φ i)) T m.1)
  have hEntry (i j : Fin L) := entry_expansion (p i) (φ i) T B (hp i) (hφ i) (ζ j) θ
  choose H hH hExpand using hEntry
  let S := insert none ((modes (n + 1) T B).map Function.Embedding.some)
  let e (o : Option (Mode (n + 1))) : ℕ := o.elim B Prod.fst
  let u (i : Fin L) (o : Option (Mode (n + 1))) (j : Fin L) (z : ℂ) : ℂ :=
    match o with
    | none => H i j z
    | some m => c i m * basisEval ell T m (ζ j)
  let choices := Fintype.piFinset (fun _ : Fin L => S)
  let degree (r : Fin L → Option (Mode (n + 1))) : ℕ := ∑ i, e (r i)
  let D (r : Fin L → Option (Mode (n + 1))) (z : ℂ) :=
    (Matrix.of fun i j => u i (r i) j z).det
  have hD (r : Fin L → Option (Mode (n + 1))) : AnalyticAt ℂ (D r) 0 := by
    apply analytic_det
    intro i j
    cases hr : r i with
    | none => simpa only [hr, u] using hH i j
    | some m => simp only [u]; fun_prop
  have hRow (z : ℂ) (i j : Fin L) :
      eval (fun v => ζ j v * z) (p i) * φ i ((∑ v, θ v * ζ j v) * z) =
        ∑ o ∈ S, z ^ e o * u i o j z := by
    rw [hExpand i j z]
    have hn : (none : Option (Mode (n + 1))) ∉
        (modes (n + 1) T B).map Function.Embedding.some := by
      intro h
      obtain ⟨m, _, hm⟩ := Finset.mem_map.mp h
      cases (show some m = (none : Option (Mode (n + 1))) from hm)
    simp only [S, Finset.sum_insert hn, Finset.sum_map]
    change _ = z ^ B * H i j z + ∑ m ∈ modes (n + 1) T B,
      z ^ m.1 * (c i m * basisEval ell T m (ζ j))
    rw [add_comm (z ^ B * H i j z)]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    change (c i m * z ^ m.1) * _ = z ^ m.1 * (c i m * _)
    ring
  have hDet (z : ℂ) :
      rayDet p φ ζ θ z = ∑ r ∈ choices, z ^ degree r * D r z := by
    unfold rayDet
    simp_rw [hRow z]
    rw [det_sum_rows]
    apply Finset.sum_congr rfl
    intro r _
    rw [det_scale_rows (fun i => z ^ e (r i)) (fun i j => u i (r i) j z),
      Finset.prod_pow_eq_pow_sum]
  -- A choice of small total degree contains no remainder and repeats an evaluation row.
  have hZero (r : Fin L → Option (Mode (n + 1))) (hr : r ∈ choices)
      (hlt : degree r < B) (z : ℂ) : D r z = 0 := by
    have hsome (i : Fin L) : r i ≠ none := by
      intro hi
      have hle : e (r i) ≤ degree r :=
        Finset.single_le_sum (f := fun j => e (r j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [hi, e, Option.elim] at hle
      omega
    let m (i : Fin L) := (r i).getD (0, 0)
    have hm (i : Fin L) : r i = some (m i) := by
      cases hi : r i with
      | none => exact (hsome i hi).elim
      | some k => simp [m, hi]
    have hmem (i : Fin L) : m i ∈ modes (n + 1) T B := by
      have hi : r i ∈ S := Fintype.mem_piFinset.mp hr i
      simpa [hm i, S] using hi
    have hNot : ¬ Function.Injective m := by
      intro hinj
      have hle := bound_le (T := T) (⟨m, hinj⟩ : Fin L ↪ Mode (n + 1))
        (fun i => (mem_modes.mp (hmem i)).2)
      have hd : degree r = ∑ i, (m i).1 := by
        apply Finset.sum_congr rfl
        intro i _
        simp [hm i, e]
      change B ≤ ∑ i, (m i).1 at hle
      omega
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hNot
    unfold D
    simp only [hm, u]
    let A := Matrix.of fun i j => basisEval ell T (m i) (ζ j)
    have hA : A.det = 0 := by
      apply Matrix.det_zero_of_row_eq (M := A) hne
      funext k
      simp [A, hij]
    rw [det_scale_rows (fun i => c i (m i)) (fun i j => basisEval ell T (m i) (ζ j))]
    change _ * A.det = _
    rw [hA, mul_zero]
  let Q (r : Fin L → Option (Mode (n + 1))) (z : ℂ) :=
    if B ≤ degree r then z ^ (degree r - B) * D r z else 0
  have hQ (r : Fin L → Option (Mode (n + 1))) : AnalyticAt ℂ (Q r) 0 := by
    unfold Q
    split_ifs
    · have h := hD r
      fun_prop
    · fun_prop
  have hFactor (z : ℂ) : rayDet p φ ζ θ z = z ^ B * ∑ r ∈ choices, Q r z := by
    rw [hDet, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    by_cases hb : B ≤ degree r
    · simp only [Q, if_pos hb]
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hb]
    · simp [Q, hb, hZero r hr (Nat.lt_of_not_ge hb) z]
  have hA := choices.analyticAt_fun_sum (fun r _ => hQ r)
  have hRay : AnalyticAt ℂ (rayDet p φ ζ θ) 0 := by
    rw [show rayDet p φ ζ θ = fun z => z ^ B * ∑ r ∈ choices, Q r z from funext hFactor]
    fun_prop
  refine (natCast_le_analyticOrderAt hRay).mpr ⟨_, hA, ?_⟩
  exact Filter.Eventually.of_forall fun z => by simpa using hFactor z


/-- Distinct monomials have an invertible evaluation matrix over `ℂ`. -/
private theorem exists_eval_det {L n : ℕ} (a : Fin L → Fin n →₀ ℕ)
    (ha : Function.Injective a) :
    ∃ ζ : Fin L → Fin n → ℂ,
      (Matrix.of fun i j => eval (ζ j) (monomial (a i) 1)).det ≠ 0 := by
  classical
  let v (x : Fin n → ℂ) (i : Fin L) : ℂ := eval x (monomial (a i) 1)
  let b := Pi.basisFun ℂ (Fin L)
  have hspan : Submodule.span ℂ (Set.range v) = ⊤ := by
    rw [← Submodule.dualAnnihilator_eq_bot_iff, Submodule.eq_bot_iff]
    intro f hf
    let P : MvPolynomial (Fin n) ℂ := ∑ i, C (f (b i)) * monomial (a i) 1
    have hP : P = 0 := by
      apply MvPolynomial.funext
      intro x
      have hz : f (v x) = 0 :=
        (Submodule.mem_dualAnnihilator f).mp hf _ (Submodule.subset_span (Set.mem_range_self x))
      have he := congrArg f (b.sum_repr (v x))
      simp only [map_sum, map_smul, smul_eq_mul] at he
      have hc (i : Fin L) : b.repr (v x) i = v x i := by
        simp [b]
      simp_rw [hc] at he
      simp only [P, map_sum, map_mul, eval_C, map_zero]
      rw [← hz, ← he]
      exact Finset.sum_congr rfl fun i _ => mul_comm (f (b i)) (v x i)
    apply b.ext
    intro i
    have hcoeff := congrArg (coeff (a i)) hP
    simpa [P, coeff_sum, C_mul_monomial, coeff_monomial, ha.eq_iff,
      Finset.sum_ite_eq'] using hcoeff
  obtain ⟨s, hs, hsp, hli⟩ := exists_linearIndependent ℂ (Set.range v)
  let _ : Finite s := hli.finite
  let _ : Fintype s := Fintype.ofFinite s
  let b' : Module.Basis s ℂ (Fin L → ℂ) := Module.Basis.mk hli (by simp [hsp, hspan])
  have hc : Fintype.card s = L := by
    rw [← Module.finrank_eq_card_basis b']
    simp
  let f := b'.reindex (Fintype.equivFinOfCardEq hc)
  have hf (i : Fin L) : f i ∈ Set.range v := by
    apply hs
    simpa only [f, Module.Basis.reindex_apply, b', Module.Basis.mk_apply] using
      ((Fintype.equivFinOfCardEq hc).symm i).prop
  choose ζ hζ using fun i => (Set.mem_range.mp (hf i))
  refine ⟨ζ, ?_⟩
  have hm : (Matrix.of fun i j => v (ζ i) j) = (Matrix.of f) := by
    ext i j
    exact congrFun (hζ i) j
  have hdet := (b.isUnit_det f).ne_zero
  rw [Pi.basisFun_det_apply, ← hm, ← Matrix.det_transpose] at hdet
  exact hdet

private theorem sharpness (L n T : ℕ) :
    ∃ (p : Fin L → MvPolynomial (Fin (n + 1)) ℂ) (φ : Fin L → ℂ → ℂ)
        (ζ : Fin L → Fin (n + 1) → ℂ) (θ : Fin (n + 1) → ℂ),
      (∀ i, (p i).totalDegree ≤ T) ∧ (∀ i z, AnalyticAt ℂ (φ i) z) ∧
      analyticOrderAt (rayDet p φ ζ θ) 0 = (bound L (n + 1) T : ℕ∞) := by
  classical
  obtain ⟨m, hm, hsum⟩ := bound_witness L n T
  let a (i : Fin L) := (m i).2
  let d (i : Fin L) := (m i).1
  let k (i : Fin L) := d i - min (d i) T
  -- With a coordinate as the direction form, the basis evaluations are distinct monomials.
  let a' (i : Fin L) := a i + Finsupp.single 0 (k i)
  have ha (i : Fin L) : (a i).degree = min (d i) T := hm i
  have hd (i : Fin L) : (a' i).degree = d i := by
    simp only [a', map_add, Finsupp.degree_single, ha, k]
    omega
  have hi : Function.Injective a' := by
    intro i j hij
    have hdeg : d i = d j := by simpa only [hd] using congrArg Finsupp.degree hij
    have hk : k i = k j := by simp [k, hdeg]
    apply m.injective
    refine Prod.ext hdeg ?_
    have hEq : a i + Finsupp.single 0 (k j) = a j + Finsupp.single 0 (k j) := by
      simpa only [a', hk] using hij
    exact add_right_cancel hEq
  obtain ⟨ζ, hζ⟩ := exists_eval_det a' hi
  let p (i : Fin L) : MvPolynomial (Fin (n + 1)) ℂ := monomial (a i) 1
  let φ (i : Fin L) (z : ℂ) : ℂ := z ^ k i
  let θ (i : Fin (n + 1)) : ℂ := if i = 0 then 1 else 0
  let A : Matrix (Fin L) (Fin L) ℂ := Matrix.of fun i j => eval (ζ j) (monomial (a' i) 1)
  have hp (i : Fin L) : (p i).totalDegree ≤ T := by
    change (monomial (a i) (1 : ℂ)).totalDegree ≤ T
    rw [totalDegree_monomial _ one_ne_zero]
    change (a i).degree ≤ T
    rw [ha]
    exact min_le_right _ _
  have hφ (i : Fin L) (z : ℂ) : AnalyticAt ℂ (φ i) z := by
    unfold φ
    fun_prop
  refine ⟨p, φ, ζ, θ, hp, hφ, ?_⟩
  have hentry (i j : Fin L) (z : ℂ) :
      eval (fun v => ζ j v * z) (p i) * φ i ((∑ v, θ v * ζ j v) * z) =
        z ^ d i * A i j := by
    rw [eval_good (isHomogeneous_monomial (1 : ℂ) (ha i))]
    have hs : (∑ v, θ v * ζ j v) = ζ j 0 := by
      simp [θ, Finset.sum_ite_eq']
    have hX : monomial (a' i) (1 : ℂ) = monomial (a i) 1 * X 0 ^ k i := by
      rw [X_pow_eq_monomial, monomial_mul, mul_one]
    have hk : min (d i) T + k i = d i := Nat.add_sub_of_le (min_le_left _ _)
    rw [hs]
    simp only [φ, mul_pow, A, Matrix.of_apply, hX, map_mul, map_pow, eval_X]
    rw [show z ^ d i = z ^ min (d i) T * z ^ k i by rw [← pow_add, hk]]
    ring
  have hDet (z : ℂ) : rayDet p φ ζ θ z = z ^ bound L (n + 1) T * A.det := by
    unfold rayDet
    simp_rw [hentry]
    rw [det_scale_rows (fun i => z ^ d i) (fun i j => A i j), Finset.prod_pow_eq_pow_sum]
    change z ^ (∑ i, (m i).1) * A.det = _
    rw [hsum]
  have hAnalytic : AnalyticAt ℂ (rayDet p φ ζ θ) 0 := by
    rw [show rayDet p φ ζ θ = fun z => z ^ bound L (n + 1) T * A.det from funext hDet]
    fun_prop
  refine hAnalytic.analyticOrderAt_eq_natCast.mpr
    ⟨fun _ => A.det, analyticAt_const, hζ, Filter.Eventually.of_forall ?_⟩
  intro z
  simpa using hDet z

end OMA.S_mo_438520

theorem OMA.solution : type_of% @OMA.S_mo_438520.main := by
  intro L n T
  exact ⟨fun p φ ζ θ hp hφ => OMA.S_mo_438520.lower_bound p φ ζ θ hp (fun i => hφ i 0),
    OMA.S_mo_438520.sharpness L n T⟩
