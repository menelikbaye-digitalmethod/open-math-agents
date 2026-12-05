import OMAStatements.S_mo_504129

namespace MO504129

open MvPolynomial OMA.S_mo_504129

variable {k : Type*} [Field k]

/-! ## Generic regular-sequence bookkeeping -/

theorem smulReg_iff {R : Type*} [CommRing R] (I : Ideal R) (r : R) :
    IsSMulRegular (R ⧸ (I • ⊤ : Submodule R R)) r ↔ ∀ y, r * y ∈ I → y ∈ I := by
  rw [isSMulRegular_on_quot_iff_lsmul_comap_le]
  have hI : (I • ⊤ : Submodule R R) = I := by rw [Ideal.smul_eq_mul, Ideal.mul_top]
  rw [hI]
  constructor
  · intro h y hy
    exact h (by simpa using hy)
  · intro h y hy
    exact h y (by simpa using hy)

theorem isRegular_iff' {R : Type*} [CommRing R] (l : List R) :
    RingTheory.Sequence.IsRegular R l ↔
      (∀ i (h : i < l.length), ∀ y, l[i] * y ∈ Ideal.ofList (l.take i) →
        y ∈ Ideal.ofList (l.take i)) ∧ (1 : R) ∉ Ideal.ofList l := by
  rw [RingTheory.Sequence.isRegular_iff, RingTheory.Sequence.isWeaklyRegular_iff]
  have hI : ∀ J : Ideal R, (J • ⊤ : Submodule R R) = J := fun J => by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  simp only [smulReg_iff]
  rw [hI, ne_comm, ne_eq, Ideal.eq_top_iff_one]

theorem notReg_at {R : Type*} [CommRing R] (l : List R) (i : ℕ) (hi : i < l.length) (y : R)
    (h1 : l[i] * y ∈ Ideal.ofList (l.take i)) (h2 : y ∉ Ideal.ofList (l.take i)) :
    ¬ RingTheory.Sequence.IsRegular R l :=
  fun h => h2 (((isRegular_iff' l).mp h).1 i hi y h1)

theorem reg0 {R : Type*} [CommRing R] (h1 : (1 : R) ∉ Ideal.ofList ([] : List R)) :
    RingTheory.Sequence.IsRegular R ([] : List R) :=
  (isRegular_iff' _).mpr ⟨fun i hi => absurd hi (by simp), h1⟩

theorem reg1 {R : Type*} [CommRing R] (a : R) (h0 : ∀ y, a * y = 0 → y = 0)
    (h1 : (1 : R) ∉ Ideal.ofList [a]) : RingTheory.Sequence.IsRegular R [a] := by
  refine (isRegular_iff' _).mpr ⟨fun i hi y hy => ?_, h1⟩
  have : i = 0 := by simp at hi; omega
  subst this
  simp only [List.take_zero, Ideal.ofList_nil, Ideal.mem_bot, List.getElem_cons_zero] at hy ⊢
  exact h0 y hy

theorem reg2 {R : Type*} [CommRing R] (a b : R) (h0 : ∀ y, a * y = 0 → y = 0)
    (h1 : ∀ y r, b * y = r * a → ∃ w, y = w * a)
    (h2 : (1 : R) ∉ Ideal.ofList [a, b]) : RingTheory.Sequence.IsRegular R [a, b] := by
  refine (isRegular_iff' _).mpr ⟨fun i hi y hy => ?_, h2⟩
  have : i = 0 ∨ i = 1 := by simp at hi; omega
  rcases this with rfl | rfl
  · simp only [List.take_zero, Ideal.ofList_nil, Ideal.mem_bot, List.getElem_cons_zero] at hy ⊢
    exact h0 y hy
  · have hy' : b * y ∈ Ideal.ofList [a] := hy
    rw [Ideal.ofList_singleton, Ideal.mem_span_singleton'] at hy'
    obtain ⟨r, hr⟩ := hy'
    obtain ⟨w, hw⟩ := h1 y r hr.symm
    show y ∈ Ideal.ofList [a]
    rw [Ideal.ofList_singleton, Ideal.mem_span_singleton']
    exact ⟨w, hw.symm⟩

theorem mem1 {R : Type*} [CommRing R] (a z : R) (h : ∃ r, z = r * a) :
    z ∈ Ideal.ofList [a] := by
  obtain ⟨r, rfl⟩ := h
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

theorem mem2 {R : Type*} [CommRing R] (a b z : R) (h : ∃ α β, z = α * a + β * b) :
    z ∈ Ideal.ofList [a, b] := by
  obtain ⟨α, β, rfl⟩ := h
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

/-! ## Abstract ring identities -/

theorem ring_id1 {R : Type*} [CommRing R] (x0 x1 x2 x3 x4 c0 c1 c2 d0 d1 d2 : R)
    (h04 : x0 * x4 = 0) (h13 : x1 * x3 = 0) (hc : c2 = 0) (hd : d2 = 0) :
    (d0 * (x0 - x3) + d1 * (x1 - x4) + d2 * x2) * (c0 * x0 + c1 * x1) =
      (d0 * x0 + d1 * x1) * (c0 * (x0 - x3) + c1 * (x1 - x4) + c2 * x2) := by
  linear_combination (c1 * d0 - c0 * d1) * h04 + (c0 * d1 - c1 * d0) * h13 +
    (-(x2 * (d0 * x0 + d1 * x1))) * hc + (x2 * (c0 * x0 + c1 * x1)) * hd

theorem ring_id3 {R : Type*} [CommRing R] (x0 x1 x2 x3 x4 c0 c1 c2 d0 d1 d2 e0 e1 e2 ic : R)
    (h04 : x0 * x4 = 0) (h13 : x1 * x3 = 0) (hinv : ic * c2 = 1) :
    ∃ α β : R, (e0 * (x0 - x3) + e1 * (x1 - x4) + e2 * x2) *
        ((d2 * c0 - c2 * d0) * x0 + (d2 * c1 - c2 * d1) * x1) =
      α * (c0 * (x0 - x3) + c1 * (x1 - x4) + c2 * x2) +
        β * (d0 * (x0 - x3) + d1 * (x1 - x4) + d2 * x2) :=
  ⟨(e0 * x0 + e1 * x1 - e2 * ic * (c0 * x0 + c1 * x1)) * d2 +
      e2 * ic * ((d2 * c0 - c2 * d0) * x0 + (d2 * c1 - c2 * d1) * x1),
    -((e0 * x0 + e1 * x1 - e2 * ic * (c0 * x0 + c1 * x1)) * c2), by
    linear_combination
      (c0 * c2 * d1 * e2 * ic - c0 * d2 * e1 - c1 * c2 * d0 * e2 * ic + c1 * d2 * e0 +
        c2 * d0 * e1 - c2 * d1 * e0) * h04 +
      (-(c0 * c2 * d1 * e2 * ic - c0 * d2 * e1 - c1 * c2 * d0 * e2 * ic + c1 * d2 * e0 +
        c2 * d0 * e1 - c2 * d1 * e0)) * h13 +
      (-(e2 * x2 * (c0 * d2 * x0 + c1 * d2 * x1 - c2 * d0 * x0 - c2 * d1 * x1))) * hinv⟩

/-! ## The polynomial ring and the three retractions -/

noncomputable def sA : MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 5) k :=
  aeval (![X 0, X 1, X 2, 0, 0] : Fin 5 → MvPolynomial (Fin 5) k)

noncomputable def sB : MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 5) k :=
  aeval (![0, 0, X 2, X 3, X 4] : Fin 5 → MvPolynomial (Fin 5) k)

noncomputable def sC : MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 5) k :=
  aeval (![0, 0, X 2, 0, 0] : Fin 5 → MvPolynomial (Fin 5) k)

noncomputable def Fp (c : Fin 3 → k) : MvPolynomial (Fin 5) k :=
  C (c 0) * (X 0 - X 3) + C (c 1) * (X 1 - X 4) + C (c 2) * X 2

theorem formImage_mk (c : Fin 3 → k) :
    formImage c = Ideal.Quotient.mk (srIdeal k) (Fp c) := rfl

theorem sAA (p : MvPolynomial (Fin 5) k) : sA (sA p) = sA p := by
  have h : (sA (k := k)).comp sA = sA :=
    algHom_ext fun i => by fin_cases i <;> simp [sA]
  exact DFunLike.congr_fun h p

theorem sBB (p : MvPolynomial (Fin 5) k) : sB (sB p) = sB p := by
  have h : (sB (k := k)).comp sB = sB :=
    algHom_ext fun i => by fin_cases i <;> simp [sB]
  exact DFunLike.congr_fun h p

theorem sAB (p : MvPolynomial (Fin 5) k) : sA (sB p) = sC p := by
  have h : (sA (k := k)).comp sB = sC :=
    algHom_ext fun i => by fin_cases i <;> simp [sA, sB, sC]
  exact DFunLike.congr_fun h p

theorem sBA (p : MvPolynomial (Fin 5) k) : sB (sA p) = sC p := by
  have h : (sB (k := k)).comp sA = sC :=
    algHom_ext fun i => by fin_cases i <;> simp [sA, sB, sC]
  exact DFunLike.congr_fun h p

theorem sCA (p : MvPolynomial (Fin 5) k) : sC (sA p) = sC p := by
  have h : (sC (k := k)).comp sA = sC :=
    algHom_ext fun i => by fin_cases i <;> simp [sA, sC]
  exact DFunLike.congr_fun h p

theorem sCB (p : MvPolynomial (Fin 5) k) : sC (sB p) = sC p := by
  have h : (sC (k := k)).comp sB = sC :=
    algHom_ext fun i => by fin_cases i <;> simp [sB, sC]
  exact DFunLike.congr_fun h p

theorem sAC (p : MvPolynomial (Fin 5) k) : sA (sC p) = sC p := by
  have h : (sA (k := k)).comp sC = sC :=
    algHom_ext fun i => by fin_cases i <;> simp [sA, sC]
  exact DFunLike.congr_fun h p

theorem sBC (p : MvPolynomial (Fin 5) k) : sB (sC p) = sC p := by
  have h : (sB (k := k)).comp sC = sC :=
    algHom_ext fun i => by fin_cases i <;> simp [sB, sC]
  exact DFunLike.congr_fun h p

theorem ker_gen {A : Type*} [CommRing A] [Algebra k A] (f : MvPolynomial (Fin 5) k →ₐ[k] A)
    (h03 : f (X 0 * X 3) = 0) (h04 : f (X 0 * X 4) = 0) (h13 : f (X 1 * X 3) = 0)
    (h14 : f (X 1 * X 4) = 0) : ∀ P ∈ srIdeal k, f P = 0 := by
  intro P hP
  have : srIdeal k ≤ RingHom.ker (f : MvPolynomial (Fin 5) k →+* A) := by
    unfold srIdeal
    rw [Ideal.span_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact RingHom.mem_ker.mpr h03
    · exact RingHom.mem_ker.mpr h04
    · exact RingHom.mem_ker.mpr h13
    · exact RingHom.mem_ker.mpr h14
  exact RingHom.mem_ker.mp (this hP)

theorem resp_gen (f : MvPolynomial (Fin 5) k →ₐ[k] MvPolynomial (Fin 5) k)
    (h03 : f (X 0 * X 3) = 0) (h04 : f (X 0 * X 4) = 0) (h13 : f (X 1 * X 3) = 0)
    (h14 : f (X 1 * X 4) = 0) {P P' : MvPolynomial (Fin 5) k}
    (h : Ideal.Quotient.mk (srIdeal k) P = Ideal.Quotient.mk (srIdeal k) P') : f P = f P' := by
  have := ker_gen f h03 h04 h13 h14 (P - P') (Ideal.Quotient.eq.mp h)
  rwa [map_sub, sub_eq_zero] at this

theorem resp_A {P P' : MvPolynomial (Fin 5) k}
    (h : Ideal.Quotient.mk (srIdeal k) P = Ideal.Quotient.mk (srIdeal k) P') : sA P = sA P' :=
  resp_gen sA (by simp [sA]) (by simp [sA]) (by simp [sA]) (by simp [sA]) h

theorem resp_B {P P' : MvPolynomial (Fin 5) k}
    (h : Ideal.Quotient.mk (srIdeal k) P = Ideal.Quotient.mk (srIdeal k) P') : sB P = sB P' :=
  resp_gen sB (by simp [sB]) (by simp [sB]) (by simp [sB]) (by simp [sB]) h

/-! ## Decomposition y = y_A + y_B - y_C in the Stanley-Reisner ring -/

theorem zlemma {A : Type*} [CommRing A] [Algebra k A] (g h : MvPolynomial (Fin 5) k →ₐ[k] A)
    (z : A) (H : ∀ i, z * g (X i) = z * h (X i)) (p : MvPolynomial (Fin 5) k) :
    z * g p = z * h p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [algHom_C]
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul]
    linear_combination (g (X i)) * hp + (h p) * H i

theorem xprod (i j : Fin 5) (hi : i = 0 ∨ i = 1) (hj : j = 3 ∨ j = 4) :
    Ideal.Quotient.mk (srIdeal k) (X i) * Ideal.Quotient.mk (srIdeal k) (X j) = 0 := by
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  apply Ideal.subset_span
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp

theorem x03 : Ideal.Quotient.mk (srIdeal k) (X 0) * Ideal.Quotient.mk (srIdeal k) (X 3) = 0 :=
  xprod 0 3 (by simp) (by simp)
theorem x04 : Ideal.Quotient.mk (srIdeal k) (X 0) * Ideal.Quotient.mk (srIdeal k) (X 4) = 0 :=
  xprod 0 4 (by simp) (by simp)
theorem x13 : Ideal.Quotient.mk (srIdeal k) (X 1) * Ideal.Quotient.mk (srIdeal k) (X 3) = 0 :=
  xprod 1 3 (by simp) (by simp)
theorem x14 : Ideal.Quotient.mk (srIdeal k) (X 1) * Ideal.Quotient.mk (srIdeal k) (X 4) = 0 :=
  xprod 1 4 (by simp) (by simp)
theorem x30 : Ideal.Quotient.mk (srIdeal k) (X 3) * Ideal.Quotient.mk (srIdeal k) (X 0) = 0 := by
  rw [mul_comm]; exact x03
theorem x40 : Ideal.Quotient.mk (srIdeal k) (X 4) * Ideal.Quotient.mk (srIdeal k) (X 0) = 0 := by
  rw [mul_comm]; exact x04
theorem x31 : Ideal.Quotient.mk (srIdeal k) (X 3) * Ideal.Quotient.mk (srIdeal k) (X 1) = 0 := by
  rw [mul_comm]; exact x13
theorem x41 : Ideal.Quotient.mk (srIdeal k) (X 4) * Ideal.Quotient.mk (srIdeal k) (X 1) = 0 := by
  rw [mul_comm]; exact x14

theorem checkE (i : Fin 5) :
    (Ideal.Quotient.mkₐ k (srIdeal k)) (X i) =
      ((Ideal.Quotient.mkₐ k (srIdeal k)).comp sA) (X i) +
        ((Ideal.Quotient.mkₐ k (srIdeal k)).comp sB) (X i) -
          ((Ideal.Quotient.mkₐ k (srIdeal k)).comp sC) (X i) := by
  fin_cases i <;> simp [sA, sB, sC]

theorem checkZ1 (i j : Fin 5) :
    (((Ideal.Quotient.mkₐ k (srIdeal k)).comp sB) (X i) -
        ((Ideal.Quotient.mkₐ k (srIdeal k)).comp sC) (X i)) *
        ((Ideal.Quotient.mkₐ k (srIdeal k)).comp sA) (X j) =
      (((Ideal.Quotient.mkₐ k (srIdeal k)).comp sB) (X i) -
        ((Ideal.Quotient.mkₐ k (srIdeal k)).comp sC) (X i)) *
        ((Ideal.Quotient.mkₐ k (srIdeal k)).comp sC) (X j) := by
  fin_cases i <;> fin_cases j <;> simp [sA, sB, sC, x03, x04, x13, x14, x30, x40, x31, x41]

theorem checkZ2 (i j : Fin 5) :
    (((Ideal.Quotient.mkₐ k (srIdeal k)).comp sA) (X i) -
        ((Ideal.Quotient.mkₐ k (srIdeal k)).comp sC) (X i)) *
        ((Ideal.Quotient.mkₐ k (srIdeal k)).comp sB) (X j) =
      (((Ideal.Quotient.mkₐ k (srIdeal k)).comp sA) (X i) -
        ((Ideal.Quotient.mkₐ k (srIdeal k)).comp sC) (X i)) *
        ((Ideal.Quotient.mkₐ k (srIdeal k)).comp sC) (X j) := by
  fin_cases i <;> fin_cases j <;> simp [sA, sB, sC, x03, x04, x13, x14, x30, x40, x31, x41]

theorem decomp_alg (p : MvPolynomial (Fin 5) k) :
    (Ideal.Quotient.mkₐ k (srIdeal k)) p =
      ((Ideal.Quotient.mkₐ k (srIdeal k)).comp sA) p +
        ((Ideal.Quotient.mkₐ k (srIdeal k)).comp sB) p -
          ((Ideal.Quotient.mkₐ k (srIdeal k)).comp sC) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [algHom_C]; ring
  | add p q hp hq => simp only [map_add]; rw [hp, hq]; ring
  | mul_X p i hp =>
    simp only [map_mul]
    rw [hp]
    have Z1 := zlemma _ _ _ (checkZ1 (k := k) i) p
    have Z2 := zlemma _ _ _ (checkZ2 (k := k) i) p
    have E := checkE (k := k) i
    linear_combination Z1 + Z2 +
      (((Ideal.Quotient.mkₐ k (srIdeal k)).comp sA) p +
        ((Ideal.Quotient.mkₐ k (srIdeal k)).comp sB) p -
          ((Ideal.Quotient.mkₐ k (srIdeal k)).comp sC) p) * E

theorem decompSR (p : MvPolynomial (Fin 5) k) :
    Ideal.Quotient.mk (srIdeal k) p =
      Ideal.Quotient.mk (srIdeal k) (sA p) + Ideal.Quotient.mk (srIdeal k) (sB p) -
        Ideal.Quotient.mk (srIdeal k) (sC p) := by
  have := decomp_alg p
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  exact this

theorem injSR {P P' : MvPolynomial (Fin 5) k} (hA : sA P = sA P') (hB : sB P = sB P') :
    Ideal.Quotient.mk (srIdeal k) P = Ideal.Quotient.mk (srIdeal k) P' := by
  rw [decompSR P, decompSR P', ← sCA P, ← sCA P', hA, hB]

/-! ## Linear forms in the polynomial ring are prime -/

noncomputable def linF (u : Fin 5 → k) : MvPolynomial (Fin 5) k := ∑ i, C (u i) * X i

theorem lin_eval (u x : Fin 5 → k) : eval x (linF u) = ∑ i, u i * x i := by
  simp [linF]

theorem lin_eval_single (u : Fin 5 → k) (j : Fin 5) : eval (Pi.single j 1) (linF u) = u j := by
  rw [lin_eval]; simp [Pi.single_apply]

theorem lin_eval_zero (u : Fin 5 → k) : eval 0 (linF u) = 0 := by
  rw [lin_eval]; simp

theorem lin_ne_zero {u : Fin 5 → k} (hu : u ≠ 0) : linF u ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hu
  intro h
  have := lin_eval_single u j
  rw [h, map_zero] at this
  exact hj (by simpa using this.symm)

theorem lin_deg_le (u : Fin 5 → k) : (linF u).totalDegree ≤ 1 := by
  unfold linF
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  simp [totalDegree_C, totalDegree_X]

theorem eq_C_of_deg0 {p : MvPolynomial (Fin 5) k} (h : p.totalDegree = 0) :
    p = C (coeff 0 p) := totalDegree_eq_zero_iff_eq_C.mp h

theorem lin_deg {u : Fin 5 → k} (hu : u ≠ 0) : (linF u).totalDegree = 1 := by
  rcases Nat.lt_or_ge (linF u).totalDegree 1 with h | h
  · exfalso
    have h0 : (linF u).totalDegree = 0 := by omega
    have hC := eq_C_of_deg0 h0
    have h1 := lin_eval_zero u
    rw [hC, eval_C] at h1
    apply lin_ne_zero hu
    rw [hC, h1, C_0]
  · exact le_antisymm (lin_deg_le u) h

theorem isUnit_of_deg0 {p : MvPolynomial (Fin 5) k} (hp : p ≠ 0) (h : p.totalDegree = 0) :
    IsUnit p := by
  rw [eq_C_of_deg0 h] at hp ⊢
  have : coeff 0 p ≠ 0 := fun h0 => hp (by rw [h0, C_0])
  exact (Ne.isUnit this).map C

theorem lin_irreducible {u : Fin 5 → k} (hu : u ≠ 0) : Irreducible (linF u) := by
  rw [irreducible_iff]
  refine ⟨fun hunit => ?_, ?_⟩
  · have := hunit.map (eval 0)
    rw [lin_eval_zero] at this
    exact not_isUnit_zero this
  · intro a b hab
    have ha : a ≠ 0 := by
      rintro rfl
      exact lin_ne_zero hu (by rw [hab, zero_mul])
    have hb : b ≠ 0 := by
      rintro rfl
      exact lin_ne_zero hu (by rw [hab, mul_zero])
    have hd := totalDegree_mul_of_isDomain ha hb
    rw [← hab, lin_deg hu] at hd
    rcases Nat.eq_zero_or_pos a.totalDegree with h | h
    · exact Or.inl (isUnit_of_deg0 ha h)
    · exact Or.inr (isUnit_of_deg0 hb (by omega))

theorem lin_prime {u : Fin 5 → k} (hu : u ≠ 0) : Prime (linF u) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (lin_irreducible hu)

theorem lin_dvd_lin {u w : Fin 5 → k} (hu : u ≠ 0) (h : linF u ∣ linF w) : ∃ a : k, w = a • u := by
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw]⟩
  obtain ⟨g, hg⟩ := h
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact lin_ne_zero hw (by rw [hg, mul_zero])
  have hd := totalDegree_mul_of_isDomain (lin_ne_zero hu) hg0
  rw [← hg, lin_deg hw, lin_deg hu] at hd
  have hgC := eq_C_of_deg0 (by omega : g.totalDegree = 0)
  refine ⟨coeff 0 g, funext fun j => ?_⟩
  have := congrArg (eval (Pi.single j 1)) hg
  rw [eval_mul, lin_eval_single, lin_eval_single, hgC, eval_C] at this
  rw [this, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem lin_dvd_of_mul {u w : Fin 5 → k} (hu : u ≠ 0) (hw : ∀ a : k, w ≠ a • u)
    {P : MvPolynomial (Fin 5) k} (h : linF u ∣ linF w * P) : linF u ∣ P := by
  rcases (lin_prime hu).dvd_or_dvd h with h1 | h1
  · obtain ⟨a, ha⟩ := lin_dvd_lin hu h1
    exact absurd ha (hw a)
  · exact h1

/-! ## Images of the forms under the retractions -/

def vA (c : Fin 3 → k) : Fin 5 → k := ![c 0, c 1, c 2, 0, 0]
def vB (c : Fin 3 → k) : Fin 5 → k := ![0, 0, c 2, -c 0, -c 1]

theorem sA_Fp (c : Fin 3 → k) : sA (Fp c) = linF (vA c) := by
  simp [sA, Fp, linF, vA, Fin.sum_univ_five, MvPolynomial.algebraMap_eq] <;> ring

theorem sB_Fp (c : Fin 3 → k) : sB (Fp c) = linF (vB c) := by
  simp [sB, Fp, linF, vB, Fin.sum_univ_five, MvPolynomial.algebraMap_eq] <;> ring

theorem sC_Fp (c : Fin 3 → k) : sC (Fp c) = C (c 2) * X 2 := by
  simp [sC, Fp, MvPolynomial.algebraMap_eq]

theorem vA_ne_zero {c : Fin 3 → k} (hc : c ≠ 0) : vA c ≠ 0 := by
  intro h
  apply hc
  funext j
  fin_cases j
  · simpa [vA] using congrFun h 0
  · simpa [vA] using congrFun h 1
  · simpa [vA] using congrFun h 2

theorem vB_ne_zero {c : Fin 3 → k} (hc : c ≠ 0) : vB c ≠ 0 := by
  intro h
  apply hc
  funext j
  fin_cases j
  · simpa [vB] using congrFun h 3
  · simpa [vB] using congrFun h 4
  · simpa [vB] using congrFun h 2

theorem vA_ne {c d : Fin 3 → k} (h : ∀ a : k, d ≠ a • c) (a : k) : vA d ≠ a • vA c := by
  intro hh
  apply h a
  funext j
  fin_cases j
  · simpa [vA] using congrFun hh 0
  · simpa [vA] using congrFun hh 1
  · simpa [vA] using congrFun hh 2

theorem vB_ne {c d : Fin 3 → k} (h : ∀ a : k, d ≠ a • c) (a : k) : vB d ≠ a • vB c := by
  intro hh
  apply h a
  funext j
  fin_cases j
  · simpa [vB] using congrFun hh 3
  · simpa [vB] using congrFun hh 4
  · simpa [vB] using congrFun hh 2

theorem sA_Fp_ne {c : Fin 3 → k} (hc : c ≠ 0) : sA (Fp c) ≠ 0 := by
  rw [sA_Fp]; exact lin_ne_zero (vA_ne_zero hc)

theorem sB_Fp_ne {c : Fin 3 → k} (hc : c ≠ 0) : sB (Fp c) ≠ 0 := by
  rw [sB_Fp]; exact lin_ne_zero (vB_ne_zero hc)

theorem CX_ne {a : k} (ha : a ≠ 0) : (C a * X 2 : MvPolynomial (Fin 5) k) ≠ 0 :=
  mul_ne_zero (by rw [Ne, C_eq_zero]; exact ha) (X_ne_zero 2)

/-! ## Regularity of one form, and of a second form modulo the first -/

theorem reg_zero {c : Fin 3 → k} (hc : c ≠ 0) (y : SR k) (hy : formImage c * y = 0) : y = 0 := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h : Ideal.Quotient.mk (srIdeal k) (Fp c * P) = Ideal.Quotient.mk (srIdeal k) 0 := by
    rw [map_mul, map_zero]; exact hy
  have hA := resp_A h
  have hB := resp_B h
  rw [map_mul, map_zero] at hA hB
  have hPA : sA P = 0 := (mul_eq_zero.mp hA).resolve_left (sA_Fp_ne hc)
  have hPB : sB P = 0 := (mul_eq_zero.mp hB).resolve_left (sB_Fp_ne hc)
  have := injSR (P := P) (P' := 0) (by rw [hPA, map_zero]) (by rw [hPB, map_zero])
  rwa [map_zero] at this

theorem reg_step (c d : Fin 3 → k) (hc : c ≠ 0) (hli : ∀ a : k, d ≠ a • c)
    (h2 : c 2 ≠ 0 ∨ d 2 ≠ 0) (P Q : MvPolynomial (Fin 5) k)
    (h : Ideal.Quotient.mk (srIdeal k) (Fp d * P) = Ideal.Quotient.mk (srIdeal k) (Q * Fp c)) :
    ∃ W, Ideal.Quotient.mk (srIdeal k) P = Ideal.Quotient.mk (srIdeal k) (W * Fp c) := by
  have hA : sA (Fp d) * sA P = sA Q * sA (Fp c) := by
    rw [← map_mul, ← map_mul]; exact resp_A h
  have hB : sB (Fp d) * sB P = sB Q * sB (Fp c) := by
    rw [← map_mul, ← map_mul]; exact resp_B h
  have hdA : sA (Fp c) ∣ sA P := by
    have h' : linF (vA c) ∣ linF (vA d) * sA P := ⟨sA Q, by rw [← sA_Fp, ← sA_Fp, hA, mul_comm]⟩
    rw [sA_Fp]
    exact lin_dvd_of_mul (vA_ne_zero hc) (vA_ne hli) h'
  have hdB : sB (Fp c) ∣ sB P := by
    have h' : linF (vB c) ∣ linF (vB d) * sB P := ⟨sB Q, by rw [← sB_Fp, ← sB_Fp, hB, mul_comm]⟩
    rw [sB_Fp]
    exact lin_dvd_of_mul (vB_ne_zero hc) (vB_ne hli) h'
  obtain ⟨WA, hWA⟩ := hdA
  obtain ⟨WB, hWB⟩ := hdB
  have hWA' : sA P = sA (Fp c) * sA WA := by
    have := congrArg sA hWA
    rwa [sAA, map_mul, sAA] at this
  have hWB' : sB P = sB (Fp c) * sB WB := by
    have := congrArg sB hWB
    rwa [sBB, map_mul, sBB] at this
  have hCA : sC P = sC (Fp c) * sC WA := by
    rw [← sCA P, hWA', map_mul, sCA, sCA]
  have hCB : sC P = sC (Fp c) * sC WB := by
    rw [← sCB P, hWB', map_mul, sCB, sCB]
  have hW : sC WA = sC WB := by
    rcases eq_or_ne (c 2) 0 with hc2 | hc2
    · have hd2 : d 2 ≠ 0 := h2.resolve_left (not_not.mpr hc2)
      have hQA : sA Q = sA (Fp d) * sA WA := by
        apply mul_right_cancel₀ (sA_Fp_ne hc)
        rw [← hA, hWA']; ring
      have hQB : sB Q = sB (Fp d) * sB WB := by
        apply mul_right_cancel₀ (sB_Fp_ne hc)
        rw [← hB, hWB']; ring
      have e1 : sC Q = sC (Fp d) * sC WA := by
        rw [← sCA Q, hQA, map_mul, sCA, sCA]
      have e2 : sC Q = sC (Fp d) * sC WB := by
        rw [← sCB Q, hQB, map_mul, sCB, sCB]
      rw [sC_Fp] at e1 e2
      exact mul_left_cancel₀ (CX_ne hd2) (e1.symm.trans e2)
    · rw [sC_Fp] at hCA hCB
      exact mul_left_cancel₀ (CX_ne hc2) (hCA.symm.trans hCB)
  refine ⟨sA WA + sB WB - sC WA, ?_⟩
  apply injSR
  · rw [map_mul, map_sub, map_add, sAA, sAB, sAC, ← hW, hWA']; ring
  · rw [map_mul, map_sub, map_add, sBA, sBB, sBC, hWB']; ring

/-! ## A square-zero test map detecting the (x0, x1)-linear part -/

theorem eps_sq (a b : k) :
    (a • (DualNumber.eps : DualNumber k)) * (b • DualNumber.eps) = 0 := by
  rw [smul_mul_assoc, mul_smul_comm, DualNumber.eps_mul_eps, smul_zero, smul_zero]

noncomputable def psiP (p q : k) : MvPolynomial (Fin 5) k →ₐ[k] DualNumber k :=
  aeval (![p • DualNumber.eps, q • DualNumber.eps, 0, p • DualNumber.eps, q • DualNumber.eps] :
    Fin 5 → DualNumber k)

noncomputable def psi (p q : k) : SR k →ₐ[k] DualNumber k :=
  Ideal.Quotient.liftₐ (srIdeal k) (psiP p q)
    (ker_gen (psiP p q) (by simp [psiP, eps_sq, DualNumber.eps_mul_eps])
      (by simp [psiP, eps_sq, DualNumber.eps_mul_eps])
      (by simp [psiP, eps_sq, DualNumber.eps_mul_eps])
      (by simp [psiP, eps_sq, DualNumber.eps_mul_eps]))

theorem psi_mk (p q : k) (P : MvPolynomial (Fin 5) k) :
    psi p q (Ideal.Quotient.mk (srIdeal k) P) = psiP p q P := by
  first
  | rfl
  | exact Ideal.Quotient.lift_mk _ _ _
  | (simp [psi]; rfl)

theorem psi_form (p q : k) (c : Fin 3 → k) : psi p q (formImage c) = 0 := by
  rw [formImage_mk, psi_mk]
  simp [psiP, Fp]

theorem psi_u (p q a b : k) :
    psi p q (algebraMap k (SR k) a * Ideal.Quotient.mk (srIdeal k) (X 0) +
      algebraMap k (SR k) b * Ideal.Quotient.mk (srIdeal k) (X 1)) =
      (a * p + b * q) • DualNumber.eps := by
  rw [map_add, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, psi_mk, psi_mk]
  simp only [psiP, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    ← Algebra.smul_def, smul_smul, add_smul]

theorem smul_eps_ne {t : k} (ht : t ≠ 0) : t • (DualNumber.eps : DualNumber k) ≠ 0 := by
  intro h
  have := congrArg TrivSqZeroExt.snd h
  simp at this
  exact ht this

theorem mem_ker_psi (p q : k) (l : List (SR k)) (hl : ∀ r ∈ l, ∃ c, r = formImage c) (z : SR k)
    (hz : z ∈ Ideal.ofList l) : psi p q z = 0 := by
  have : Ideal.ofList l ≤ RingHom.ker (psi p q) := by
    apply Ideal.span_le.mpr
    intro r hr
    obtain ⟨c, rfl⟩ := hl r hr
    exact RingHom.mem_ker.mpr (psi_form p q c)
  exact RingHom.mem_ker.mp (this hz)

theorem one_not_mem (l : List (SR k)) (hl : ∀ r ∈ l, ∃ c, r = formImage c) :
    (1 : SR k) ∉ Ideal.ofList l := by
  intro h
  have := mem_ker_psi 0 0 l hl 1 h
  rw [map_one] at this
  exact one_ne_zero this

theorem not_mem_u (l : List (SR k)) (hl : ∀ r ∈ l, ∃ c, r = formImage c) (a b : k)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    algebraMap k (SR k) a * Ideal.Quotient.mk (srIdeal k) (X 0) +
      algebraMap k (SR k) b * Ideal.Quotient.mk (srIdeal k) (X 1) ∉ Ideal.ofList l := by
  intro h
  rcases hab with ha | hb
  · have := mem_ker_psi 1 0 l hl _ h
    rw [psi_u] at this
    exact smul_eps_ne (by simpa using ha) this
  · have := mem_ker_psi 0 1 l hl _ h
    rw [psi_u] at this
    exact smul_eps_ne (by simpa using hb) this

/-! ## The forms inside the quotient ring -/

theorem mkC (a : k) : Ideal.Quotient.mk (srIdeal k) (C a) = algebraMap k (SR k) a := by
  rw [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]

theorem formImage_eq (c : Fin 3 → k) :
    formImage c = algebraMap k (SR k) (c 0) *
        (Ideal.Quotient.mk (srIdeal k) (X 0) - Ideal.Quotient.mk (srIdeal k) (X 3)) +
      algebraMap k (SR k) (c 1) *
        (Ideal.Quotient.mk (srIdeal k) (X 1) - Ideal.Quotient.mk (srIdeal k) (X 4)) +
      algebraMap k (SR k) (c 2) * Ideal.Quotient.mk (srIdeal k) (X 2) := by
  rw [formImage_mk, Fp]
  simp only [map_add, map_mul, map_sub, mkC]

theorem hl1 (c : Fin 3 → k) : ∀ r ∈ [formImage c], ∃ c', r = formImage c' := by
  intro r hr
  exact ⟨c, by simpa using hr⟩

theorem hl2 (c d : Fin 3 → k) : ∀ r ∈ [formImage c, formImage d], ∃ c', r = formImage c' := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨c, rfl⟩
  · exact ⟨d, rfl⟩

theorem witness2 (c d : Fin 3 → k) (hc : c ≠ 0) (hc2 : c 2 = 0) (hd2 : d 2 = 0) :
    formImage d * (algebraMap k (SR k) (c 0) * Ideal.Quotient.mk (srIdeal k) (X 0) +
      algebraMap k (SR k) (c 1) * Ideal.Quotient.mk (srIdeal k) (X 1)) ∈
        Ideal.ofList [formImage c] ∧
    (algebraMap k (SR k) (c 0) * Ideal.Quotient.mk (srIdeal k) (X 0) +
      algebraMap k (SR k) (c 1) * Ideal.Quotient.mk (srIdeal k) (X 1)) ∉
        Ideal.ofList [formImage c] := by
  constructor
  · apply mem1
    refine ⟨algebraMap k (SR k) (d 0) * Ideal.Quotient.mk (srIdeal k) (X 0) +
      algebraMap k (SR k) (d 1) * Ideal.Quotient.mk (srIdeal k) (X 1), ?_⟩
    rw [formImage_eq d, formImage_eq c]
    exact ring_id1 _ _ _ _ _ _ _ _ _ _ _ x04 x13 (by rw [hc2, map_zero]) (by rw [hd2, map_zero])
  · apply not_mem_u _ (hl1 c)
    by_contra hcon
    push_neg at hcon
    apply hc
    funext j
    fin_cases j
    · simpa using hcon.1
    · simpa using hcon.2
    · simpa using hc2

theorem witness3 (c d e : Fin 3 → k)
    (hli : ∀ s t : k, s * c 0 + t * d 0 = 0 → s * c 1 + t * d 1 = 0 →
      s * c 2 + t * d 2 = 0 → s = 0 ∧ t = 0)
    (h2 : ¬ (c 2 = 0 ∧ d 2 = 0)) :
    ¬ RingTheory.Sequence.IsRegular (SR k) [formImage c, formImage d, formImage e] := by
  have hab : d 2 * c 0 - c 2 * d 0 ≠ 0 ∨ d 2 * c 1 - c 2 * d 1 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h1'⟩ := hli (d 2) (-(c 2)) (by linear_combination hcon.1)
      (by linear_combination hcon.2) (by ring)
    exact h2 ⟨neg_eq_zero.mp h1', h1⟩
  have hmem : formImage e * (algebraMap k (SR k) (d 2 * c 0 - c 2 * d 0) *
      Ideal.Quotient.mk (srIdeal k) (X 0) + algebraMap k (SR k) (d 2 * c 1 - c 2 * d 1) *
      Ideal.Quotient.mk (srIdeal k) (X 1)) ∈ Ideal.ofList [formImage c, formImage d] := by
    apply mem2
    rw [formImage_eq e, formImage_eq c, formImage_eq d]
    simp only [map_sub, map_mul]
    rcases eq_or_ne (c 2) 0 with hc2 | hc2
    · have hd2 : d 2 ≠ 0 := fun h => h2 ⟨hc2, h⟩
      have hinv : algebraMap k (SR k) (d 2)⁻¹ * algebraMap k (SR k) (d 2) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hd2, map_one]
      obtain ⟨α, β, hαβ⟩ := ring_id3 (Ideal.Quotient.mk (srIdeal k) (X 0))
        (Ideal.Quotient.mk (srIdeal k) (X 1)) (Ideal.Quotient.mk (srIdeal k) (X 2))
        (Ideal.Quotient.mk (srIdeal k) (X 3)) (Ideal.Quotient.mk (srIdeal k) (X 4))
        (algebraMap k (SR k) (d 0)) (algebraMap k (SR k) (d 1)) (algebraMap k (SR k) (d 2))
        (algebraMap k (SR k) (c 0)) (algebraMap k (SR k) (c 1)) (algebraMap k (SR k) (c 2))
        (algebraMap k (SR k) (e 0)) (algebraMap k (SR k) (e 1)) (algebraMap k (SR k) (e 2))
        (algebraMap k (SR k) (d 2)⁻¹) x04 x13 hinv
      exact ⟨-β, -α, by linear_combination (-1 : SR k) * hαβ⟩
    · have hinv : algebraMap k (SR k) (c 2)⁻¹ * algebraMap k (SR k) (c 2) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hc2, map_one]
      obtain ⟨α, β, hαβ⟩ := ring_id3 (Ideal.Quotient.mk (srIdeal k) (X 0))
        (Ideal.Quotient.mk (srIdeal k) (X 1)) (Ideal.Quotient.mk (srIdeal k) (X 2))
        (Ideal.Quotient.mk (srIdeal k) (X 3)) (Ideal.Quotient.mk (srIdeal k) (X 4))
        (algebraMap k (SR k) (c 0)) (algebraMap k (SR k) (c 1)) (algebraMap k (SR k) (c 2))
        (algebraMap k (SR k) (d 0)) (algebraMap k (SR k) (d 1)) (algebraMap k (SR k) (d 2))
        (algebraMap k (SR k) (e 0)) (algebraMap k (SR k) (e 1)) (algebraMap k (SR k) (e 2))
        (algebraMap k (SR k) (c 2)⁻¹) x04 x13 hinv
      exact ⟨α, β, by linear_combination hαβ⟩
  exact notReg_at _ 2 (by simp) _ hmem (not_mem_u _ (hl2 c d) _ _ hab)

/-! ## Linear algebra of the coefficient vectors -/

theorem li2_of (v : Fin 2 → Fin 3 → k) (hv : LinearIndependent k v) :
    ∀ s t : k, s * v 0 0 + t * v 1 0 = 0 → s * v 0 1 + t * v 1 1 = 0 →
      s * v 0 2 + t * v 1 2 = 0 → s = 0 ∧ t = 0 := by
  intro s t h0 h1 h2
  have := Fintype.linearIndependent_iff.mp hv ![s, t] (by
    funext l
    fin_cases l
    · simpa [Fin.sum_univ_two] using h0
    · simpa [Fin.sum_univ_two] using h1
    · simpa [Fin.sum_univ_two] using h2)
  exact ⟨by simpa using this 0, by simpa using this 1⟩

theorem li3_of (v : Fin 3 → Fin 3 → k) (hv : LinearIndependent k v) :
    ∀ s t : k, s * v 0 0 + t * v 1 0 = 0 → s * v 0 1 + t * v 1 1 = 0 →
      s * v 0 2 + t * v 1 2 = 0 → s = 0 ∧ t = 0 := by
  intro s t h0 h1 h2
  have := Fintype.linearIndependent_iff.mp hv ![s, t, 0] (by
    funext l
    fin_cases l
    · simpa [Fin.sum_univ_three] using h0
    · simpa [Fin.sum_univ_three] using h1
    · simpa [Fin.sum_univ_three] using h2)
  exact ⟨by simpa using this 0, by simpa using this 1⟩

theorem not_mult (c d : Fin 3 → k)
    (hli : ∀ s t : k, s * c 0 + t * d 0 = 0 → s * c 1 + t * d 1 = 0 →
      s * c 2 + t * d 2 = 0 → s = 0 ∧ t = 0) : ∀ a : k, d ≠ a • c := by
  intro a ha
  have e : ∀ l, d l = a * c l := fun l => by rw [ha, Pi.smul_apply, smul_eq_mul]
  obtain ⟨-, h⟩ := hli a (-1) (by rw [e]; ring) (by rw [e]; ring) (by rw [e]; ring)
  exact one_ne_zero (neg_eq_zero.mp h)

theorem aux_pair (c0 c1 d0 d1 p0 p1 : k)
    (hli : ∀ s t : k, s * c0 + t * d0 = 0 → s * c1 + t * d1 = 0 → s = 0 ∧ t = 0)
    (hc : c0 * p0 + c1 * p1 = 0) (hd : d0 * p0 + d1 * p1 = 0) : p0 = 0 ∧ p1 = 0 := by
  by_contra hne
  rw [not_and_or] at hne
  rcases hne with h0 | h1
  · obtain ⟨hd1, hc1⟩ := hli d1 (-c1)
      (by apply mul_left_cancel₀ h0; linear_combination d1 * hc - c1 * hd) (by ring)
    have hc1' : c1 = 0 := neg_eq_zero.mp hc1
    have hc0 : c0 = 0 := by
      have : c0 * p0 = 0 := by rw [hc1'] at hc; simpa using hc
      exact (mul_eq_zero.mp this).resolve_right h0
    have hd0 : d0 = 0 := by
      have : d0 * p0 = 0 := by rw [hd1] at hd; simpa using hd
      exact (mul_eq_zero.mp this).resolve_right h0
    have := hli 1 0 (by rw [hc0]; ring) (by rw [hc1']; ring)
    exact one_ne_zero this.1
  · obtain ⟨hd0, hc0⟩ := hli d0 (-c0) (by ring)
      (by apply mul_left_cancel₀ h1; linear_combination d0 * hc - c0 * hd)
    have hc0' : c0 = 0 := neg_eq_zero.mp hc0
    have hc1 : c1 = 0 := by
      have : c1 * p1 = 0 := by rw [hc0'] at hc; simpa using hc
      exact (mul_eq_zero.mp this).resolve_right h1
    have := hli 1 0 (by rw [hc0']; ring) (by rw [hc1]; ring)
    exact one_ne_zero this.1

theorem locus1 (v : Fin 1 → Fin 3 → k) : ¬ LocusInE3Line v := by
  intro hL
  by_cases h0 : v 0 0 = 0
  · have := hL ![1, 0, 0] (by
      intro i
      fin_cases i
      simp [Fin.sum_univ_three, h0])
    simp at this
  · have := hL ![v 0 1, -(v 0 0), 0] (by
      intro i
      fin_cases i
      simp [Fin.sum_univ_three] <;> ring)
    exact h0 (by simpa using this.2)

theorem locus2 (v : Fin 2 → Fin 3 → k) (hv : LinearIndependent k v) :
    LocusInE3Line v ↔ (v 0 2 = 0 ∧ v 1 2 = 0) := by
  have hli := li2_of v hv
  constructor
  · intro hL
    by_contra hne
    have := hL ![v 0 1 * v 1 2 - v 0 2 * v 1 1, v 0 2 * v 1 0 - v 0 0 * v 1 2,
        v 0 0 * v 1 1 - v 0 1 * v 1 0] (by
      intro i
      fin_cases i
      · simp [Fin.sum_univ_three] <;> ring
      · simp [Fin.sum_univ_three] <;> ring)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at this
    obtain ⟨h1, h2⟩ := hli (v 1 2) (-(v 0 2)) (by linear_combination -this.2)
      (by linear_combination this.1) (by ring)
    exact hne ⟨neg_eq_zero.mp h2, h1⟩
  · rintro ⟨h0, h1⟩ p hp
    have e0 := hp 0
    have e1 := hp 1
    rw [Fin.sum_univ_three, h0, zero_mul, add_zero] at e0
    rw [Fin.sum_univ_three, h1, zero_mul, add_zero] at e1
    exact aux_pair _ _ _ _ _ _
      (fun s t hs ht => hli s t hs ht (by rw [h0, h1]; ring)) e0 e1

theorem locus3 (v : Fin 3 → Fin 3 → k) (hv : LinearIndependent k v) : LocusInE3Line v := by
  intro p hp
  have hU : IsUnit (Matrix.of v) := (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of v)).mp hv
  have hdet : (Matrix.of v).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hU).ne_zero
  have hp0 : p = 0 := by
    by_contra hne
    apply hdet
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨p, hne, ?_⟩
    funext i
    simpa [Matrix.mulVec, dotProduct] using hp i
  simp [hp0]

/-! ## The four cases m = 0, 1, 2, 3 -/

theorem case0 (v : Fin 0 → Fin 3 → k) :
    RingTheory.Sequence.IsRegular (SR k) (List.ofFn fun i => formImage (v i)) ↔
      ¬ LocusInE3Line v := by
  have hL : ¬ LocusInE3Line v := by
    intro h
    have := h (fun _ => 1) (fun i => Fin.elim0 i)
    simp at this
  refine iff_of_true ?_ hL
  rw [List.ofFn_zero]
  exact reg0 (one_not_mem [] (by simp))

theorem case1 (v : Fin 1 → Fin 3 → k) (hv : LinearIndependent k v) :
    RingTheory.Sequence.IsRegular (SR k) (List.ofFn fun i => formImage (v i)) ↔
      ¬ LocusInE3Line v := by
  refine iff_of_true ?_ (locus1 v)
  have hl : (List.ofFn fun i => formImage (v i)) = [formImage (v 0)] := by
    first
    | rfl
    | simp [List.ofFn_succ]
  rw [hl]
  exact reg1 _ (reg_zero (hv.ne_zero 0)) (one_not_mem _ (hl1 _))

theorem case2 (v : Fin 2 → Fin 3 → k) (hv : LinearIndependent k v) :
    RingTheory.Sequence.IsRegular (SR k) (List.ofFn fun i => formImage (v i)) ↔
      ¬ LocusInE3Line v := by
  rw [locus2 v hv]
  have hl : (List.ofFn fun i => formImage (v i)) = [formImage (v 0), formImage (v 1)] := by
    first
    | rfl
    | simp [List.ofFn_succ]
  rw [hl]
  have hli := li2_of v hv
  have hc : v 0 ≠ 0 := hv.ne_zero 0
  by_cases hz : v 0 2 = 0 ∧ v 1 2 = 0
  · refine iff_of_false ?_ (not_not.mpr hz)
    obtain ⟨h1, h2⟩ := witness2 (v 0) (v 1) hc hz.1 hz.2
    exact notReg_at _ 1 (by simp) _ h1 h2
  · refine iff_of_true ?_ hz
    have h2' : v 0 2 ≠ 0 ∨ v 1 2 ≠ 0 := by
      rw [← not_and_or]; exact hz
    refine reg2 _ _ (reg_zero hc) ?_ (one_not_mem _ (hl2 _ _))
    intro y r hyr
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨W, hW⟩ := reg_step (v 0) (v 1) hc (not_mult _ _ hli) h2' P Q (by
      rw [map_mul, map_mul]; exact hyr)
    exact ⟨Ideal.Quotient.mk (srIdeal k) W, by rw [hW, map_mul, formImage_mk]⟩

theorem case3 (v : Fin 3 → Fin 3 → k) (hv : LinearIndependent k v) :
    RingTheory.Sequence.IsRegular (SR k) (List.ofFn fun i => formImage (v i)) ↔
      ¬ LocusInE3Line v := by
  refine iff_of_false ?_ (not_not.mpr (locus3 v hv))
  have hl : (List.ofFn fun i => formImage (v i)) =
      [formImage (v 0), formImage (v 1), formImage (v 2)] := by
    first
    | rfl
    | simp [List.ofFn_succ]
  rw [hl]
  have hli := li3_of v hv
  have hc : v 0 ≠ 0 := hv.ne_zero 0
  by_cases hz : v 0 2 = 0 ∧ v 1 2 = 0
  · obtain ⟨h1, h2⟩ := witness2 (v 0) (v 1) hc hz.1 hz.2
    exact notReg_at _ 1 (by simp) _ h1 h2
  · exact witness3 (v 0) (v 1) (v 2) hli hz

end MO504129

theorem OMA.solution : type_of% @OMA.S_mo_504129.main := by
  intro k _ m v hv
  have hm : m ≤ 3 := by
    have := hv.fintype_card_le_finrank
    simpa using this
  interval_cases m
  · exact MO504129.case0 v
  · exact MO504129.case1 v hv
  · exact MO504129.case2 v hv
  · exact MO504129.case3 v hv
