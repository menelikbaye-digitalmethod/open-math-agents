import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R4

-- Step Erdos101.erdos_101.R1.H2.R1.H1.R2.H1.R1.H2.R4.H1
-- Credit: @Jwolf52

/-!
Uniqueness of the last vertex. If the bound failed, the hyperfilter ultraproduct would give, over
one field, an irreducible curve and infinitely many `w'`, each with infinitely many closing tuples.
Each family carries a prime ideal. Closing tuples are algebraic over the first vertex, so these
primes are minimal over their intersection; by Noetherianity two of them agree, which puts the
third vertex of infinitely many tuples on one line.
-/

open Finset
open scoped Classical
namespace E101Uq
variable {k : Type*} [Field k] [Infinite k]
open MvPolynomial

lemma ev_aev (F : MvPolynomial (Fin 2) k) (g : Fin 2 → MvPolynomial (Fin 2) k) (v : Fin 2 → k) :
    eval v (aeval g F) = eval (fun i => eval v (g i)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

lemma ev_aev1 (F : MvPolynomial (Fin 2) k) (f : Fin 2 → Polynomial k) (t : k) :
    (aeval f F).eval t = eval (fun i => (f i).eval t) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma sub_dvd (l : MvPolynomial (Fin 2) k) (g : Fin 2 → MvPolynomial (Fin 2) k) (h : ∀ i, l ∣ X i - g i)
    (F : MvPolynomial (Fin 2) k) : l ∣ F - aeval g F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have := dvd_add hp hq
    rw [map_add]
    convert this using 1; ring
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    have := dvd_add (dvd_mul_of_dvd_left hp (X i)) (dvd_mul_of_dvd_right (h i) (aeval g p))
    convert this using 1; ring

lemma no_dvd (F l : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree) (hl : l.totalDegree ≤ 1)
    (v : Fin 2 → k) (hv : eval v l = 0) : ¬ l ∣ F := by
  rintro ⟨q, hq⟩
  rcases hF.isUnit_or_isUnit hq with h | h
  · have := h.map (eval v)
    rw [hv] at this
    exact not_isUnit_zero this
  · have h0 : q.totalDegree = 0 := ((isUnit_iff_totalDegree_of_isReduced).1 h).2
    have := totalDegree_mul l q
    rw [← hq, h0] at this
    omega

lemma no_line1 (F : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree) (e m : k) :
    ¬ ∀ t : k, eval ![e + m * t, t] F = 0 := by
  intro h
  set g : Fin 2 → MvPolynomial (Fin 2) k := ![C e + C m * X 1, X 1]
  have h0 : aeval g F = 0 := by
    refine MvPolynomial.funext fun v => ?_
    rw [ev_aev, map_zero, ← h (v 1)]
    congr 2
    ext i; fin_cases i <;> simp [g]
  have hd := sub_dvd (X 0 - g 0) g (by
    intro i; fin_cases i
    · exact dvd_rfl
    · simp [g]) F
  rw [h0, sub_zero] at hd
  refine no_dvd F _ hF h2 ?_ ![e, 0] ?_ hd
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · simp
    · simp only [g, Matrix.cons_val_zero]
      refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
      refine (totalDegree_mul _ _).trans ?_
      simp
  · simp [g]

lemma no_line2 (F : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree) (c : k) :
    ¬ ∀ t : k, eval ![t, c] F = 0 := by
  intro h
  set g : Fin 2 → MvPolynomial (Fin 2) k := ![X 0, C c]
  have h0 : aeval g F = 0 := by
    refine MvPolynomial.funext fun v => ?_
    rw [ev_aev, map_zero, ← h (v 0)]
    congr 2
    ext i; fin_cases i <;> simp [g]
  have hd := sub_dvd (X 1 - C c) g (by
    intro i; fin_cases i <;> simp [g]) F
  rw [h0, sub_zero] at hd
  refine no_dvd F _ hF h2 ?_ ![0, c] ?_ hd
  · refine (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
  · simp

/-- point at parameter `c` on the line `ab` -/
def pt (a b : Fin 2 → k) (c : k) : Fin 2 → k := fun i => a i + c * (b i - a i)

lemma no_line (F : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree) (a b : Fin 2 → k) (hab : a ≠ b) :
    ¬ ∀ c : k, eval (pt a b c) F = 0 := by
  intro h
  by_cases h1 : b 1 - a 1 = 0
  · have h0 : b 0 - a 0 ≠ 0 := fun h0 => hab (by
      ext i; fin_cases i
      · exact (sub_eq_zero.1 h0).symm
      · exact (sub_eq_zero.1 h1).symm)
    refine no_line2 F hF h2 (a 1) fun t => ?_
    rw [← h ((t - a 0) / (b 0 - a 0))]
    congr 2
    ext i; fin_cases i
    · simp [pt]; field_simp; ring
    · simp [pt, h1]
  · refine no_line1 F hF h2 (a 0 - a 1 * ((b 0 - a 0) / (b 1 - a 1))) ((b 0 - a 0) / (b 1 - a 1)) fun t => ?_
    rw [← h ((t - a 1) / (b 1 - a 1))]
    congr 2
    ext i; fin_cases i
    · simp [pt]; field_simp; ring
    · simp [pt]; field_simp; ring

def det (a b c : Fin 2 → k) : k := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

omit [Infinite k] in
lemma det_pt (a b c : Fin 2 → k) (hab : a ≠ b) (h : det a b c = 0) : ∃ t, c = pt a b t := by
  unfold det at h
  by_cases h0 : b 0 - a 0 = 0
  · have h1 : b 1 - a 1 ≠ 0 := fun h1 => hab (by
      ext i; fin_cases i
      · exact (sub_eq_zero.1 h0).symm
      · exact (sub_eq_zero.1 h1).symm)
    rw [h0, zero_mul, zero_sub, neg_eq_zero] at h
    have hc := (mul_eq_zero.1 h).resolve_left h1
    refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
    ext i; fin_cases i
    · simp [pt, h0]; exact sub_eq_zero.1 hc
    · simp [pt]; field_simp; ring
  · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
    ext i; fin_cases i
    · simp [pt]; field_simp; ring
    · simp [pt]; field_simp; linear_combination h

lemma line_finite (F : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree) (a b : Fin 2 → k) (hab : a ≠ b) :
    {c : Fin 2 → k | det a b c = 0 ∧ eval c F = 0}.Finite := by
  set f : Fin 2 → Polynomial k := fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i - a i)
  have fe : ∀ t, (fun i => (f i).eval t) = pt a b t := fun t => by ext i; simp [f, pt]
  have h0 : aeval f F ≠ 0 := fun h => no_line F hF h2 a b hab fun c => by
    rw [← fe, ← ev_aev1, h, Polynomial.eval_zero]
  refine ((Polynomial.finite_setOf_isRoot h0).image (pt a b)).subset ?_
  rintro c ⟨hc, hc'⟩
  obtain ⟨t, rfl⟩ := det_pt a b c hab hc
  refine ⟨t, ?_, rfl⟩
  change (aeval f F).eval t = 0
  rw [ev_aev1, fe]; exact hc'

/- weak Bezout (after Salofe's proof of R1.H2.R1.H1.R3.H1) -/
lemma ev_split (f : MvPolynomial (Fin 2) k) (v : Fin 2 → k) :
    eval v f = eval (fun _ : Fin 1 => v 1) (Polynomial.eval (C (v 0)) (finSuccEquiv k 1 f)) := by
  rw [eval_polynomial_eval_finSuccEquiv]
  have hv : (Fin.cases (eval (fun _ : Fin 1 => v 1) (C (v 0))) (fun _ : Fin 1 => v 1) : Fin 2 → k) = v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · fin_cases j
      rfl
  rw [hv]

lemma bez (Fp Pp : Polynomial (MvPolynomial (Fin 1) k)) (hirr : Irreducible Fp) (hnd : ¬ Fp ∣ Pp) :
    ∃ r : MvPolynomial (Fin 1) k, r ≠ 0 ∧ ∃ a b, Fp * a + Pp * b = Polynomial.C r := by
  by_cases hdeg : Fp.natDegree = 0
  · refine ⟨Fp.coeff 0, ?_, 1, 0, ?_⟩
    · intro h0
      apply hirr.ne_zero
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, h0, map_zero]
    · rw [mul_one, mul_zero, add_zero]
      exact Polynomial.eq_C_of_natDegree_eq_zero hdeg
  · let K := FractionRing (MvPolynomial (Fin 1) k)
    let φ := algebraMap (MvPolynomial (Fin 1) k) K
    have hinj : Function.Injective φ := IsFractionRing.injective _ K
    have hprim : Fp.IsPrimitive := hirr.isPrimitive hdeg
    have hirrK : Irreducible (Fp.map φ) := (hprim.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hirr
    have hndK : ¬ (Fp.map φ ∣ Pp.map φ) := fun h => hnd ((hprim.dvd_iff_fraction_map_dvd_fraction_map K).mpr h)
    have hcop : IsCoprime (Fp.map φ) (Pp.map φ) := hirrK.coprime_iff_not_dvd.mpr hndK
    have hresK := Polynomial.resultant_ne_zero _ _ hcop
    simp only [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.resultant_map_map] at hresK
    refine ⟨Polynomial.resultant Fp Pp, fun h => hresK (by rw [h, map_zero]), ?_⟩
    obtain ⟨a, b, -, -, hab⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant Fp Pp le_rfl le_rfl (Or.inl hdeg)
    exact ⟨a, b, hab⟩

lemma ord_finite (F P : MvPolynomial (Fin 2) k) (hF : Irreducible F) (hnd : ¬ F ∣ P) :
    {t : k | ∃ v : Fin 2 → k, v 1 = t ∧ eval v F = 0 ∧ eval v P = 0}.Finite := by
  obtain ⟨r, hr, a, b, hab⟩ := bez (finSuccEquiv k 1 F) (finSuccEquiv k 1 P)
    ((MulEquiv.irreducible_iff (finSuccEquiv k 1)).mpr hF)
    (fun h => hnd ((map_dvd_iff (finSuccEquiv k 1)).mp h))
  have hr' : aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial k)) r ≠ 0 := fun h => hr (by
    refine MvPolynomial.funext fun v => ?_
    have := congrArg (Polynomial.eval (v 0)) h
    rw [Polynomial.eval_zero] at this
    rw [map_zero, ← this]
    have e : ∀ r : MvPolynomial (Fin 1) k, (aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial k)) r).eval (v 0) = eval v r := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => fin_cases i; simp [hp]
    exact (e r).symm)
  refine (Polynomial.finite_setOf_isRoot hr').subset ?_
  rintro t ⟨v, rfl, h1, h2⟩
  have e : ∀ r : MvPolynomial (Fin 1) k, (aeval (fun _ : Fin 1 => (Polynomial.X : Polynomial k)) r).eval (v 1) = eval (fun _ => v 1) r := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  change Polynomial.eval _ _ = 0
  rw [e]
  have key := congrArg (fun z => eval (fun _ : Fin 1 => v 1) (Polynomial.eval (C (v 0)) z)) hab
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, map_add, map_mul] at key
  rw [← ev_split F v, ← ev_split P v, h1, h2, zero_mul, zero_mul, add_zero] at key
  exact key.symm

lemma weak_bezout (F P : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree) (hnd : ¬ F ∣ P) :
    {v : Fin 2 → k | eval v F = 0 ∧ eval v P = 0}.Finite := by
  have hfin := ord_finite F P hF hnd
  refine (hfin.biUnion (t := fun t => {c : Fin 2 → k | det ![0, t] ![1, t] c = 0 ∧ eval c F = 0}) fun t _ =>
    line_finite F hF h2 _ _ (fun h => by have := congrFun h 0; simp at this)).subset ?_
  rintro v ⟨h1, h3⟩
  refine Set.mem_biUnion (x := v 1) ⟨v, rfl, h1, h3⟩ ⟨?_, h1⟩
  simp [det]

/-- primes attached to infinite families -/
lemma prime_exists {σ : Type*} [Finite σ] (t : ℕ → σ → k) : ∃ (J : Set ℕ) (P : Ideal (MvPolynomial σ k)), J.Infinite ∧ P.IsPrime ∧
    (∀ f, f ∈ P ↔ ∀ j ∈ J, eval (t j) f = 0) ∧ ∀ f, (J ∩ {j | eval (t j) f = 0}).Infinite → f ∈ P := by
  let I : Set ℕ → Ideal (MvPolynomial σ k) := fun J =>
    { carrier := {f | ∀ j ∈ J, eval (t j) f = 0}
      add_mem' := fun ha hb j hj => by rw [map_add, ha j hj, hb j hj, add_zero]
      zero_mem' := fun j _ => map_zero _
      smul_mem' := fun c f hf j hj => by rw [smul_eq_mul, map_mul, hf j hj, mul_zero] }
  have hI : ∀ J f, f ∈ I J ↔ ∀ j ∈ J, eval (t j) f = 0 := fun J f => Iff.rfl
  have hne : {Q | ∃ J : Set ℕ, J.Infinite ∧ I J = Q}.Nonempty := ⟨_, Set.univ, Set.infinite_univ, rfl⟩
  obtain ⟨P, ⟨J, hJ, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian (MvPolynomial σ k) (MvPolynomial σ k)) _ hne
  have big : ∀ f, (J ∩ {j | eval (t j) f = 0}).Infinite → f ∈ I J := by
    intro f hf
    have hle : I J ≤ I (J ∩ {j | eval (t j) f = 0}) := fun g hg j hj => hg j hj.1
    have : ¬ I J < I (J ∩ {j | eval (t j) f = 0}) := hmax _ ⟨_, hf, rfl⟩
    have heq : I J = I (J ∩ {j | eval (t j) f = 0}) := by
      by_contra hne'
      exact this (lt_of_le_of_ne hle hne')
    rw [heq]
    exact fun j hj => hj.2
  refine ⟨J, I J, hJ, ⟨?_, ?_⟩, hI J, big⟩
  · intro h
    have h1 : (1 : MvPolynomial σ k) ∈ I J := h ▸ Submodule.mem_top
    obtain ⟨j, hj⟩ := hJ.nonempty
    have := h1 j hj
    simp at this
  · intro f g hfg
    by_contra hc
    push Not at hc
    have h1 : (J ∩ {j | eval (t j) f = 0}).Finite := by
      by_contra h; exact hc.1 (big f h)
    have h2 : (J ∩ {j | eval (t j) g = 0}).Finite := by
      by_contra h; exact hc.2 (big g h)
    refine hJ ((h1.union h2).subset fun j hj => ?_)
    have := hfg j hj
    rw [map_mul, mul_eq_zero] at this
    exact this.imp (fun h => ⟨hj, h⟩) fun h => ⟨hj, h⟩

abbrev Sg := Fin 4 × Fin 2
/-- the polynomial `ρ` in the `m`-th point -/
noncomputable def at' (m : Fin 4) (ρ : MvPolynomial (Fin 2) k) : MvPolynomial Sg k := rename (fun i => (m, i)) ρ
/-- value of `F` at parameter `c` on the line through `a` and the `m`-th point -/
noncomputable def lnF (F : MvPolynomial (Fin 2) k) (a : Fin 2 → k) (m : Fin 4) (c : k) : MvPolynomial Sg k :=
  aeval (fun i => C (a i) + C c * (X (m, i) - C (a i))) F
/-- determinant polynomial of a fixed point and the `m`-th and `n`-th points -/
noncomputable def dtP (a : Fin 2 → k) (m n : Fin 4) : MvPolynomial Sg k :=
  (X (m, 0) - C (a 0)) * (X (n, 1) - C (a 1)) - (X (m, 1) - C (a 1)) * (X (n, 0) - C (a 0))

set_option maxHeartbeats 1000000 in
omit [Infinite k] in
/-- one algebraic step along a line -/
lemma alg_step {L : Type*} [Field L] [Algebra k L] (F : MvPolynomial (Fin 2) k) (R : Subalgebra k L)
    (a b g : Fin 2 → L) (ha : ∀ i, IsAlgebraic R (a i)) (hb : ∀ i, IsAlgebraic R (b i)) (hab : a ≠ b)
    (hdet : det a b g = 0) (hg : aeval g F = 0) (c : k) (hc : aeval (pt a b (algebraMap k L c)) F ≠ 0) :
    ∀ i, IsAlgebraic R (g i) := by
  obtain ⟨τ, rfl⟩ := det_pt a b g hab hdet
  let S := Subalgebra.algebraicClosure R L
  have hS : Algebra.IsAlgebraic R S := ⟨fun s => by
    have : IsAlgebraic R (s : L) := s.2
    obtain ⟨p, hp, hp'⟩ := this
    refine ⟨p, hp, Subtype.ext ?_⟩
    have e : ((Polynomial.aeval s p : S) : L) = Polynomial.aeval (s : L) p := (Polynomial.aeval_algHom_apply S.val s p).symm
    rw [e, hp']; rfl⟩
  let a' : Fin 2 → S := fun i => ⟨a i, ha i⟩
  let b' : Fin 2 → S := fun i => ⟨b i, hb i⟩
  let κ : k →+* S := (algebraMap R S).comp (algebraMap k R)
  let Φ : Polynomial S := eval₂Hom (Polynomial.C.comp κ) (fun i => Polynomial.C (a' i) + Polynomial.X * Polynomial.C (b' i - a' i)) F
  have hΦ : ∀ t : L, Polynomial.aeval t Φ = aeval (pt a b t) F := by
    intro t
    have : ((Polynomial.aeval t : Polynomial S →ₐ[S] L) : Polynomial S →+* L).comp
        (eval₂Hom (Polynomial.C.comp κ) (fun i => Polynomial.C (a' i) + Polynomial.X * Polynomial.C (b' i - a' i)))
        = (aeval (pt a b t) : MvPolynomial (Fin 2) k →ₐ[k] L).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp [κ]
      · simp [pt, a', b']
    exact congrArg (fun φ : MvPolynomial (Fin 2) k →+* L => φ F) this
  have hΦ0 : Φ ≠ 0 := fun h => hc (by rw [← hΦ, h, map_zero])
  have hτS : IsAlgebraic S τ := ⟨Φ, hΦ0, by rw [hΦ]; exact hg⟩
  have hτ : IsAlgebraic R τ := hτS.restrictScalars R
  intro i
  exact (ha i).add (hτ.mul ((hb i).sub (ha i)))

omit [Infinite k] in
lemma incomp (F : MvPolynomial (Fin 2) k) (y y' w : Fin 2 → k) (Q P : Ideal (MvPolynomial Sg k)) (hQ : Q.IsPrime) (hQP : Q ≤ P)
    (hF : ∀ m, at' m F ∈ Q) (h1 : dtP y 0 1 ∈ Q) (h2 : dtP y' 0 2 ∈ Q) (h3 : dtP w 1 3 ∈ Q)
    (n1 : ∃ c, lnF F y 0 c ∉ Q) (n2 : ∃ c, lnF F y' 0 c ∉ Q) (n3 : ∃ c, lnF F w 1 c ∉ Q)
    (d1 : ∃ i, (X (0, i) - C (y i) : MvPolynomial Sg k) ∉ Q) (d2 : ∃ i, (X (0, i) - C (y' i) : MvPolynomial Sg k) ∉ Q)
    (d3 : ∃ i, (X (1, i) - C (w i) : MvPolynomial Sg k) ∉ Q)
    (hz : ∀ ρ, at' 0 ρ ∈ P → F ∣ ρ) : P ≤ Q := by
  intro f hf
  by_contra hfQ
  let L := FractionRing (MvPolynomial Sg k ⧸ Q)
  let π : MvPolynomial Sg k →ₐ[k] L := (IsScalarTower.toAlgHom k (MvPolynomial Sg k ⧸ Q) L).comp (Ideal.Quotient.mkₐ k Q)
  have hπ : ∀ f, π f = 0 ↔ f ∈ Q := by
    intro f
    change algebraMap (MvPolynomial Sg k ⧸ Q) L (Ideal.Quotient.mk Q f) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ L), Ideal.Quotient.eq_zero_iff_mem]
  let x : Fin 4 → Fin 2 → L := fun m i => π (X (m, i))
  have hC : ∀ c : k, π (C c) = algebraMap k L c := fun c => π.commutes c
  have hat : ∀ m ρ, π (at' m ρ) = aeval (x m) ρ := by
    intro m ρ
    have : π.comp (rename (fun i => ((m, i) : Sg))) = aeval (x m) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      simp [x]
    exact congrArg (fun φ : MvPolynomial (Fin 2) k →ₐ[k] L => φ ρ) this
  have hln : ∀ (a : Fin 2 → k) (m : Fin 4) (c : k), π (lnF F a m c) = aeval (pt (fun i => algebraMap k L (a i)) (x m) (algebraMap k L c)) F := by
    intro a m c
    have : π.comp (aeval (fun i => C (a i) + C c * (X (m, i) - C (a i))) : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial Sg k)
        = aeval (pt (fun i => algebraMap k L (a i)) (x m) (algebraMap k L c)) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      simp [x, pt, hC]
    exact congrArg (fun φ : MvPolynomial (Fin 2) k →ₐ[k] L => φ F) this
  have hdt : ∀ (a : Fin 2 → k) (m n : Fin 4), π (dtP a m n) = det (fun i => algebraMap k L (a i)) (x m) (x n) := by
    intro a m n
    simp [dtP, det, x, hC]
  have hne : ∀ (a : Fin 2 → k) (m : Fin 4), (∃ i, (X (m, i) - C (a i) : MvPolynomial Sg k) ∉ Q) → (fun i => algebraMap k L (a i)) ≠ x m := by
    rintro a m ⟨i, hi⟩ h
    apply hi
    rw [← hπ, map_sub, hC]
    have := congrFun h i
    rw [this]; exact sub_self _
  let R : Subalgebra k L := (aeval (x 0) : MvPolynomial (Fin 2) k →ₐ[k] L).range
  have hconst : ∀ a : k, IsAlgebraic R (algebraMap k L a) := fun a => by
    have := isAlgebraic_algebraMap (R := R) (A := L) (algebraMap k R a)
    exact this
  have a0 : ∀ i, IsAlgebraic R (x 0 i) := fun i => by
    have := isAlgebraic_algebraMap (R := R) (A := L) ⟨x 0 i, ⟨X i, by simp⟩⟩
    exact this
  have step : ∀ (a : Fin 2 → k) (m n : Fin 4), (∀ i, IsAlgebraic R (x m i)) → (∃ i, (X (m, i) - C (a i) : MvPolynomial Sg k) ∉ Q) →
      dtP a m n ∈ Q → (∃ c, lnF F a m c ∉ Q) → ∀ i, IsAlgebraic R (x n i) := by
    intro a m n hm hd hdet hl
    obtain ⟨c, hc⟩ := hl
    refine alg_step F R (fun i => algebraMap k L (a i)) (x m) (x n) (fun i => hconst _) hm (hne a m hd) ?_ ?_ c ?_
    · rw [← hdt, hπ]; exact hdet
    · rw [← hat, hπ]; exact hF n
    · rw [← hln, Ne, hπ]; exact hc
  have a1 := step y 0 1 a0 d1 h1 n1
  have a2 := step y' 0 2 a0 d2 h2 n2
  have a3 := step w 1 3 a1 d3 h3 n3
  have aall : ∀ m i, IsAlgebraic R (x m i) := by
    intro m; fin_cases m
    · exact a0
    · exact a1
    · exact a2
    · exact a3
  have aP : ∀ g, IsAlgebraic R (π g) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a => rw [hC]; exact hconst a
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul]; exact hp.mul (aall i.1 i.2)
  have hf0 : π f ≠ 0 := fun h => hfQ ((hπ f).1 h)
  obtain ⟨q, hq0, hq⟩ := (aP f).exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero hf0)
  have hlift : ∀ i, ∃ ρ : MvPolynomial (Fin 2) k, aeval (x 0) ρ = ((q.coeff i : R) : L) := fun i => (q.coeff i).2
  choose ρ hρ using hlift
  let G : MvPolynomial Sg k := ∑ i ∈ Finset.range (q.natDegree + 1), at' 0 (ρ i) * f ^ i
  have hG : G ∈ Q := by
    rw [← hπ, map_sum, ← hq, Polynomial.aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, hat, hρ]
    rfl
  have hGP : G ∈ P := hQP hG
  have h0P : at' 0 (ρ 0) ∈ P := by
    have e : G = (∑ i ∈ Finset.range q.natDegree, at' 0 (ρ (i + 1)) * f ^ i) * f + at' 0 (ρ 0) := by
      simp only [G]
      rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e] at hGP
    exact (Ideal.add_mem_iff_right P (Ideal.mul_mem_left P _ hf)).1 hGP
  obtain ⟨η, hη⟩ := hz _ h0P
  apply hq0
  apply Subtype.ext
  rw [← hρ 0, hη, map_mul, ← hat, (hπ _).2 (hF 0), zero_mul]
  rfl

/-- tuple of four points -/
def tup (z p q z' : Fin 2 → k) : Sg → k := fun s => (![z, p, q, z'] s.1) s.2

omit [Infinite k] in
lemma ev_at (t : Sg → k) (m : Fin 4) (ρ : MvPolynomial (Fin 2) k) : eval t (at' m ρ) = eval (fun i => t (m, i)) ρ := by
  rw [at', eval_rename]; rfl

omit [Infinite k] in
lemma ev_ln (t : Sg → k) (F : MvPolynomial (Fin 2) k) (a : Fin 2 → k) (m : Fin 4) (c : k) :
    eval t (lnF F a m c) = eval (pt a (fun i => t (m, i)) c) F := by
  have : (eval t).comp (aeval (fun i => C (a i) + C c * (X (m, i) - C (a i))) : MvPolynomial (Fin 2) k →ₐ[k] MvPolynomial Sg k).toRingHom
      = eval (pt a (fun i => t (m, i)) c) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp
    · simp [pt]
  exact congrArg (fun φ : MvPolynomial (Fin 2) k →+* k => φ F) this

omit [Infinite k] in
lemma ev_dt (t : Sg → k) (a : Fin 2 → k) (m n : Fin 4) : eval t (dtP a m n) = det a (fun i => t (m, i)) (fun i => t (n, i)) := by
  simp [dtP, det]

/-- the closing conditions -/
structure Cl (F : MvPolynomial (Fin 2) k) (y y' w w' z p q z' : Fin 2 → k) : Prop where
  Fz : eval z F = 0
  Fp : eval p F = 0
  Fq : eval q F = 0
  Fz' : eval z' F = 0
  d1 : det y z p = 0
  d2 : det y' z q = 0
  d3 : det w p z' = 0
  d4 : det z' q w' = 0
  zy : z ≠ y
  zy' : z ≠ y'
  py : p ≠ y
  pw : p ≠ w
  z'w : z' ≠ w
  z'q : z' ≠ q

omit [Infinite k] in
lemma det_swap (a b c : Fin 2 → k) : det a c b = - det a b c := by unfold det; ring

omit [Infinite k] in
lemma coll (z q a b : Fin 2 → k) (hzq : z ≠ q) (h1 : det z q a = 0) (h2 : det z q b = 0) : det a b z = 0 := by
  obtain ⟨s, rfl⟩ := det_pt z q a hzq h1
  obtain ⟨t, rfl⟩ := det_pt z q b hzq h2
  simp only [det, pt]; ring

/-- a family of closing tuples with infinitely many `(p,q)` has infinitely many of each vertex -/
lemma inf_fib (F : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree) (y y' w w' : Fin 2 → k)
    (z p q z' : ℕ → Fin 2 → k) (J : Set ℕ) (hJ : J.Infinite) (h : ∀ j ∈ J, Cl F y y' w w' (z j) (p j) (q j) (z' j))
    (inj : Function.Injective fun j => (p j, q j)) :
    (∀ c, (J ∩ {j | z j = c}).Finite) ∧ (∀ c, (J ∩ {j | p j = c}).Finite) ∧ (∀ c, (J ∩ {j | z' j = c}).Finite) := by
  have hz : ∀ c, (J ∩ {j | z j = c}).Finite := by
    intro c
    by_cases hc : c = y ∨ c = y'
    · refine Set.Finite.subset Set.finite_empty fun j hj => ?_
      rcases hc with rfl | rfl
      · exact (h j hj.1).zy hj.2
      · exact (h j hj.1).zy' hj.2
    · push Not at hc
      have fin := (line_finite F hF h2 y c hc.1.symm).prod (line_finite F hF h2 y' c hc.2.symm)
      refine Set.Finite.of_finite_image (f := fun j => (p j, q j)) (fin.subset ?_) inj.injOn
      rintro _ ⟨j, ⟨hj, hjc⟩, rfl⟩
      have hjc : z j = c := hjc
      have := h j hj
      exact ⟨⟨hjc ▸ this.d1, this.Fp⟩, ⟨hjc ▸ this.d2, this.Fq⟩⟩
  have hp : ∀ c, (J ∩ {j | p j = c}).Finite := by
    intro c
    by_cases hc : c = y
    · refine Set.Finite.subset Set.finite_empty fun j hj => ?_
      exact (h j hj.1).py (hj.2.trans hc)
    · refine ((line_finite F hF h2 y c (Ne.symm hc)).biUnion (t := fun a => J ∩ {j | z j = a}) fun a _ => hz a).subset ?_
      rintro j ⟨hj, hjc⟩
      have hjc : p j = c := hjc
      refine Set.mem_biUnion (x := z j) ⟨?_, (h j hj).Fz⟩ ⟨hj, rfl⟩
      rw [← hjc, det_swap, (h j hj).d1, neg_zero]
  refine ⟨hz, hp, fun c => ?_⟩
  by_cases hc : c = w
  · refine Set.Finite.subset Set.finite_empty fun j hj => ?_
    exact (h j hj.1).z'w (hj.2.trans hc)
  · refine ((line_finite F hF h2 w c (Ne.symm hc)).biUnion (t := fun a => J ∩ {j | p j = a}) fun a _ => hp a).subset ?_
    rintro j ⟨hj, hjc⟩
    have hjc : z' j = c := hjc
    refine Set.mem_biUnion (x := p j) ⟨?_, (h j hj).Fp⟩ ⟨hj, rfl⟩
    rw [← hjc, det_swap, (h j hj).d3, neg_zero]

theorem uniq_field (F : MvPolynomial (Fin 2) k) (hF : Irreducible F) (h2 : 2 ≤ F.totalDegree) (y y' w : Fin 2 → k)
    (w' : ℕ → Fin 2 → k) (hw' : Function.Injective w') (z p q z' : ℕ → ℕ → Fin 2 → k)
    (h : ∀ i j, Cl F y y' w (w' i) (z i j) (p i j) (q i j) (z' i j))
    (inj : ∀ i, Function.Injective fun j => (p i j, q i j)) : False := by
  let T : ℕ → ℕ → Sg → k := fun i j => tup (z i j) (p i j) (q i j) (z' i j)
  have T0 : ∀ i j, (fun a => T i j (0, a)) = z i j := fun _ _ => rfl
  have T1 : ∀ i j, (fun a => T i j (1, a)) = p i j := fun _ _ => rfl
  have T2 : ∀ i j, (fun a => T i j (2, a)) = q i j := fun _ _ => rfl
  have T3 : ∀ i j, (fun a => T i j (3, a)) = z' i j := fun _ _ => rfl
  choose J P hJ hPp hP hbig using fun i => prime_exists (T i)
  have fib := fun i => inf_fib F hF h2 y y' w (w' i) (z i) (p i) (q i) (z' i) (J i) (hJ i) (fun j _ => h i j) (inj i)
  -- traces on the z coordinate
  have inf_of : ∀ i (g : ℕ → Fin 2 → k), (∀ c, (J i ∩ {j | g j = c}).Finite) → (g '' (J i)).Infinite := by
    intro i g hg hfin
    refine hJ i ((hfin.biUnion (t := fun c => J i ∩ {j | g j = c}) fun c _ => hg c).subset fun j hj => ?_)
    exact Set.mem_biUnion (x := g j) ⟨j, hj, rfl⟩ ⟨hj, rfl⟩
  have hFm : ∀ i m, at' m F ∈ P i := by
    intro i m
    rw [hP]
    intro j _
    rw [ev_at]
    fin_cases m
    · exact (h i j).Fz
    · exact (h i j).Fp
    · exact (h i j).Fq
    · exact (h i j).Fz'
  have hz : ∀ i ρ, at' 0 ρ ∈ P i → F ∣ ρ := by
    intro i ρ hρ
    by_contra hnd
    refine inf_of i (z i) (fib i).1 ((weak_bezout F ρ hF h2 hnd).subset ?_)
    rintro _ ⟨j, hj, rfl⟩
    refine ⟨(h i j).Fz, ?_⟩
    have := (hP i _).1 hρ j hj
    rwa [ev_at] at this
  have e1 : ∀ i, dtP y 0 1 ∈ P i := fun i => (hP i _).2 fun j _ => by rw [ev_dt]; exact (h i j).d1
  have e2 : ∀ i, dtP y' 0 2 ∈ P i := fun i => (hP i _).2 fun j _ => by rw [ev_dt]; exact (h i j).d2
  have e3 : ∀ i, dtP w 1 3 ∈ P i := fun i => (hP i _).2 fun j _ => by rw [ev_dt]; exact (h i j).d3
  have nl : ∀ i (a : Fin 2 → k) (m : Fin 4) (g : ℕ → Fin 2 → k), (∀ j, (fun s => T i j (m, s)) = g j) → (∀ j, g j ≠ a) →
      ∃ c, lnF F a m c ∉ P i := by
    intro i a m g hg hne
    by_contra hc
    push Not at hc
    obtain ⟨j, hj⟩ := (hJ i).nonempty
    refine no_line F hF h2 a (g j) (hne j).symm fun c => ?_
    have := (hP i _).1 (hc c) j hj
    rwa [ev_ln, hg] at this
  have nd : ∀ i (a : Fin 2 → k) (m : Fin 4) (g : ℕ → Fin 2 → k), (∀ j, (fun s => T i j (m, s)) = g j) → (∀ j, g j ≠ a) →
      ∃ s, (X (m, s) - C (a s) : MvPolynomial Sg k) ∉ P i := by
    intro i a m g hg hne
    by_contra hc
    push Not at hc
    obtain ⟨j, hj⟩ := (hJ i).nonempty
    refine hne j ?_
    ext s
    have := (hP i _).1 (hc s) j hj
    simp only [map_sub, eval_X, eval_C] at this
    rw [← hg j]
    exact sub_eq_zero.1 this
  -- minimal primes
  let I : Ideal (MvPolynomial Sg k) := ⨅ i, P i
  have hmin : ∀ i, P i ∈ I.minimalPrimes := by
    intro i
    have := hPp i
    obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le (I := I) (J := P i) (iInf_le _ i)
    have hIQ : I ≤ Q := hQ.1.2
    have mem : ∀ f, (∀ i, f ∈ P i) → f ∈ Q := fun f hf => hIQ (by simp only [I, Submodule.mem_iInf]; exact hf)
    obtain ⟨c1, hc1⟩ := nl i y 0 (z i) (T0 i) (fun j => (h i j).zy)
    obtain ⟨c2, hc2⟩ := nl i y' 0 (z i) (T0 i) (fun j => (h i j).zy')
    obtain ⟨c3, hc3⟩ := nl i w 1 (p i) (T1 i) (fun j => (h i j).pw)
    obtain ⟨s1, hs1⟩ := nd i y 0 (z i) (T0 i) (fun j => (h i j).zy)
    obtain ⟨s2, hs2⟩ := nd i y' 0 (z i) (T0 i) (fun j => (h i j).zy')
    obtain ⟨s3, hs3⟩ := nd i w 1 (p i) (T1 i) (fun j => (h i j).pw)
    have hle := incomp F y y' w Q (P i) hQ.1.1 hQP (fun m => mem _ fun i => hFm i m) (mem _ e1) (mem _ e2) (mem _ e3)
      ⟨c1, fun hh => hc1 (hQP hh)⟩ ⟨c2, fun hh => hc2 (hQP hh)⟩ ⟨c3, fun hh => hc3 (hQP hh)⟩
      ⟨s1, fun hh => hs1 (hQP hh)⟩ ⟨s2, fun hh => hs2 (hQP hh)⟩ ⟨s3, fun hh => hs3 (hQP hh)⟩ (hz i)
    rw [le_antisymm hle hQP]
    exact hQ
  have hfin : I.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
  obtain ⟨a, b, hab, hPab⟩ : ∃ a b, a ≠ b ∧ P a = P b := by
    obtain ⟨a, _, b, _, hab, he⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo (f := P) (fun i _ => hmin i) hfin
    exact ⟨a, b, hab, he⟩
  -- the polynomial det z' q w'
  have d4 : ∀ i j, j ∈ J a → det (z' a j) (q a j) (w' i) = 0 ∨ (i ≠ a ∧ i ≠ b) := by
    intro i j hj
    by_cases hi : i = a ∨ i = b
    · left
      let D4 : MvPolynomial Sg k := (X (2, 0) - X (3, 0)) * (C (w' i 1) - X (3, 1)) - (X (2, 1) - X (3, 1)) * (C (w' i 0) - X (3, 0))
      have hD : ∀ l m, eval (T l m) D4 = det (z' l m) (q l m) (w' i) := by
        intro l m
        simp [D4, det, T, tup]
      have hD4 : D4 ∈ P i := (hP i _).2 fun m _ => by rw [hD]; exact (h i m).d4
      have hDa : D4 ∈ P a := by
        rcases hi with rfl | rfl
        · exact hD4
        · rw [hPab]; exact hD4
      rw [← hD]
      exact (hP a _).1 hDa j hj
    · push Not at hi
      exact Or.inr hi
  refine inf_of a (z' a) (fib a).2.2 ((line_finite F hF h2 (w' a) (w' b) (hw'.ne hab)).subset ?_)
  rintro _ ⟨j, hj, rfl⟩
  refine ⟨?_, (h a j).Fz'⟩
  have c1 := (d4 a j hj).resolve_right fun hh => hh.1 rfl
  have c2 := (d4 b j hj).resolve_right fun hh => hh.2 rfl
  exact coll (z' a j) (q a j) (w' a) (w' b) (h a j).z'q c1 c2

/- ### Ultraproduct -/
noncomputable abbrev UF : Ultrafilter ℕ := Filter.hyperfilter ℕ
abbrev K : Type := Filter.Germ (UF : Filter ℕ) ℝ

instance : Infinite K := Infinite.of_injective (fun r : ℝ => ((r : ℝ) : K)) fun _ _ h => Filter.Germ.const_inj.1 h

noncomputable def cc : (ℕ → ℝ) →+* K := Filter.Germ.coeRingHom (UF : Filter ℕ)

lemma cc_eq (f g : ℕ → ℝ) : cc f = cc g ↔ ∀ᶠ M in (UF : Filter ℕ), f M = g M := Filter.Germ.coe_eq

lemma cc_zero (f : ℕ → ℝ) : cc f = 0 ↔ ∀ᶠ M in (UF : Filter ℕ), f M = 0 := by
  rw [← map_zero cc, cc_eq]; rfl

lemma cc_surj : Function.Surjective cc := fun x => Filter.Germ.inductionOn x fun f => ⟨f, rfl⟩

/-- germ of a sequence of points -/
noncomputable def gp (x : ℕ → Fin 2 → ℝ) : Fin 2 → K := fun i => cc fun M => x M i

lemma gp_eq (x y : ℕ → Fin 2 → ℝ) : gp x = gp y ↔ ∀ᶠ M in (UF : Filter ℕ), x M = y M := by
  constructor
  · intro h
    have h0 := (cc_eq _ _).1 (congrFun h 0)
    have h1 := (cc_eq _ _).1 (congrFun h 1)
    filter_upwards [h0, h1] with M a b
    ext i; fin_cases i
    · exact a
    · exact b
  · intro h
    ext i
    refine (cc_eq _ _).2 ?_
    filter_upwards [h] with M a
    rw [a]

lemma gp_ne (x y : ℕ → Fin 2 → ℝ) (h : ∀ᶠ M in (UF : Filter ℕ), x M ≠ y M) : gp x ≠ gp y := by
  intro he
  obtain ⟨M, h1, h2⟩ := (h.and ((gp_eq x y).1 he)).exists
  exact h1 h2

/-- specialization at an index -/
noncomputable def sp (M : ℕ) : MvPolynomial (Fin 2) (ℕ → ℝ) →+* MvPolynomial (Fin 2) ℝ := MvPolynomial.map (Pi.evalRingHom (fun _ => ℝ) M)

lemma map_zero_iff (D : MvPolynomial (Fin 2) (ℕ → ℝ)) (h : MvPolynomial.map cc D = 0) : ∀ᶠ M in (UF : Filter ℕ), sp M D = 0 := by
  have : ∀ᶠ M in (UF : Filter ℕ), ∀ m ∈ D.support, coeff m D M = 0 := by
    rw [Filter.eventually_all_finset]
    intro m _
    have := congrArg (coeff m) h
    rw [coeff_map, coeff_zero] at this
    exact (cc_zero _).1 this
  filter_upwards [this] with M hM
  ext m
  rw [sp, coeff_map, coeff_zero]
  by_cases hm : m ∈ D.support
  · exact hM m hm
  · rw [notMem_support_iff.1 hm, map_zero]

lemma eval_gp (D : MvPolynomial (Fin 2) (ℕ → ℝ)) (x : ℕ → Fin 2 → ℝ) :
    eval (gp x) (MvPolynomial.map cc D) = cc fun M => eval (x M) (sp M D) := by
  induction D using MvPolynomial.induction_on with
  | C a => simp [sp]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← map_add]
    congr 1
    ext M
    simp [sp]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_X, eval_X, gp, ← map_mul]
    congr 1
    ext M
    simp [sp]

lemma det_gp (a b c : ℕ → Fin 2 → ℝ) : det (gp a) (gp b) (gp c) = cc fun M => det (a M) (b M) (c M) := by
  simp only [det, gp, ← map_sub, ← map_mul]
  rfl

/-- a sequence of polynomials of bounded degree -/
noncomputable def lft (d : ℕ) (F : ℕ → MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) (ℕ → ℝ) :=
  ∑ m ∈ Finset.Icc (0 : Fin 2 →₀ ℕ) (Finsupp.equivFunOnFinite.symm fun _ => d), monomial m fun M => coeff m (F M)

lemma sp_lft (d : ℕ) (F : ℕ → MvPolynomial (Fin 2) ℝ) (M : ℕ) (h : (F M).totalDegree ≤ d) : sp M (lft d F) = F M := by
  ext m
  rw [lft, map_sum, coeff_sum]
  simp only [sp, map_monomial, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · symm
    rw [← notMem_support_iff]
    intro hs
    refine hm (Finset.mem_Icc.2 ⟨zero_le, fun i => ?_⟩)
    exact (le_degreeOf_of_mem_support i hs).trans ((degreeOf_le_totalDegree _ i).trans h)

lemma irr_germ (d : ℕ) (F : ℕ → MvPolynomial (Fin 2) ℝ) (hF : ∀ M, Irreducible (F M)) (h2 : ∀ M, 2 ≤ (F M).totalDegree)
    (hd : ∀ M, (F M).totalDegree ≤ d) :
    Irreducible (MvPolynomial.map cc (lft d F)) ∧ 2 ≤ (MvPolynomial.map cc (lft d F)).totalDegree := by
  set Fs := MvPolynomial.map cc (lft d F)
  have hsp : ∀ M, sp M (lft d F) = F M := fun M => sp_lft d F M (hd M)
  have hdeg : 2 ≤ Fs.totalDegree := by
    by_contra hlt
    push Not at hlt
    have hc : ∀ m ∈ (lft d F).support, 2 ≤ m.sum (fun _ e => e) → ∀ᶠ M in (UF : Filter ℕ), coeff m (lft d F) M = 0 := by
      intro m _ hm
      have : coeff m Fs = 0 := by
        rw [← notMem_support_iff]
        intro hs
        have := le_totalDegree hs
        omega
      rw [coeff_map] at this
      exact (cc_zero _).1 this
    have hc' : ∀ᶠ M in (UF : Filter ℕ), ∀ m ∈ (lft d F).support, 2 ≤ m.sum (fun _ e => e) → coeff m (lft d F) M = 0 := by
      rw [Filter.eventually_all_finset]
      intro m hm
      by_cases h : 2 ≤ m.sum (fun _ e => e)
      · filter_upwards [hc m hm h] with M hM _ using hM
      · exact Filter.Eventually.of_forall fun M h' => absurd h' h
    obtain ⟨M, hM⟩ := hc'.exists
    have : (F M).totalDegree ≤ 1 := by
      rw [← hsp M]
      refine Finset.sup_le fun m hm => ?_
      by_contra hgt
      rw [mem_support_iff, sp, coeff_map] at hm
      by_cases hs : m ∈ (lft d F).support
      · exact hm (hM m hs (by omega))
      · rw [notMem_support_iff.1 hs, map_zero] at hm
        exact hm rfl
    have := h2 M
    omega
  refine ⟨⟨?_, ?_⟩, hdeg⟩
  · intro hu
    have := ((isUnit_iff_totalDegree_of_isReduced).1 hu).2
    omega
  · intro G H hGH
    obtain ⟨G', rfl⟩ := MvPolynomial.map_surjective cc cc_surj G
    obtain ⟨H', rfl⟩ := MvPolynomial.map_surjective cc cc_surj H
    have hev : ∀ᶠ M in (UF : Filter ℕ), sp M (lft d F - G' * H') = 0 :=
      map_zero_iff _ (by rw [map_sub, map_mul, ← hGH, sub_self])
    have key : ∀ G' : MvPolynomial (Fin 2) (ℕ → ℝ), MvPolynomial.map cc G' ≠ 0 → (∀ᶠ M in (UF : Filter ℕ), IsUnit (sp M G')) → IsUnit (MvPolynomial.map cc G') := by
      intro G' h0 hu
      have hcoef : ∀ m ≠ 0, coeff m (MvPolynomial.map cc G') = 0 := by
        intro m hm
        rw [coeff_map, cc_zero]
        filter_upwards [hu] with M hM
        obtain ⟨r, _, hr⟩ := (isUnit_iff_eq_C_of_isReduced).1 hM
        have := congrArg (coeff m) hr
        rw [sp, coeff_map, coeff_C, if_neg (Ne.symm hm)] at this
        exact this
      have : MvPolynomial.map cc G' = C (coeff 0 (MvPolynomial.map cc G')) := by
        ext m
        rw [coeff_C]
        split_ifs with h
        · rw [h]
        · exact hcoef m (Ne.symm h)
      rw [this]
      refine IsUnit.map C (isUnit_iff_ne_zero.2 fun h => h0 ?_)
      rw [this, h, map_zero]
    have hFs0 : Fs ≠ 0 := by
      intro h; rw [h] at hdeg; simp at hdeg
    have hor : ∀ᶠ M in (UF : Filter ℕ), IsUnit (sp M G') ∨ IsUnit (sp M H') := by
      filter_upwards [hev] with M hM
      rw [map_sub, map_mul, hsp, sub_eq_zero] at hM
      exact (hF M).isUnit_or_isUnit hM
    rcases Ultrafilter.eventually_or.1 hor with h | h
    · exact Or.inl (key G' (fun h0 => hFs0 (by rw [hGH, h0, zero_mul])) h)
    · exact Or.inr (key H' (fun h0 => hFs0 (by rw [hGH, h0, mul_zero])) h)

lemma large (i : ℕ) : ∀ᶠ M in (UF : Filter ℕ), i ≤ M :=
  Filter.hyperfilter_le_cofinite (by rw [Nat.cofinite_eq_atTop]; exact Filter.eventually_ge_atTop i)

/-- uniform uniqueness, sequence form -/
theorem uniq_seq (d : ℕ) (F : ℕ → MvPolynomial (Fin 2) ℝ) (hF : ∀ M, Irreducible (F M)) (h2 : ∀ M, 2 ≤ (F M).totalDegree)
    (hd : ∀ M, (F M).totalDegree ≤ d) (y y' w : ℕ → Fin 2 → ℝ) (w' : ℕ → ℕ → Fin 2 → ℝ) (z p q z' : ℕ → ℕ → ℕ → Fin 2 → ℝ)
    (hw : ∀ M, ∀ i ≤ M, ∀ j ≤ M, w' M i = w' M j → i = j)
    (hcl : ∀ M, ∀ i ≤ M, ∀ j ≤ M, Cl (F M) (y M) (y' M) (w M) (w' M i) (z M i j) (p M i j) (q M i j) (z' M i j))
    (hinj : ∀ M, ∀ i ≤ M, ∀ j ≤ M, ∀ l ≤ M, p M i j = p M i l → q M i j = q M i l → j = l) : False := by
  obtain ⟨hirr, hdeg⟩ := irr_germ d F hF h2 hd
  have hsp : ∀ M, sp M (lft d F) = F M := fun M => sp_lft d F M (hd M)
  have hev : ∀ x : ℕ → Fin 2 → ℝ, (∀ᶠ M in (UF : Filter ℕ), eval (x M) (F M) = 0) → eval (gp x) (MvPolynomial.map cc (lft d F)) = 0 := by
    intro x hx
    rw [eval_gp, cc_zero]
    filter_upwards [hx] with M hM
    rw [hsp]; exact hM
  have hdt : ∀ a b c : ℕ → Fin 2 → ℝ, (∀ᶠ M in (UF : Filter ℕ), det (a M) (b M) (c M) = 0) → det (gp a) (gp b) (gp c) = 0 := by
    intro a b c h
    rw [det_gp, cc_zero]; exact h
  have C0 : ∀ i j, ∀ᶠ M in (UF : Filter ℕ), Cl (F M) (y M) (y' M) (w M) (w' M i) (z M i j) (p M i j) (q M i j) (z' M i j) := by
    intro i j
    filter_upwards [large i, large j] with M hi hj using hcl M i hi j hj
  refine uniq_field (MvPolynomial.map cc (lft d F)) hirr hdeg (gp y) (gp y') (gp w) (fun i => gp fun M => w' M i) ?_
    (fun i j => gp fun M => z M i j) (fun i j => gp fun M => p M i j) (fun i j => gp fun M => q M i j) (fun i j => gp fun M => z' M i j) ?_ ?_
  · intro i j hij
    obtain ⟨M, h1, h3, h4⟩ := (((gp_eq _ _).1 hij).and ((large i).and (large j))).exists
    exact hw M i h3 j h4 h1
  · intro i j
    exact ⟨hev _ ((C0 i j).mono fun M h => h.Fz), hev _ ((C0 i j).mono fun M h => h.Fp), hev _ ((C0 i j).mono fun M h => h.Fq),
      hev _ ((C0 i j).mono fun M h => h.Fz'), hdt _ _ _ ((C0 i j).mono fun M h => h.d1), hdt _ _ _ ((C0 i j).mono fun M h => h.d2),
      hdt _ _ _ ((C0 i j).mono fun M h => h.d3), hdt _ _ _ ((C0 i j).mono fun M h => h.d4), gp_ne _ _ ((C0 i j).mono fun M h => h.zy),
      gp_ne _ _ ((C0 i j).mono fun M h => h.zy'), gp_ne _ _ ((C0 i j).mono fun M h => h.py), gp_ne _ _ ((C0 i j).mono fun M h => h.pw),
      gp_ne _ _ ((C0 i j).mono fun M h => h.z'w), gp_ne _ _ ((C0 i j).mono fun M h => h.z'q)⟩
  · intro i j l hjl
    obtain ⟨e1, e2⟩ := Prod.mk.inj hjl
    obtain ⟨M, h1, h3, h4, h5, h6⟩ := (((gp_eq _ _).1 e1).and (((gp_eq _ _).1 e2).and ((large i).and ((large j).and (large l))))).exists
    exact hinj M i h4 j h5 l h6 h1 h3

open EuclideanGeometry

omit [Infinite k] in
lemma enum {α : Type*} (W : Finset α) (M : ℕ) (h : M < W.card) : ∃ g : ℕ → α, (∀ i ≤ M, g i ∈ W) ∧ ∀ i ≤ M, ∀ j ≤ M, g i = g j → i = j := by
  have hne : W.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨x0, hx0⟩ := hne
  refine ⟨fun i => if hi : i < W.card then (W.equivFin.symm ⟨i, hi⟩ : α) else x0, fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · simp only [dif_pos (lt_of_le_of_lt hi h)]
    exact (W.equivFin.symm _).2
  · simp only [dif_pos (lt_of_le_of_lt hi h), dif_pos (lt_of_le_of_lt hj h)] at hij
    have := W.equivFin.symm.injective (Subtype.ext hij)
    simpa using this

lemma lineDet (u v z : ℝ²) (huv : u ≠ v) (hz : z ∈ line[ℝ, u, v]) : (v 1 - u 1) * (z 0 - u 0) = (v 0 - u 0) * (z 1 - u 1) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hz
  obtain ⟨r, rfl⟩ := hz
  simp [AffineMap.lineMap_apply]; ring

/-- coordinates -/
def co (p : ℝ²) : Fin 2 → ℝ := fun i => p i

lemma co_inj {p q : ℝ²} (h : co p = co q) : p = q := by
  ext i; exact congrFun h i

theorem uniq_main (d : ℕ) : ∃ M : ℕ, ∀ S : Finset ℝ²,
    ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 2 ≤ F.totalDegree → F.totalDegree ≤ d →
      (∀ p ∈ S, eval (fun i => p i) F = 0) → ∀ v : ℝ² × ℝ², ∀ w : ℝ²,
      ∀ W : Finset ℝ², (∀ w' ∈ W, ∃ U : Finset (ℝ² × ℝ²), M < U.card ∧ ∀ u ∈ U, u.1 ∈ S ∧ u.2 ∈ S ∧
        (∃ z ∈ S, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
          z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]) ∧
        (∃ z ∈ S, u.1 ≠ w ∧ u.2 ≠ w' ∧ z ≠ u.1 ∧ z ≠ w ∧ z ≠ u.2 ∧ z ≠ w' ∧
          z ∈ line[ℝ, u.1, w] ∧ z ∈ line[ℝ, u.2, w'])) → W.card ≤ M := by
  by_contra hcon
  push Not at hcon
  choose S F hF h2 hd hS v w W hW hWc using hcon
  have hdata : ∀ M, ∃ (w' : ℕ → Fin 2 → ℝ) (z p q z' : ℕ → ℕ → Fin 2 → ℝ),
      (∀ i ≤ M, ∀ j ≤ M, w' i = w' j → i = j) ∧
      (∀ i ≤ M, ∀ j ≤ M, Cl (F M) (co (v M).1) (co (v M).2) (co (w M)) (w' i) (z i j) (p i j) (q i j) (z' i j)) ∧
      ∀ i ≤ M, ∀ j ≤ M, ∀ l ≤ M, p i j = p i l → q i j = q i l → j = l := by
    intro M
    obtain ⟨g, hg, hginj⟩ := enum (W M) M (hWc M)
    have hi : ∀ i, ∃ z p q z' : ℕ → Fin 2 → ℝ, i ≤ M →
        (∀ j ≤ M, Cl (F M) (co (v M).1) (co (v M).2) (co (w M)) (co (g i)) (z j) (p j) (q j) (z' j)) ∧
        ∀ j ≤ M, ∀ l ≤ M, p j = p l → q j = q l → j = l := by
      intro i
      by_cases hiM : i ≤ M
      swap
      · exact ⟨0, 0, 0, 0, fun h => absurd h hiM⟩
      obtain ⟨U, hUc, hU⟩ := hW M (g i) (hg i hiM)
      obtain ⟨u, hu, huinj⟩ := enum U M hUc
      have hz : ∀ j, ∃ z z' : ℝ², j ≤ M → Cl (F M) (co (v M).1) (co (v M).2) (co (w M)) (co (g i)) (co z) (co (u j).1) (co (u j).2) (co z') := by
        intro j
        by_cases hj : j ≤ M
        swap
        · exact ⟨0, 0, fun h => absurd h hj⟩
        obtain ⟨hp, hq, ⟨z, hz, a1, a2, a3, a4, a5, a6, a7, a8⟩, ⟨z', hz', b1, b2, b3, b4, b5, b6, b7, b8⟩⟩ := hU _ (hu j hj)
        refine ⟨z, z', fun _ => ⟨hS M z hz, hS M _ hp, hS M _ hq, hS M z' hz', ?_, ?_, ?_, ?_, fun h => a4 (co_inj h), fun h => a6 (co_inj h),
          fun h => a1 (co_inj h), fun h => b1 (co_inj h), fun h => b4 (co_inj h), fun h => b5 (co_inj h)⟩⟩
        · have := lineDet _ _ _ a1 a7
          simp only [det, co]; first | linear_combination this | linear_combination (-1) * this
        · have := lineDet _ _ _ a2 a8
          simp only [det, co]; first | linear_combination this | linear_combination (-1) * this
        · have := lineDet _ _ _ b1 b7
          simp only [det, co]; first | linear_combination this | linear_combination (-1) * this
        · have := lineDet _ _ _ b2 b8
          simp only [det, co]; first | linear_combination this | linear_combination (-1) * this
      choose z z' hzz using hz
      refine ⟨fun j => co (z j), fun j => co (u j).1, fun j => co (u j).2, fun j => co (z' j), fun _ => ⟨fun j hj => hzz j hj, fun j hj l hl e1 e2 => ?_⟩⟩
      exact huinj j hj l hl (Prod.ext (co_inj e1) (co_inj e2))
    choose z p q z' hh using hi
    exact ⟨fun i => co (g i), z, p, q, z', fun i hi j hj h => hginj i hi j hj (co_inj h), fun i hi j hj => (hh i hi).1 j hj,
      fun i hi => (hh i hi).2⟩
  choose w' z p q z' c1 c2 c3 using hdata
  exact uniq_seq d F hF h2 hd _ _ _ w' z p q z' c1 c2 c3

end E101Uq

open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R4.H1 := by
  intro d
  obtain ⟨M, hM⟩ := E101Uq.uniq_main d
  refine ⟨M, fun S _ F hF h4 hd hS v _ w _ => ?_⟩
  refine hM S F hF (by omega) hd hS v w _ fun w' hw' => ?_
  obtain ⟨_, _, hc⟩ := Finset.mem_filter.1 hw'
  refine ⟨_, hc, fun u hu => ?_⟩
  obtain ⟨hu1, ⟨z, hz, a1, a2, a3, a4, a5, a6, _, a7, a8⟩, ⟨z', hz', b1, b2, b3, b4, b5, b6, _, b7, b8⟩⟩ := Finset.mem_filter.1 hu
  have hu1 := Finset.mem_product.1 hu1
  exact ⟨hu1.1, hu1.2, ⟨z, hz, a1, a2, a3, a4, a5, a6, a7, a8⟩, ⟨z', hz', b1, b2, b3, b4, b5, b6, b7, b8⟩⟩
