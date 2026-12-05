import OMAStatements.S_mo_193384
import Mathlib

/-!
Disproof for mo-193384, with the example of the statement's docstring: `k = ℚ`, `n = 3`,
`I = (xy, yz, zx)` (squarefree), `r = 2`.
* `[x + y + z, x]` is a regular sequence on `I` (entries in the maximal ideal): `f = x + y + z`
  is a nonzerodivisor on `I ⊆ k[x,y,z]`; if `x m = f j` with `m, j ∈ I` then `x ∣ j` (`x` prime,
  `x ∤ f`), `j = x j'`, `m = f j'`, and `f j' ∈ I` forces `j' ∈ I` (a monomial of `j'` with at most
  one variable `u` gives the monomial `u ·` it in `f j'`, which is not in `I`); and `xy ∉ (f, x) I`
  because `(f, x) I` lies in the ideal of monomials of degree at least three.
* No two monomials `m₁ = c x^s`, `m₂ = d x^t` of positive degree are regular: choose variables
  `u ∣ m₁`, `v ∣ m₂` and `w ∉ {u, v}`; then `e = m₁ w ∈ I`, `m₂ e = m₁ (m₂ w) ∈ m₁ I`, but `e ∉ m₁ I`
  since `w ∉ I`.
Membership in monomial ideals is checked on supports (`mem_ideal_span_monomial_image`).
-/

open MvPolynomial OMA.S_mo_193384
open scoped Pointwise

namespace OMA.P_mo_193384

abbrev R := MvPolynomial (Fin 3) ℚ

/-- The edges of the triangle. -/
def A : Set (Fin 3 →₀ ℕ) :=
  {Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 1 + Finsupp.single 2 1,
    Finsupp.single 0 1 + Finsupp.single 2 1}

/-- `I = (xy, yz, zx)`. -/
noncomputable abbrev I : Ideal R := monomialIdeal ℚ 3 A

lemma hA : ∀ s ∈ A, ∀ i, s i ≤ 1 := by
  intro s hs i
  simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl <;> fin_cases i <;> simp [Finsupp.single_apply]

lemma edge_mem (u w : Fin 3) (h : u ≠ w) : Finsupp.single u 1 + Finsupp.single w 1 ∈ A := by
  simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases u <;> fin_cases w <;> (try simp at h) <;>
    first
    | exact Or.inl rfl | exact Or.inl (add_comm _ _)
    | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl (add_comm _ _))
    | exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inr (add_comm _ _))

lemma mem_I_iff (p : R) : p ∈ I ↔ ∀ m ∈ p.support, ∃ s ∈ A, s ≤ m := by
  simp only [I, monomialIdeal]
  exact mem_ideal_span_monomial_image

/-- `f = x + y + z`. -/
noncomputable abbrev f : R := X 0 + X 1 + X 2

lemma f_ne : f ≠ 0 := by
  intro h
  have := congrArg (eval ![0, 1, 0]) h
  simp at this

lemma X0_not_dvd_f : ¬ (X 0 : R) ∣ f := by
  rintro ⟨g, hg⟩
  have := congrArg (eval ![0, 1, 0]) hg
  simp at this

/-- A monomial with no two distinct variables. -/
lemma single_var {μ : Fin 3 →₀ ℕ} (hμ : ∀ s ∈ A, ¬ s ≤ μ) :
    ∃ u : Fin 3, ∀ i, i ≠ u → μ i = 0 := by
  have key : ∀ u w : Fin 3, u ≠ w → μ u = 0 ∨ μ w = 0 := by
    intro u w huw
    by_contra hc
    push Not at hc
    apply hμ _ (edge_mem u w huw)
    intro i
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    by_cases hiu : u = i <;> by_cases hiw : w = i <;> simp_all <;> omega
  by_cases h0 : μ 0 = 0
  · by_cases h1 : μ 1 = 0
    · exact ⟨2, fun i hi => by fin_cases i <;> simp_all⟩
    · refine ⟨1, fun i hi => ?_⟩
      fin_cases i
      · exact h0
      · exact absurd rfl hi
      · rcases key 1 2 (by decide) with h | h
        · exact absurd h h1
        · exact h
  · refine ⟨0, fun i hi => ?_⟩
    fin_cases i
    · exact absurd rfl hi
    · rcases key 0 1 (by decide) with h | h
      · exact absurd h h0
      · exact h
    · rcases key 0 2 (by decide) with h | h
      · exact absurd h h0
      · exact h

lemma not_le_of_single {ν : Fin 3 →₀ ℕ} {u : Fin 3} (hν : ∀ i, i ≠ u → ν i = 0) :
    ∀ s ∈ A, ¬ s ≤ ν := by
  intro s hs hle
  simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl
  · have h0 := hle 0; have h1 := hle 1
    simp [Finsupp.single_apply] at h0 h1
    fin_cases u <;> simp_all
  · have h0 := hle 1; have h1 := hle 2
    simp [Finsupp.single_apply] at h0 h1
    fin_cases u <;> simp_all
  · have h0 := hle 0; have h1 := hle 2
    simp [Finsupp.single_apply] at h0 h1
    fin_cases u <;> simp_all

lemma of_f_mul_mem {j : R} (h : f * j ∈ I) : j ∈ I := by
  by_contra hj
  rw [mem_I_iff] at hj h
  push Not at hj
  obtain ⟨μ, hμ, hμA⟩ := hj
  obtain ⟨u, hu⟩ := single_var (fun s hs hle => hμA s hs hle)
  set ν := μ + Finsupp.single u 1 with hνdef
  have hν : ∀ i, i ≠ u → ν i = 0 := by
    intro i hi
    simp [hνdef, hu i hi, Finsupp.single_apply, Ne.symm hi]
  have hcoeff : coeff ν (f * j) = coeff μ j := by
    simp only [f, add_mul, coeff_add, coeff_X_mul']
    have hsupp : ∀ i : Fin 3, i ∈ ν.support ↔ i = u := by
      intro i
      rw [Finsupp.mem_support_iff]
      constructor
      · intro hne; by_contra hiu; exact hne (hν i hiu)
      · rintro rfl; simp [hνdef]
    have hsub : ν - Finsupp.single u 1 = μ := by
      simp [hνdef]
    fin_cases u <;> simp_all
  have hmem : ν ∈ (f * j).support := by
    rw [MvPolynomial.mem_support_iff] at hμ ⊢
    rw [hcoeff]; exact hμ
  obtain ⟨s, hs, hle⟩ := h ν hmem
  exact not_le_of_single hν s hs hle

lemma mem_smul_top_coe {r : R} {x : I} (hx : x ∈ r • (⊤ : Submodule R I)) :
    ∃ j : I, (x : R) = r * j := by
  obtain ⟨n, -, hn⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
  exact ⟨n, by rw [← hn]; rfl⟩

lemma smul_top_of_coe {r : R} {x : I} (j : I) (h : (x : R) = r * j) :
    x ∈ r • (⊤ : Submodule R I) :=
  (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨j, trivial, Subtype.ext (by
    rw [h]; rfl)⟩

lemma reg_f : IsSMulRegular I f := by
  intro a b hab
  apply Subtype.ext
  have := congrArg Subtype.val hab
  change f * (a : R) = f * (b : R) at this
  exact mul_left_cancel₀ f_ne this

lemma reg_x : IsSMulRegular (QuotSMulTop f I) (X 0 : R) := by
  intro a b hab
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨m', rfl⟩ := Submodule.Quotient.mk_surjective _ b
  change (X 0 : R) • Submodule.Quotient.mk m = (X 0 : R) • Submodule.Quotient.mk m' at hab
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq,
    ← smul_sub] at hab
  rw [Submodule.Quotient.eq]
  obtain ⟨j, hj⟩ := mem_smul_top_coe hab
  have hj' : (X 0 : R) * ((m - m' : I) : R) = f * j := hj
  have hdvd : (X 0 : R) ∣ f * j := ⟨_, hj'.symm⟩
  rcases (X_prime (R := ℚ) (σ := Fin 3) (i := 0)).2.2 _ _ hdvd with h | ⟨j', hj''⟩
  · exact absurd h X0_not_dvd_f
  · have hX0 : (X 0 : R) ≠ 0 := X_ne_zero 0
    have hd : ((m - m' : I) : R) = f * j' := by
      apply mul_left_cancel₀ hX0
      rw [hj', hj'']; ring
    have hj'I : j' ∈ I := of_f_mul_mem (by rw [← hd]; exact (m - m').2)
    exact smul_top_of_coe ⟨j', hj'I⟩ hd

/-- Monomials of total degree at least three. -/
noncomputable def M3 : Ideal R :=
  Ideal.span ((fun s => monomial s (1 : ℚ)) '' {s : Fin 3 →₀ ℕ | 3 ≤ s 0 + s 1 + s 2})

lemma deg_A {s : Fin 3 →₀ ℕ} (hs : s ∈ A) : s 0 + s 1 + s 2 = 2 := by
  simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl | rfl | rfl <;> simp [Finsupp.single_apply]

lemma X_mul_mono_mem (i : Fin 3) {s : Fin 3 →₀ ℕ} (hs : s ∈ A) :
    (X i : R) * monomial s 1 ∈ M3 := by
  have : (X i : R) * monomial s 1 = monomial (s + Finsupp.single i 1) 1 := by
    rw [X, monomial_mul, add_comm, one_mul]
  rw [this]
  apply Ideal.subset_span
  refine ⟨_, ?_, rfl⟩
  have := deg_A hs
  simp only [Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.single_apply]
  fin_cases i <;> simp <;> omega

lemma JI_le : Ideal.ofList [f, X 0] * I ≤ M3 := by
  rw [Ideal.ofList, I, monomialIdeal, Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨a, ha, _, ⟨s, hs, rfl⟩, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_ofPred_eq] at ha
  rcases ha with rfl | rfl
  · simp only [f, add_mul]
    exact M3.add_mem (M3.add_mem (X_mul_mono_mem 0 hs) (X_mul_mono_mem 1 hs)) (X_mul_mono_mem 2 hs)
  · exact X_mul_mono_mem 0 hs

lemma xy_eq : (X 0 * X 1 : R) = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
  rw [X, X, monomial_mul, one_mul]

lemma xy_mem : (X 0 * X 1 : R) ∈ I := by
  rw [xy_eq]
  exact Ideal.subset_span ⟨_, by simp [A], rfl⟩

lemma xy_not_M3 : (X 0 * X 1 : R) ∉ M3 := by
  rw [xy_eq, M3, mem_ideal_span_monomial_image]
  intro h
  obtain ⟨s, hs, hle⟩ := h (Finsupp.single 0 1 + Finsupp.single 1 1) (by simp [support_monomial])
  have hs' : 3 ≤ s 0 + s 1 + s 2 := hs
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2
  simp [Finsupp.single_apply] at h0 h1 h2
  omega

lemma top_ne : (⊤ : Submodule R I) ≠ Ideal.ofList [f, X 0] • ⊤ := by
  intro h
  have hx : (⟨X 0 * X 1, xy_mem⟩ : I) ∈ (⊤ : Submodule R I) := trivial
  rw [h] at hx
  have : ((⟨X 0 * X 1, xy_mem⟩ : I) : R) ∈ Ideal.ofList [f, X 0] * I := by
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro a ha n _
      exact Ideal.mul_mem_mul ha n.2
    · intro x y hx hy
      exact Ideal.add_mem _ hx hy
  exact xy_not_M3 (JI_le this)

lemma isReg : RingTheory.Sequence.IsRegular I [f, X 0] := by
  refine ⟨?_, top_ne⟩
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  exact ⟨reg_f, reg_x⟩

lemma fs_mem : ∀ g ∈ [f, X 0], g ∈ Ideal.span (Set.range (X : Fin 3 → R)) := by
  have hX : ∀ i, (X i : R) ∈ Ideal.span (Set.range (X : Fin 3 → R)) :=
    fun i => Ideal.subset_span ⟨i, rfl⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact Ideal.add_mem _ (Ideal.add_mem _ (hX 0) (hX 1)) (hX 2)
  · exact hX 0

lemma mono_X_mem {s : Fin 3 →₀ ℕ} {c : ℚ} (hc : c ≠ 0) {u w : Fin 3} (huw : u ≠ w)
    (hu : s u ≠ 0) : monomial s c * (X w : R) ∈ I := by
  have : monomial s c * (X w : R) = monomial (s + Finsupp.single w 1) c := by
    rw [X, monomial_mul, mul_one]
  rw [this, mem_I_iff]
  intro m hm
  rw [support_monomial, if_neg hc, Finset.mem_singleton] at hm
  subst hm
  refine ⟨_, edge_mem u w huw, fun i => ?_⟩
  simp only [Finsupp.add_apply, Finsupp.single_apply]
  by_cases hiu : u = i <;> by_cases hiw : w = i <;> simp_all <;> omega

lemma X_not_mem (w : Fin 3) : (X w : R) ∉ I := by
  rw [mem_I_iff]
  intro h
  obtain ⟨s, hs, hle⟩ := h (Finsupp.single w 1) (by simp [X, support_monomial])
  exact not_le_of_single (u := w) (fun i hi => by simp [Finsupp.single_apply, Ne.symm hi]) s hs hle

end OMA.P_mo_193384

open OMA.P_mo_193384 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_193384.main) := by
  intro h
  obtain ⟨ms, hlen, hmon, hreg⟩ := h ℚ 3 A hA 2 ⟨[f, X 0], rfl, fs_mem, isReg⟩
  obtain ⟨m1, m2, rfl⟩ := List.length_eq_two.1 hlen
  obtain ⟨s1, c1, hs1, hc1, rfl⟩ := hmon m1 (by simp)
  obtain ⟨s2, c2, hs2, hc2, rfl⟩ := hmon m2 (by simp)
  have hw := hreg.toIsWeaklyRegular
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff] at hw
  obtain ⟨-, hm2⟩ := hw
  obtain ⟨u, hu⟩ : ∃ u, s1 u ≠ 0 := by
    by_contra hc; push Not at hc; exact hs1 (Finsupp.ext hc)
  obtain ⟨v, hv⟩ : ∃ v, s2 v ≠ 0 := by
    by_contra hc; push Not at hc; exact hs2 (Finsupp.ext hc)
  have hex : ∀ u v : Fin 3, ∃ w, w ≠ u ∧ w ≠ v := by decide
  obtain ⟨w, hwu, hwv⟩ := hex u v
  have he : monomial s1 c1 * (X w : R) ∈ I := mono_X_mem hc1 (Ne.symm hwu) hu
  have he2 : monomial s2 c2 * (X w : R) ∈ I := mono_X_mem hc2 (Ne.symm hwv) hv
  have hm1 : (monomial s1 c1 : R) ≠ 0 := by
    rw [Ne, monomial_eq_zero]; exact hc1
  have key : (Submodule.Quotient.mk (⟨_, he⟩ : I) : QuotSMulTop (monomial s1 c1) I) = 0 := by
    apply hm2
    change (monomial s2 c2 : R) • Submodule.Quotient.mk (⟨_, he⟩ : I) =
      (monomial s2 c2 : R) • (0 : QuotSMulTop (monomial s1 c1) I)
    rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    apply smul_top_of_coe ⟨_, he2⟩
    change monomial s2 c2 * (monomial s1 c1 * X w) = monomial s1 c1 * (monomial s2 c2 * X w)
    ring
  rw [Submodule.Quotient.mk_eq_zero] at key
  obtain ⟨j, hj⟩ := mem_smul_top_coe key
  have hjX : ((j : I) : R) = X w := by
    apply mul_left_cancel₀ hm1
    rw [← hj]
  exact X_not_mem w (hjX ▸ j.2)
