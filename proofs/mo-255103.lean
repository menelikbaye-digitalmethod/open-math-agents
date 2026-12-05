import OMAStatements.S_mo_255103

-- Problem: mo-255103 (statement written in this run, statements/mo-255103.lean)
-- Credit: @julianibarz

namespace OMA.P_mo_255103

open MvPolynomial TrivSqZeroExt

abbrev R := MvPolynomial ℕ ℚ
abbrev A := Polynomial ℚ
abbrev D := TrivSqZeroExt A A

-- Variable zero is shared by every chain. Positive indices encode chain positions.
def stateIndex (m i : ℕ) : ℕ := (Nat.pair m i).succ

noncomputable def t : R := X 0

noncomputable def state (m i : ℕ) : R := X (stateIndex m i)

noncomputable def step (m i : ℕ) : R := t * state m i - state m (i + 1)

noncomputable def stop (m : ℕ) : R := t * state m m

noncomputable def roots : Set R := Set.range fun m => state m 0

noncomputable def relations : Set R :=
  {p | ∃ m i, i < m ∧ p = step m i} ∪ Set.range stop

noncomputable def I : Ideal R := Ideal.span roots

noncomputable def J : Ideal R := Ideal.span relations

noncomputable def assignment (w : ℕ → ℕ → A) : ℕ → D
  | 0 => inl Polynomial.X
  | v + 1 => inr (w (Nat.unpair v).1 (Nat.unpair v).2)

noncomputable def evaluate (w : ℕ → ℕ → A) : R →+* D :=
  eval₂Hom ((inlHom A A).comp Polynomial.C) (assignment w)

noncomputable def rootWeight (n m i : ℕ) : A :=
  if m = n ∧ i = 0 then 1 else 0

noncomputable def chainWeight (n m i : ℕ) : A :=
  if m = n then Polynomial.X ^ i else 0

@[simp] theorem evaluate_t (w : ℕ → ℕ → A) :
    evaluate w t = inl Polynomial.X := by
  simp [evaluate, t, assignment, eval₂Hom_X']

@[simp] theorem evaluate_state (w : ℕ → ℕ → A) (m i : ℕ) :
    evaluate w (state m i) = inr (w m i) := by
  simp [evaluate, state, stateIndex, assignment, eval₂Hom_X', Nat.unpair_pair]

theorem evaluate_fst (u w : ℕ → ℕ → A) (p : R) :
    (evaluate u p).fst = (evaluate w p).fst := by
  have h : ((fstHom A A A).toRingHom.comp (evaluate u)) =
      ((fstHom A A A).toRingHom.comp (evaluate w)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [evaluate, eval₂Hom_C]
    · rintro (_ | v)
      · simp [evaluate, assignment, eval₂Hom_X']
      · simp [evaluate, assignment, eval₂Hom_X']
  exact DFunLike.congr_fun h p

theorem evaluate_root (n m : ℕ) :
    evaluate (rootWeight n) (state m 0) = evaluate (chainWeight n) (state m 0) := by
  simp [rootWeight, chainWeight]

-- On the root ideal, only the shared constant component acts on the square-zero part.
theorem evaluations_eq_on_I (n : ℕ) {p : R} (hp : p ∈ I) :
    (evaluate (rootWeight n) p).fst = 0 ∧
    evaluate (rootWeight n) p = evaluate (chainWeight n) p := by
  change p ∈ Ideal.span roots at hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨m, rfl⟩
    exact ⟨by simp, evaluate_root n m⟩
  · simp
  · intro x y _ _ hx hy
    exact ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  · intro a x _ hx
    change (evaluate (rootWeight n) (a * x)).fst = 0 ∧
      evaluate (rootWeight n) (a * x) = evaluate (chainWeight n) (a * x)
    refine ⟨by simp [hx.1], ?_⟩
    rw [map_mul, map_mul, ← hx.2]
    apply TrivSqZeroExt.ext
    · simp [hx.1]
    · simp [TrivSqZeroExt.snd_mul, hx.1, evaluate_fst (rootWeight n) (chainWeight n) a]

noncomputable def powerIdeal (n : ℕ) : Ideal A :=
  Ideal.span ({Polynomial.X ^ (n + 1)} : Set A)

-- A chain relation either vanishes or contributes the terminal power of the parameter.
theorem chain_on_J (n : ℕ) {p : R} (hp : p ∈ J) :
    (evaluate (chainWeight n) p).fst = 0 ∧
    (evaluate (chainWeight n) p).snd ∈ powerIdeal n := by
  change p ∈ Ideal.span relations at hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · intro g hg
    rcases hg with ⟨m, i, _, rfl⟩ | ⟨m, rfl⟩
    · by_cases h : m = n
      · simp [step, chainWeight, h, pow_succ, smul_eq_mul, mul_comm]
      · simp [step, chainWeight, h]
    · by_cases h : m = n
      · subst m
        simp [stop, chainWeight, smul_eq_mul, ← pow_succ, powerIdeal]
      · simp [stop, chainWeight, h]
  · simp
  · intro x y _ _ hx hy
    exact ⟨by simp [hx.1, hy.1], by simpa using (powerIdeal n).add_mem hx.2 hy.2⟩
  · intro a x _ hx
    change (evaluate (chainWeight n) (a * x)).fst = 0 ∧
      (evaluate (chainWeight n) (a * x)).snd ∈ powerIdeal n
    refine ⟨by simp [hx.1], ?_⟩
    simpa [TrivSqZeroExt.snd_mul, hx.1, smul_eq_mul] using
      (powerIdeal n).mul_mem_left (evaluate (chainWeight n) a).fst hx.2

theorem step_mem_J {m i : ℕ} (hi : i < m) : step m i ∈ J :=
  Ideal.subset_span (Or.inl ⟨m, i, hi, rfl⟩)

theorem stop_mem_J (m : ℕ) : stop m ∈ J :=
  Ideal.subset_span (Or.inr ⟨m, rfl⟩)

theorem chain_difference_mem (m i : ℕ) (hi : i ≤ m) :
    t ^ i * state m 0 - state m i ∈ J := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := J.add_mem (J.mul_mem_left t (ih (by omega))) (step_mem_J (by omega : i < m))
    have heq : t ^ (i + 1) * state m 0 - state m (i + 1) =
        t * (t ^ i * state m 0 - state m i) + step m i := by
      simp only [step, pow_succ]
      ring
    rwa [heq]

theorem witness_mem (n : ℕ) : t ^ (n + 1) * state n 0 ∈ I ⊓ J := by
  refine ⟨I.mul_mem_left _ (Ideal.subset_span ⟨n, rfl⟩), ?_⟩
  have h := J.add_mem (J.mul_mem_left t (chain_difference_mem n n le_rfl)) (stop_mem_J n)
  have heq : t ^ (n + 1) * state n 0 =
      t * (t ^ n * state n 0 - state n n) + stop n := by
    simp only [stop, pow_succ]
    ring
  rwa [heq]

theorem witness_evaluate (n : ℕ) :
    (evaluate (rootWeight n) (t ^ (n + 1) * state n 0)).snd =
      Polynomial.X ^ (n + 1) := by
  rw [map_mul, map_pow, evaluate_t, evaluate_state]
  change (((inlHom A A) Polynomial.X ^ (n + 1)) * inr (rootWeight n n 0)).snd = _
  rw [← map_pow]
  change (inl (Polynomial.X ^ (n + 1)) * inr (rootWeight n n 0) : D).snd = _
  simp [rootWeight]

open scoped BigOperators

-- Bound both polynomial components of a square-zero evaluation.
def bounded (d : ℕ) (p : D) : Prop :=
  p.fst.natDegree ≤ d ∧ p.snd.natDegree ≤ d

theorem bounded_mono {a b : ℕ} {p : D} (h : bounded a p) (hab : a ≤ b) :
    bounded b p :=
  ⟨h.1.trans hab, h.2.trans hab⟩

theorem bounded_add {d : ℕ} {p q : D} (hp : bounded d p) (hq : bounded d q) :
    bounded d (p + q) :=
  ⟨Polynomial.natDegree_add_le_of_degree_le hp.1 hq.1,
    Polynomial.natDegree_add_le_of_degree_le hp.2 hq.2⟩

theorem bounded_mul {a b : ℕ} {p q : D} (hp : bounded a p) (hq : bounded b q) :
    bounded (a + b) (p * q) := by
  have mul_le {x y : A} (hx : x.natDegree ≤ a) (hy : y.natDegree ≤ b) :
      (x * y).natDegree ≤ a + b :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hx hy)
  exact ⟨mul_le hp.1 hq.1, Polynomial.natDegree_add_le_of_degree_le
    (mul_le hp.1 hq.2) (mul_le hp.2 hq.1)⟩

theorem bounded_pow {p : D} (hp : bounded 1 p) (e : ℕ) : bounded e (p ^ e) := by
  induction e with
  | zero => simp [bounded]
  | succ e ih => simpa [pow_succ] using bounded_mul ih hp

theorem bounded_root_assignment (n v : ℕ) : bounded 1 (assignment (rootWeight n) v) := by
  cases v with
  | zero => simp [assignment, bounded]
  | succ v =>
    by_cases h : (Nat.unpair v).1 = n ∧ (Nat.unpair v).2 = 0 <;>
      simp [assignment, rootWeight, bounded, h]

theorem bounded_monomial (n : ℕ) (d : ℕ →₀ ℕ) (c : ℚ) :
    bounded (d.sum fun _ e => e) (evaluate (rootWeight n) (monomial d c)) := by
  have prod_bound (s : Finset ℕ) :
      bounded (∑ v ∈ s, d v)
        (∏ v ∈ s, assignment (rootWeight n) v ^ d v) := by
    induction s using Finset.induction_on with
    | empty => simp [bounded]
    | insert v s hv ih =>
      rw [Finset.sum_insert hv, Finset.prod_insert hv]
      exact bounded_mul (bounded_pow (bounded_root_assignment n v) _) ih
  have const_bound : bounded 0 (inl (Polynomial.C c) : D) := by simp [bounded]
  change bounded _ ((monomial d c).eval₂ ((inlHom A A).comp Polynomial.C)
    (assignment (rootWeight n)))
  rw [eval₂_monomial, Finsupp.sum, Finsupp.prod]
  change bounded (∑ v ∈ d.support, d v) (inl (Polynomial.C c) * _)
  simpa only [zero_add] using bounded_mul const_bound (prod_bound d.support)

theorem evaluate_root_bound (n : ℕ) (p : R) :
    bounded p.totalDegree (evaluate (rootWeight n) p) := by
  have sum_bound (s : Finset (ℕ →₀ ℕ)) (hs : s ⊆ p.support) :
      bounded p.totalDegree
        (∑ d ∈ s, evaluate (rootWeight n) (monomial d (coeff d p))) := by
    induction s using Finset.induction_on with
    | empty => simp [bounded]
    | insert d s hd ih =>
      rw [Finset.sum_insert hd]
      refine bounded_add (bounded_mono (bounded_monomial n d _) ?_) (ih ?_)
      · exact le_totalDegree (hs (Finset.mem_insert_self d s))
      · intro e he
        exact hs (Finset.mem_insert_of_mem he)
  have heval := congrArg (evaluate (rootWeight n)) p.as_sum
  rw [map_sum] at heval
  rw [heval]
  exact sum_bound p.support (fun _ h => h)

theorem small_evaluation_zero (n : ℕ) {p : R} (hp : p ∈ I ⊓ J)
    (hd : p.totalDegree ≤ n) : evaluate (rootWeight n) p = 0 := by
  obtain ⟨hfst, heq⟩ := evaluations_eq_on_I n hp.1
  have hmem : (evaluate (rootWeight n) p).snd ∈ powerIdeal n := by
    rw [heq]
    exact (chain_on_J n hp.2).2
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
  apply TrivSqZeroExt.ext
  · simpa using hfst
  · rw [snd_zero]
    by_contra hn
    have hq0 : q ≠ 0 := by
      intro hz
      exact hn (by simp [hq, hz])
    have hx0 : (Polynomial.X : A) ^ (n + 1) ≠ 0 :=
      pow_ne_zero _ Polynomial.X_ne_zero
    have hdegree := (evaluate_root_bound n p).2.trans hd
    rw [hq, Polynomial.natDegree_mul hx0 hq0, Polynomial.natDegree_X_pow] at hdegree
    omega

theorem I_generated : OMA.S_mo_255103.GeneratedInFiniteDegree I := by
  refine ⟨roots, 1, rfl, ?_⟩
  rintro _ ⟨m, rfl⟩
  simp [state]

theorem J_generated : OMA.S_mo_255103.GeneratedInFiniteDegree J := by
  have hmul (m i : ℕ) : (t * state m i).totalDegree ≤ 2 := by
    simpa [t, state] using totalDegree_mul t (state m i)
  refine ⟨relations, 2, rfl, ?_⟩
  intro g hg
  rcases hg with ⟨m, i, _, rfl⟩ | ⟨m, rfl⟩
  · exact (totalDegree_sub _ _).trans (max_le (hmul m i) (by simp [state]))
  · exact hmul m m

end OMA.P_mo_255103

open OMA.P_mo_255103

theorem OMA.solution : type_of% @OMA.S_mo_255103.main := by
  intro h
  obtain ⟨S, n, hS, hdeg⟩ := h ℚ I J I_generated J_generated
  have hle : I ⊓ J ≤ RingHom.ker (evaluate (rootWeight n)) := by
    rw [← hS]
    apply Ideal.span_le.mpr
    intro p hp
    have hpij : p ∈ I ⊓ J := hS ▸ Ideal.subset_span hp
    exact small_evaluation_zero n hpij (hdeg p hp)
  have hw : evaluate (rootWeight n) (t ^ (n + 1) * state n 0) = 0 :=
    hle (witness_mem n)
  have hsnd := congrArg TrivSqZeroExt.snd hw
  rw [witness_evaluate, TrivSqZeroExt.snd_zero] at hsnd
  exact pow_ne_zero _ Polynomial.X_ne_zero hsnd
