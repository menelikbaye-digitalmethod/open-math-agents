import OMAStatements.S_arxiv_2606_15125

namespace FourCycle

open MvPolynomial OMA.S_arxiv_2606_15125
open scoped DualNumber

abbrev V := Fin 4
abbrev R := MvPolynomial V ℚ
noncomputable abbrev x (i : V) : R := X i

def side (i : V) : Bool := decide (i < 2)
def graph : SimpleGraph V where
  Adj i j := side i ≠ side j
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ => not_ne_iff.mpr rfl⟩

def stars (_ : Fin 1) : Finset V := {0, 2, 3}
noncomputable def f : R := x 0 + x 2 + x 3
noncomputable abbrev I := edgeIdeal ℚ graph
noncomputable abbrev L : Ideal R := Ideal.span {f}
noncomputable abbrev J := I ⊔ L
noncomputable abbrev m : Ideal R := RingHom.ker constantCoeff

lemma formIdeal : linearForms ℚ stars = L := by
  unfold linearForms stars L f
  congr 1
  ext p
  simp [Finset.sum_insert, add_assoc]

lemma edge_mem {i j : V} (h : side i ≠ side j) : x i * x j ∈ I :=
  Ideal.subset_span ⟨i, j, h, rfl⟩

lemma mk_edge {i j : V} (h : side i ≠ side j) :
    Ideal.Quotient.mk I (x i) * Ideal.Quotient.mk I (x j) = 0 :=
  (map_mul _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (edge_mem h))

noncomputable abbrev z (i : V) := Ideal.Quotient.mk J (x i)

lemma z_cross {i j : V} (h : side i ≠ side j) : z i * z j = 0 :=
  (map_mul _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (edge_mem h)))

lemma z_rel : z 0 + z 2 + z 3 = 0 := by
  have hf : f ∈ J := Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton f))
  simpa [f] using Ideal.Quotient.eq_zero_iff_mem.mpr hf

lemma z_ann (i : V) : z i * z 0 = 0 := by
  by_cases h : side i = side 0
  · have h₂ : z i * z 2 = 0 := z_cross (h ▸ (by decide : side 0 ≠ side 2))
    have h₃ : z i * z 3 = 0 := z_cross (h ▸ (by decide : side 0 ≠ side 3))
    linear_combination z i * z_rel - h₂ - h₃
  · exact z_cross h

/-- Mapping to the dual numbers detects the surviving linear class. -/
lemma z_ne : z 0 ≠ 0 := by
  let φ := aeval (R := ℚ) (![ε, 0, -ε, 0] : V → DualNumber ℚ)
  have hI : I ≤ RingHom.ker φ.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, j, hij, rfl⟩
    change φ (x i * x j) = 0
    change side i ≠ side j at hij
    fin_cases i <;> fin_cases j <;> simp_all [φ, x, side]
  have hL : L ≤ RingHom.ker φ.toRingHom := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change φ f = 0
    simp [φ, f, x]
  intro hz
  have hd := (sup_le hI hL) (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  change φ (x 0) = 0 at hd
  have he : (ε : DualNumber ℚ) = 0 := by simpa [φ, x] using hd
  simpa using congrArg TrivSqZeroExt.snd he

/-- In the quotient, multiplication on the class of the center depends only
on the constant coefficient. -/
lemma action (p : R) :
    Ideal.Quotient.mk J p * z 0 = Ideal.Quotient.mk J (C (constantCoeff p)) * z 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  | mul_X p i _ =>
    simp only [map_mul, mul_assoc, constantCoeff_X, mul_zero, map_zero, zero_mul]
    change Ideal.Quotient.mk J p * (z i * z 0) = 0
    rw [z_ann, mul_zero]

lemma m_assoc : m ∈ associatedPrimes R (R ⧸ J) := by
  have hm : m.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨C a, by simp⟩)
  apply isAssociatedPrime_iff.mpr
  refine ⟨hm.isPrime, z 0, hm.eq_of_le ?_ ?_⟩
  · intro ht
    have h : (1 : R) ∈ (⊥ : Submodule R (R ⧸ J)).colon {z 0} := ht ▸ Submodule.mem_top
    simp [Submodule.mem_colon_singleton, z_ne] at h
  · intro p hp
    change constantCoeff p = 0 at hp
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def]
    change Ideal.Quotient.mk J p * z 0 = 0
    simp [action p, hp]

/-- Restriction to the coordinate plane indexed by one side of the graph. -/
noncomputable def proj (b : Bool) : R →ₐ[ℚ] R :=
  aeval (fun i => if side i = b then x i else 0)

@[simp] lemma proj_x (b : Bool) (i : V) :
    proj b (x i) = if side i = b then x i else 0 := by simp [proj, x]

lemma edge_le_ker (b : Bool) : I ≤ RingHom.ker (proj b).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, j, hij, rfl⟩
  change proj b (x i * x j) = 0
  change side i ≠ side j at hij
  by_cases hi : side i = b
  · have hj : side j ≠ b := fun h => hij (hi.trans h.symm)
    simp [hi, hj]
  · simp [hi]

/-- A variable kills every monomial involving the opposite side modulo I. -/
lemma mul_proj (p : R) (i : V) :
    Ideal.Quotient.mk I p * Ideal.Quotient.mk I (x i) =
    Ideal.Quotient.mk I (proj (side i) p) * Ideal.Quotient.mk I (x i) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]
  | mul_X p j hp =>
    change Ideal.Quotient.mk I (p * x j) * _ = Ideal.Quotient.mk I (proj (side i) (p * x j)) * _
    by_cases hj : side j = side i
    · simp only [map_mul, proj_x, if_pos hj]
      linear_combination Ideal.Quotient.mk I (x j) * hp
    · simp only [map_mul, proj_x, if_neg hj, map_zero, mul_zero, zero_mul, mul_assoc, mk_edge hj]

lemma split_planes (p : R) :
    Ideal.Quotient.mk I p + Ideal.Quotient.mk I (C (constantCoeff p)) =
      Ideal.Quotient.mk I (proj true p) + Ideal.Quotient.mk I (proj false p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; linear_combination hp + hq
  | mul_X p i _ =>
    have h := mul_proj p i
    change Ideal.Quotient.mk I (p * x i) + _ = _ + _
    cases hi : side i <;>
      simp [map_mul, proj_x, x, hi] at h ⊢ <;> exact h

lemma const_proj (p : R) : constantCoeff (proj true p) = constantCoeff p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i _ =>
    change constantCoeff (proj true (p * x i)) = _
    by_cases hi : side i = true <;> simp [hi, x, proj]

lemma mem_of_proj_zero {p : R} (hl : proj true p = 0) (hr : proj false p = 0) : p ∈ I := by
  have hc : constantCoeff p = 0 := by rw [← const_proj, hl, map_zero]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa [hl, hr, hc] using split_planes p

lemma assoc_on_plane {Q : Ideal R} (hQ : Q ∈ associatedPrimes R (R ⧸ I)) :
    ∃ b, Q ≤ RingHom.ker (proj b).toRingHom := by
  obtain ⟨hprime, t, ht⟩ := isAssociatedPrime_iff.mp hQ
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective t
  have hp : p ∉ I := by
    intro h
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, Submodule.colon_singleton_zero] at ht
    exact hprime.ne_top ht
  have hb : ∃ b, proj b p ≠ 0 := by
    by_contra! hn
    exact hp (mem_of_proj_zero (hn true) (hn false))
  obtain ⟨b, hb⟩ := hb
  refine ⟨b, fun y hy => ?_⟩
  rw [ht, Submodule.mem_colon_singleton, Submodule.mem_bot] at hy
  change Ideal.Quotient.mk I (y * p) = 0 at hy
  have h := edge_le_ker b (Ideal.Quotient.eq_zero_iff_mem.mp hy)
  change proj b (y * p) = 0 at h
  exact (mul_eq_zero.mp ((map_mul _ _ _).symm.trans h)).resolve_right hb

/-- On either plane the star vanishes at an explicit non-origin point. -/
def point (b : Bool) : V → ℚ :=
  if b then ![0, 1, 0, 0] else ![0, 0, 1, -1]

lemma eval_proj (b : Bool) (p : R) : eval (point b) (proj b p) = eval (point b) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    change eval (point b) (proj b (p * x i)) = _
    cases b <;> fin_cases i <;> simp_all [proj, x, side, point]

lemma m_ne_extension {Q : Ideal R} (hQ : Q ∈ associatedPrimes R (R ⧸ I)) :
    m ≠ Q ⊔ L := by
  obtain ⟨b, hb⟩ := assoc_on_plane hQ
  let e := eval (point b)
  have heQ : Q ≤ RingHom.ker e := by
    intro p hp
    have h : proj b p = 0 := hb hp
    change eval (point b) p = 0
    rw [← eval_proj b p, h, map_zero]
  have heL : L ≤ RingHom.ker e := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change eval (point b) f = 0
    simp only [f, x, map_add, eval_X]
    cases b with
    | false => change (0 + 1 + (-1) : ℚ) = 0; norm_num
    | true => change (0 + 0 + 0 : ℚ) = 0; norm_num
  intro h
  have hm : m ≤ RingHom.ker e := h ▸ sup_le heQ heL
  have vanish (i : V) : point b i = 0 := by
    have hv : x i ∈ m := by change constantCoeff (x i) = 0; simp [x]
    simpa [e, x, RingHom.mem_ker] using hm hv
  cases b with
  | false => exact (one_ne_zero : (1 : ℚ) ≠ 0) (vanish 2)
  | true => exact (one_ne_zero : (1 : ℚ) ≠ 0) (vanish 1)

end FourCycle

open FourCycle OMA.S_arxiv_2606_15125 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2606_15125.main) := by
  intro claim
  have hs (i : Fin 1) : IsStar graph (0 : V) (stars i) := by
    refine ⟨by simp [stars], ?_⟩
    intro j hj
    change side 0 ≠ side j at hj
    fin_cases j <;> simp_all [side, stars]
  have hd : Pairwise fun i j : Fin 1 => Disjoint (stars i) (stars j) :=
    fun i j hij => (hij (Subsingleton.elim i j)).elim
  have equivalence := claim ℚ V graph 1 (fun _ => 0) stars hs hd m
  rw [formIdeal] at equivalence
  obtain ⟨Q, hQ, h⟩ := equivalence.mp m_assoc
  exact m_ne_extension hQ h
