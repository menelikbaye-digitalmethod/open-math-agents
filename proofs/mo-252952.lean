import OMAStatements.S_mo_252952

namespace Proof_mo_252952

open OMA.S_mo_252952
open scoped BigOperators

variable {V : Type}

open scoped Classical in
private theorem graph_regular [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (h : ∀ v, G.degree v = 2 * k) : Regular G.edgeFinset k := by
  classical
  intro v
  rw [← h v]
  let d (e : Sym2 V) : ℕ := if v ∈ e then 1 else 0
  calc
    incidentCount G.edgeFinset (fun _ => True) v = ∑ e : G.edgeFinset, d e.val := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases hm : v ∈ e.val <;> simp [degreeContribution, d, hm]
    _ = G.degree v := by
      rw [Finset.sum_coe_sort]
      simp only [d, Finset.sum_boole, Nat.cast_id, ← G.incidenceFinset_eq_filter,
        G.card_incidenceFinset_eq_degree]

private theorem prod_monomial {I D : Type} (s : Finset I) (a : I → D →₀ ℕ) :
    (∏ i ∈ s, MvPolynomial.monomial (a i) (1 : ℕ)) =
      MvPolynomial.monomial (∑ i ∈ s, a i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]

private abbrev Copies (E : Finset (Sym2 V)) (k r : ℕ) :=
  {c : E → Fin r → Fin k // ∀ a v i, incidentCount E (fun e => c e a = i) v = 2}

private def copiesEquiv (E : Finset (Sym2 V)) (k r : ℕ) :
    Copies E k r ≃ (Fin r → Coloring E k) where
  toFun c a := ⟨fun e => c.val e a, c.property a⟩
  invFun cs := ⟨fun e a => (cs a).val e, fun a => (cs a).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem sum_edgeExponent_eq [Fintype V] (E : Finset (Sym2 V)) (k r : ℕ)
    (c : E → Fin r → Fin k) :
    (∑ e : E, edgeExponent k r e.val (c e)) = quota k r ↔
      Regular E k ∧ ∀ a v i, incidentCount E (fun e => c e a = i) v = 2 := by
  constructor
  · intro h
    exact ⟨fun v => by
      simpa [Finsupp.finsetSum_apply, edgeExponent, quota, incidentCount] using
        congrArg (fun m : DegreeIndex V k r →₀ ℕ => m (v, .inl ())) h,
      fun a v i => by
        simpa [Finsupp.finsetSum_apply, edgeExponent, quota, incidentCount] using
          congrArg (fun m : DegreeIndex V k r →₀ ℕ => m (v, .inr (a, i))) h⟩
  · rintro ⟨hr, hc⟩
    ext ⟨v, i⟩
    rcases i with _ | ⟨a, i⟩
    · simpa [Finsupp.finsetSum_apply, edgeExponent, quota, incidentCount] using hr v
    · simpa [Finsupp.finsetSum_apply, edgeExponent, quota, incidentCount] using hc a v i

private theorem coeff_edges [Fintype V] (E : Finset (Sym2 V)) (k r : ℕ) [Decidable (Regular E k)] :
    MvPolynomial.coeff (quota (V := V) k r) (∏ e ∈ E, edgePolynomial k r e) =
      if Regular E k then Nat.card (Coloring E k) ^ r else 0 := by
  classical
  rw [← Finset.prod_coe_sort]
  simp only [edgePolynomial, Fintype.prod_sum, prod_monomial, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial, sum_edgeExponent_eq]
  by_cases h : Regular E k
  · simp only [h, true_and, if_true, Finset.sum_boole]
    have hcard : Fintype.card (Copies E k r) =
        (Finset.univ.filter fun c : E → Fin r → Fin k =>
          ∀ a v i, incidentCount E (fun e => c e a = i) v = 2).card :=
      Fintype.card_of_subtype _ (fun c => by simp)
    rw [← hcard, ← Nat.card_eq_fintype_card, Nat.card_congr (copiesEquiv E k r),
      Nat.card_fun, Nat.card_fin, Nat.cast_id]
  · simp [h]

private theorem card_fixedBy_of_all {A X : Type} [Monoid A] [MulAction A X]
    [Fintype X] (g : A) [Fintype (MulAction.fixedBy X g)]
    (h : ∀ x : X, g • x = x) :
    Fintype.card (MulAction.fixedBy X g) = Fintype.card X :=
  Fintype.card_congr
    { toFun := Subtype.val
      invFun := fun x => ⟨x, MulAction.mem_fixedBy.mpr (h x)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem each_color_used (E : Finset (Sym2 V)) (k : ℕ) (v : V) (c : Coloring E k)
    (i : Fin k) : ∃ e : E, c.val e = i := by
  by_contra! h
  have hs := c.property v i
  simp [incidentCount, degreeContribution, h] at hs

private theorem colored_card (E : Finset (Sym2 V)) (k : ℕ) :
    Nat.card (Coloring E k) = factorizationCount E k * labelings V k := by
  classical
  let X := Coloring E k
  let A := Equiv.Perm (Fin k)
  let : Fintype X := Fintype.ofFinite X
  let : ∀ g : A, Fintype (MulAction.fixedBy X g) := fun _ => Fintype.ofFinite _
  let : Fintype (MulAction.orbitRel.Quotient A X) := Fintype.ofFinite _
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group A X
  have hperm : Fintype.card A = k.factorial := by simp [A, Fintype.card_perm]
  have hquot : Fintype.card (MulAction.orbitRel.Quotient A X) = factorizationCount E k :=
    Nat.card_eq_fintype_card.symm
  rw [hquot, hperm] at hburn
  change Nat.card X = factorizationCount E k * labelings V k
  rw [Nat.card_eq_fintype_card]
  by_cases hv : Nonempty V
  · obtain ⟨v⟩ := hv
    have hnonempty : Nonempty V := ⟨v⟩
    have hfix (g : A) (hg : g ≠ 1) : IsEmpty (MulAction.fixedBy X g) := by
      refine ⟨fun ⟨c, hc⟩ => hg ?_⟩
      apply Equiv.ext
      intro i
      obtain ⟨e, he⟩ := each_color_used E k v c i
      have h := congrArg (fun d : X => d.val e) (MulAction.mem_fixedBy.mp hc)
      change g (c.val e) = c.val e at h
      simpa [he] using h
    rw [Finset.sum_eq_single (1 : A)] at hburn
    · rw [card_fixedBy_of_all 1 (one_smul _)] at hburn
      simpa [labelings, hnonempty] using hburn
    · intro g _ hg
      let := hfix g hg
      exact Fintype.card_of_isEmpty
    · simp
  · have hv' : IsEmpty V := not_nonempty_iff.mp hv
    have he (e : Sym2 V) : False := Sym2.inductionOn e fun v _ => hv'.false v
    have hfix (g : A) : ∀ c : X, g • c = c := by
      intro c
      apply Subtype.ext
      funext e
      exact (he e.val).elim
    simp_rw [fun g : A => card_fixedBy_of_all g (hfix g), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hperm] at hburn
    simp only [labelings, hv, if_false, mul_one]
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) ((mul_comm _ _).trans hburn)

open scoped Classical in
private theorem stats_coefficient [Fintype V] (k r : ℕ) :
    MvPolynomial.coeff (quota (V := V) k r)
      (∏ e ∈ (⊤ : SimpleGraph V).edgeFinset, (edgePolynomial k r e + 1)) =
      (∑ E ∈ regularEdgeSets V k, factorizationCount E k ^ r) * labelings V k ^ r := by
  classical
  rw [Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one, MvPolynomial.coeff_sum, coeff_edges,
    ← Finset.sum_filter, regularEdgeSets]
  simp_rw [colored_card, mul_pow]
  rw [Finset.sum_mul]

private theorem labelings_pos (V : Type) (k : ℕ) : 0 < labelings V k := by
  classical
  by_cases h : Nonempty V <;> simp [labelings, h, Nat.factorial_pos]

end Proof_mo_252952

open OMA.S_mo_252952 Proof_mo_252952 in
theorem OMA.solution : type_of% @OMA.S_mo_252952.main := by
  classical
  intro V _ k
  constructor
  · intro G h
    have hreg := graph_regular G k h
    rw [coeff_edges, if_pos hreg, pow_one, colored_card,
      Nat.mul_div_cancel _ (labelings_pos V k)]
  · intro r
    rw [stats_coefficient (V := V), Nat.mul_div_cancel _ (pow_pos (labelings_pos V k) _)]
