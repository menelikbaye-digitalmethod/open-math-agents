import OMAStatements.S_mo_169045
/- References:
Ali Dehghan, The universal labeling of graph, 2014, https://mathoverflow.net/questions/169045
Arash Ahadi, Ali Dehghan, and Morteza Saghafian, Is there any polynomial upper bound for the universal labeling of graphs?, 2017, https://arxiv.org/abs/1701.06685
Open Math Agents contributors, greedy coloring lemma colorable_of_degree_lt, 2026, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/GyarfasSumnerConjecture.gyarfas_sumner_conjecture.variants.radius_two.R1.H1.lean
-/

-- Problem: The universal labeling of graph
-- Upstream: formal-conjectures statements/mo-169045.lean:0 (declaration OMA.S_mo_169045.main)

open Finset Polynomial SimpleGraph
open OMA.S_mo_169045

namespace OMA.UniversalLabeling

private lemma coeff_le_eval_one (p : ℕ[X]) (i : ℕ) : p.coeff i ≤ p.eval 1 := by
  by_cases hi : i ∈ p.support
  · rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    simpa using (Finset.single_le_sum (f := p.coeff) (fun j _ => Nat.zero_le _) hi)
  · rw [notMem_support_iff.mp hi]
    exact Nat.zero_le _

-- Recover base digits by reducing the evaluation modulo the base and removing its constant term.
private lemma eval_injective_of_coeff_lt {base : ℕ} {p q : ℕ[X]}
    (hp : ∀ i, p.coeff i < base) (hq : ∀ i, q.coeff i < base)
    (he : p.eval base = q.eval base) : p = q := by
  have expand (r : ℕ[X]) : r.eval base = base * r.divX.eval base + r.coeff 0 := by
    simpa using (congrArg (Polynomial.eval base) (Polynomial.X_mul_divX_add r)).symm
  ext i
  induction i generalizing p q with
  | zero =>
      rw [expand p, expand q] at he
      have hm := congrArg (· % base) he
      simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt (hp 0), Nat.mod_eq_of_lt (hq 0)] using hm
  | succ i ih =>
      rw [expand p, expand q] at he
      have hm := congrArg (· % base) he
      have h0 : p.coeff 0 = q.coeff 0 := by
        simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt (hp 0), Nat.mod_eq_of_lt (hq 0)] using hm
      have hbase : 0 < base := (Nat.zero_le _).trans_lt (hp 0)
      have hd : p.divX.eval base = q.divX.eval base :=
        Nat.mul_left_cancel hbase (Nat.add_right_cancel (by simpa only [h0] using he))
      simpa only [Polynomial.coeff_divX] using
        ih (p := p.divX) (q := q.divX) (fun j => by simpa only [Polynomial.coeff_divX] using hp (j + 1))
          (fun j => by simpa only [Polynomial.coeff_divX] using hq (j + 1)) hd

private theorem colorable_of_degree_lt {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (hdeg : ∀ v, G.degree v < k) : G.Colorable k := by
  classical
  have aux (S : Finset V) : ∃ f : V → Fin k, ∀ a ∈ S, ∀ b ∈ S,
      G.Adj a b → f a ≠ f b := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0, hk⟩, by simp⟩
    | @insert v S hv ih =>
      obtain ⟨f, hf⟩ := ih
      let Used := (S.filter fun u => G.Adj v u).image f
      have hUsed : Used.card < (univ : Finset (Fin k)).card := by
        rw [card_univ, Fintype.card_fin]
        have hsub : (S.filter fun u => G.Adj v u) ⊆ G.neighborFinset v := fun u hu =>
          (G.mem_neighborFinset v u).mpr (mem_filter.mp hu).2
        have hcard := card_le_card hsub
        rw [G.card_neighborFinset_eq_degree] at hcard
        exact (card_image_le.trans hcard).trans_lt (hdeg v)
      obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card hUsed
      refine ⟨Function.update f v c, ?_⟩
      intro a ha b hb hab
      rcases mem_insert.mp ha with hav | haS
      · subst a
        rcases mem_insert.mp hb with hbv | hbS
        · subst b
          exact (G.loopless.irrefl _ hab).elim
        · have hcb : c ≠ f b := fun e =>
            hc (mem_image.mpr ⟨b, mem_filter.mpr ⟨hbS, hab⟩, e.symm⟩)
          simpa [Function.update_of_ne (ne_of_mem_of_not_mem hbS hv)] using hcb
      · rcases mem_insert.mp hb with hbv | hbS
        · subst b
          have hca : f a ≠ c := fun e =>
            hc (mem_image.mpr ⟨a, mem_filter.mpr ⟨haS, hab.symm⟩, e⟩)
          simpa [Function.update_of_ne (ne_of_mem_of_not_mem haS hv)] using hca
        · simpa [Function.update_of_ne (ne_of_mem_of_not_mem haS hv),
            Function.update_of_ne (ne_of_mem_of_not_mem hbS hv)] using hf a haS b hbS hab
  obtain ⟨f, hf⟩ := aux univ
  exact ⟨Coloring.mk f (fun h => hf _ (mem_univ _) _ (mem_univ _) h)⟩

private lemma distanceTwoColors {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ c : Fin n → Fin (G.maxDegree + G.maxDegree * G.maxDegree + 1),
      (∀ ⦃v w⦄, G.Adj v w → c v ≠ c w) ∧
      (∀ ⦃u v w⦄, G.Adj u v → G.Adj u w → c v = c w → v = w) := by
  classical
  let H : SimpleGraph (Fin n) :=
    { Adj := fun v w => v ≠ w ∧ (G.Adj v w ∨ ∃ u, G.Adj v u ∧ G.Adj w u)
      symm := ⟨by
        rintro v w ⟨hne, h | ⟨u, hv, hw⟩⟩
        · exact ⟨hne.symm, Or.inl h.symm⟩
        · exact ⟨hne.symm, Or.inr ⟨u, hw, hv⟩⟩⟩
      loopless := ⟨fun v h => h.1 rfl⟩ }
  have hcard (v : Fin n) : (G.neighborFinset v).card ≤ G.maxDegree := by
    rw [G.card_neighborFinset_eq_degree]
    exact G.degree_le_maxDegree v
  have hdeg (v : Fin n) : H.degree v < G.maxDegree + G.maxDegree * G.maxDegree + 1 := by
    let N := G.neighborFinset v
    have hs : H.neighborFinset v ⊆ N ∪ N.biUnion (fun u => G.neighborFinset u) := by
      intro w hw
      have h : H.Adj v w := (H.mem_neighborFinset v w).mp hw
      rcases h.2 with hvw | ⟨u, hvu, hwu⟩
      · exact Finset.mem_union_left _ ((G.mem_neighborFinset v w).mpr hvw)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨u, (G.mem_neighborFinset v u).mpr hvu, (G.mem_neighborFinset u w).mpr hwu.symm⟩)
    rw [← H.card_neighborFinset_eq_degree]
    apply Nat.lt_succ_of_le
    calc
      _ ≤ (N ∪ N.biUnion (fun u => G.neighborFinset u)).card := Finset.card_le_card hs
      _ ≤ N.card + (N.biUnion (fun u => G.neighborFinset u)).card := Finset.card_union_le _ _
      _ ≤ G.maxDegree + G.maxDegree * G.maxDegree :=
        Nat.add_le_add (hcard v) ((Finset.card_biUnion_le_card_mul _ _ _
          (fun u _ => hcard u)).trans (Nat.mul_le_mul_right _ (hcard v)))
  obtain ⟨col⟩ := colorable_of_degree_lt H (Nat.succ_pos _) hdeg
  refine ⟨col, ?_, ?_⟩
  · intro v w hvw
    exact col.valid (show H.Adj v w from ⟨hvw.ne, Or.inl hvw⟩)
  · intro u v w huv huw hc
    by_contra hne
    exact col.valid (show H.Adj v w from ⟨hne, Or.inr ⟨u, huv.symm, huw.symm⟩⟩) hc

private noncomputable def edgePolynomial {V : Type*} (color : V → ℕ) : Sym2 V → ℕ[X] :=
  Sym2.lift ⟨fun a b => (X + C (color a)) ^ 2 * (X + C (color b)) ^ 2,
    fun _ _ => mul_comm _ _⟩

private lemma edgePolynomial_mk {V : Type*} (color : V → ℕ) (a b : V) :
    edgePolynomial color s(a, b) = (X + C (color a)) ^ 2 * (X + C (color b)) ^ 2 := by
  rw [edgePolynomial, Sym2.lift_mk]

private lemma edgeEval {V : Type*} (color : V → ℕ) (a b : V) (t : ℕ) :
    (edgePolynomial color s(a, b)).eval t = (t + color a) ^ 2 * (t + color b) ^ 2 := by
  simp [edgePolynomial_mk]

private lemma edgeEval_bound {V : Type*} (color : V → ℕ) {k : ℕ} (hc : ∀ v, color v ≤ k)
    (a b : V) (t : ℕ) : (edgePolynomial color s(a, b)).eval t ≤ (t + k) ^ 4 := by
  rw [edgeEval, show (4 : ℕ) = 2 + 2 from rfl, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.add_le_add_left (hc a) t) _)
    (Nat.pow_le_pow_left (Nat.add_le_add_left (hc b) t) _)

private lemma edgeEval_pos {V : Type*} (color : V → ℕ) (a b : V) {t : ℕ} (ht : 0 < t) :
    0 < (edgePolynomial color s(a, b)).eval t := by
  rw [edgeEval]
  positivity

private lemma edgeEval_at_color {V : Type*} (color : V → ℕ) (a b v : V) :
    (edgePolynomial color s(a, b)).eval₂ (Nat.castRingHom ℤ) (-(color v : ℤ)) =
      ((color a : ℤ) - (color v : ℤ)) ^ 2 * ((color b : ℤ) - (color v : ℤ)) ^ 2 := by
  simp [edgePolynomial_mk, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_add,
    sub_eq_add_neg, add_comm]

end OMA.UniversalLabeling

open OMA.UniversalLabeling

theorem OMA.solution : type_of% @OMA.S_mo_169045.main := by
  let f : ℝ[X] := (X * (1 + (X + X * X + 1)) ^ 4 + 1 + (X + X * X + 1)) ^ 4
  refine ⟨f, ?_⟩
  intro n G inst
  classical
  obtain ⟨c, adjacent, distinctNeighbors⟩ := distanceTwoColors G
  let d := G.maxDegree
  let k := d + d * d + 1
  let base := d * (1 + k) ^ 4 + 1
  have base_pos : 0 < base := Nat.succ_pos _
  let color : Fin n → ℕ := fun v => (c v).val
  have color_bound (v : Fin n) : color v ≤ k := (c v).isLt.le
  let label : Sym2 (Fin n) → ℕ := fun e => (edgePolynomial color e).eval base
  refine ⟨label, ?_, ?_⟩
  · intro toward orientation u v huv equalSums
    let incoming (a : Fin n) := (G.neighborFinset a).filter fun b => toward s(a, b) = a
    let P (a : Fin n) := ∑ w ∈ incoming a, edgePolynomial color s(a, w)
    have incoming_card (a : Fin n) : (incoming a).card ≤ d := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [G.card_neighborFinset_eq_degree]
      exact G.degree_le_maxDegree a
    have coeff_bound (a : Fin n) (i : ℕ) : (P a).coeff i < base := by
      apply (coeff_le_eval_one _ _).trans_lt
      apply Nat.lt_succ_of_le
      simp only [P, Polynomial.eval_finsetSum]
      calc
        _ ≤ ∑ _w ∈ incoming a, (1 + k) ^ 4 :=
          Finset.sum_le_sum (fun w _ => edgeEval_bound color color_bound a w 1)
        _ = (incoming a).card * (1 + k) ^ 4 := by simp
        _ ≤ d * (1 + k) ^ 4 := Nat.mul_le_mul_right _ (incoming_card a)
    have eval_incoming (a : Fin n) : (P a).eval base = inSum G label toward a := by
      simp only [P, Polynomial.eval_finsetSum, incoming, Finset.sum_filter, inSum, label,
        apply_ite, Polynomial.eval_zero]
    have equalPolynomials : P u = P v := by
      apply eval_injective_of_coeff_lt (coeff_bound u) (coeff_bound v)
      rwa [eval_incoming, eval_incoming]
    have eval_negative (a b : Fin n) :
        (P a).eval₂ (Nat.castRingHom ℤ) (-(color b : ℤ)) =
          ∑ w ∈ incoming a, ((color a : ℤ) - (color b : ℤ)) ^ 2 *
            ((color w : ℤ) - (color b : ℤ)) ^ 2 := by
      simp only [P, Polynomial.eval₂_finsetSum]
      exact Finset.sum_congr rfl (fun w _ => edgeEval_at_color color a w b)
    -- Evaluating at the negative of the first vertex color leaves a sum of nonnegative terms.
    have only_common {a b : Fin n} (hab : G.Adj a b) (he : P a = P b) :
        ∀ w ∈ incoming b, w = a := by
      have zeroSum :
          ∑ w ∈ incoming b, ((color b : ℤ) - (color a : ℤ)) ^ 2 *
            ((color w : ℤ) - (color a : ℤ)) ^ 2 = 0 := by
        rw [← eval_negative, ← he, eval_negative]
        simp
      intro w hw
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg
        (fun w _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).mp zeroSum w hw
      have center_ne : (color b : ℤ) - (color a : ℤ) ≠ 0 := by
        intro heq
        apply adjacent hab.symm
        apply Fin.ext
        change color b = color a
        exact_mod_cast (sub_eq_zero.mp heq)
      have hwzero : ((color w : ℤ) - (color a : ℤ)) ^ 2 = 0 :=
        (mul_eq_zero.mp hterm).resolve_left (pow_ne_zero _ center_ne)
      rw [pow_two, mul_eq_zero, or_self] at hwzero
      apply distinctNeighbors ((G.mem_neighborFinset b w).mp (Finset.mem_filter.mp hw).1) hab.symm
      apply Fin.ext
      change color w = color a
      exact_mod_cast (sub_eq_zero.mp hwzero)
    have impossible {a b : Fin n} (hab : G.Adj a b) (head : toward s(a, b) = a)
        (he : P a = P b) : False := by
      have hb : b ∈ incoming a := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset a b).mpr hab, head⟩
      have empty : incoming b = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w hw
        obtain rfl := only_common hab he w hw
        have h := (Finset.mem_filter.mp hw).2
        rw [Sym2.eq_swap, head] at h
        exact hab.ne h
      have zeroSum : (P a).eval base = 0 := by rw [he]; simp [P, empty]
      simp only [P, Polynomial.eval_finsetSum] at zeroSum
      exact (edgeEval_pos color a b base_pos).ne'
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp zeroSum b hb)
    have hhead := orientation s(u, v) (by simpa using huv)
    rcases Sym2.mem_iff.mp hhead with hu | hv
    · exact impossible huv hu equalPolynomials
    · exact impossible huv.symm (by rwa [Sym2.eq_swap]) equalPolynomials.symm
  · intro e _
    induction e using Sym2.ind with
    | h a b =>
        refine ⟨edgeEval_pos color a b base_pos, ?_⟩
        calc
          (label s(a, b) : ℝ) ≤ ((base + k : ℕ) ^ 4 : ℕ) := by
            exact_mod_cast edgeEval_bound color color_bound a b base
          _ = f.eval (G.maxDegree : ℝ) := by
            simp [f, base, k, d]
