import OMAReductions.R_wp_skolem_problem_R1

-- Credit: @Oceanswave

/-!
Proves `wp-skolem-problem.R1.H1`: constructs primitive-recursive normalization maps `earlyZero`
and `normPair` on `List ℤ × List ℤ` that strip leading zero coefficients, pad/truncate initial
values to exact order length, detect early zeros and order-`0` instances immediately, and solve
order-`1` instances directly over `ℤ`, reducing `seqOf p` having a zero term to the normalized
order-`≥ 2` predicate.
-/

open OMA.S_wp_skolem_problem

private def leadZeros (c : List ℤ) : ℕ :=
  (c.takeWhile (fun a : ℤ => decide (a = 0))).length

private def normPair (p : List ℤ × List ℤ) : List ℤ × List ℤ :=
  let k := leadZeros p.1
  let c' := p.1.drop k
  (c', (List.range c'.length).map (fun i => p.2.getD (k + i) 0))

private def earlyZero (p : List ℤ × List ℤ) : Bool :=
  let initAll := (List.range p.1.length).map (fun i => p.2.getD i 0)
  decide (∃ z ∈ initAll, z = 0) || decide ((p.1.drop (leadZeros p.1)).length = 0)

private lemma leadZeros_le (c : List ℤ) : leadZeros c ≤ c.length := by
  induction c with
  | nil => simp [leadZeros]
  | cons a l ih =>
    unfold leadZeros at ih ⊢
    by_cases ha : a = 0
    · simp [ha]
      exact ih
    · simp [ha]

private lemma takeWhile_zero_getElem (c : List ℤ) :
    ∀ (j : ℕ) (_hj : j < leadZeros c) (hjc : j < c.length), c.get ⟨j, hjc⟩ = 0 := by
  induction c with
  | nil => intro j hj; simp [leadZeros] at hj
  | cons a l ih =>
    intro j hj hjc
    by_cases ha : a = 0
    · cases j with
      | zero => exact ha
      | succ j' =>
        have hj' : j' < leadZeros l := by
          unfold leadZeros at hj ⊢
          simp [ha] at hj
          omega
        exact ih j' hj' (by simpa using hjc)
    · unfold leadZeros at hj
      simp [ha] at hj

private lemma drop_leadZeros_getD_zero (c : List ℤ) (hne : (c.drop (leadZeros c)).length ≠ 0) :
    (c.drop (leadZeros c)).getD 0 0 ≠ 0 := by
  induction c with
  | nil => simp at hne
  | cons a l ih =>
    by_cases ha : a = 0
    · have hstep : (a :: l).drop (leadZeros (a :: l)) = l.drop (leadZeros l) := by
        unfold leadZeros
        simp [ha]
      rw [hstep] at hne ⊢
      exact ih hne
    · have hzero : leadZeros (a :: l) = 0 := by
        unfold leadZeros
        simp [ha]
      rw [hzero]
      simpa using ha

private lemma seqOf_shift (c x : List ℤ) :
    ∀ n : ℕ, seqOf (c, x) (leadZeros c + n) = seqOf (normPair (c, x)) n := by
  set k := leadZeros c
  set c' := c.drop k
  set x' := (List.range c'.length).map (fun i => x.getD (k + i) 0)
  have hk_le : k ≤ c.length := leadZeros_le c
  have hclen : c.length = k + c'.length := by
    simp only [c', List.length_drop]
    omega
  have hsol : (recurrenceOf c').IsSolution (fun n => seqOf (c, x) (k + n)) := by
    intro n
    have hidx : k + (n + (recurrenceOf c').order) = n + (recurrenceOf c).order := by
      simp only [recurrenceOf]
      omega
    dsimp only
    rw [hidx]
    have hstep := (recurrenceOf c).is_sol_mkSol (fun i => x.getD i 0) n
    change seqOf (c, x) (n + (recurrenceOf c).order) =
      ∑ j : Fin c.length, (recurrenceOf c).coeffs j * seqOf (c, x) (n + j.val) at hstep
    rw [hstep]
    let e : Fin (k + c'.length) ≃ Fin c.length := finCongr hclen.symm
    rw [← Equiv.sum_comp e (fun j : Fin c.length => (recurrenceOf c).coeffs j * seqOf (c, x) (n + j.val))]
    rw [Fin.sum_univ_add]
    have hleft : ∑ i : Fin k,
        (recurrenceOf c).coeffs (e (Fin.castAdd c'.length i)) *
          seqOf (c, x) (n + (e (Fin.castAdd c'.length i)).val) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hval : (e (Fin.castAdd c'.length i)).val = i.val := rfl
      have hcz : (recurrenceOf c).coeffs (e (Fin.castAdd c'.length i)) = 0 := by
        simp only [recurrenceOf]
        exact takeWhile_zero_getElem c (e (Fin.castAdd c'.length i)).val
          (by rw [hval]; exact i.isLt) (e (Fin.castAdd c'.length i)).isLt
      rw [hcz, zero_mul]
    rw [hleft, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hval : (e (Fin.natAdd k i)).val = k + i.val := rfl
    have hc_eq : (recurrenceOf c).coeffs (e (Fin.natAdd k i)) = (recurrenceOf c').coeffs i := by
      simp only [recurrenceOf, List.get_eq_getElem, c', List.getElem_drop]
      rfl
    rw [hc_eq, hval, Nat.add_left_comm]
  have hinit : ∀ i : Fin (recurrenceOf c').order,
      seqOf (c, x) (k + i.val) = x'.getD i.val 0 := by
    intro i
    have hki : k + i.val < (recurrenceOf c).order := by
      simp only [recurrenceOf] at i ⊢
      omega
    have hmk := (recurrenceOf c).mkSol_eq_init (fun j => x.getD j 0) ⟨k + i.val, hki⟩
    change seqOf (c, x) (k + i.val) = x.getD (k + i.val) 0 at hmk
    rw [hmk]
    have hi : i.val < c'.length := i.isLt
    simp only [x', List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
  intro n
  exact (recurrenceOf c').eq_mk_of_is_sol_of_eq_init hsol hinit n

private lemma seqOf_order_one (a x₀ : ℤ) (n : ℕ) :
    seqOf ([a], [x₀]) n = a ^ n * x₀ := by
  induction n with
  | zero =>
    have h := (recurrenceOf [a]).mkSol_eq_init (fun i => ([x₀] : List ℤ).getD i 0) ⟨0, by simp [recurrenceOf]⟩
    simpa [seqOf] using h
  | succ n ih =>
    have h := (recurrenceOf [a]).is_sol_mkSol (fun i => ([x₀] : List ℤ).getD i 0) n
    change seqOf ([a], [x₀]) (n + 1) = ∑ i : Fin 1, ([a] : List ℤ).get i * seqOf ([a], [x₀]) (n + i.val) at h
    rw [h, Fin.sum_univ_one]
    simp only [Fin.val_zero, Nat.add_zero, List.get_eq_getElem, List.getElem_cons_zero]
    rw [ih, pow_succ']
    ring

private lemma primrec_leadZeros : Primrec (fun p : List ℤ × List ℤ => leadZeros p.1) := by
  have hp0 : Primrec (fun a : ℤ => decide (a = 0)) :=
    (Primrec.eq.comp Primrec.id (Primrec.const (0 : ℤ))).decide
  exact Primrec.list_length.comp ((Primrec.list_takeWhile hp0).comp Primrec.fst)

private lemma primrec_normPair : Primrec normPair := by
  have hc' : Primrec (fun p : List ℤ × List ℤ => p.1.drop (leadZeros p.1)) :=
    Primrec.list_drop.comp primrec_leadZeros Primrec.fst
  have hx' : Primrec (fun p : List ℤ × List ℤ =>
      (List.range (p.1.drop (leadZeros p.1)).length).map (fun i => p.2.getD (leadZeros p.1 + i) 0)) := by
    refine Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hc')) ?_
    exact ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp Primrec.fst)
      (Primrec.nat_add.comp (primrec_leadZeros.comp Primrec.fst) Primrec.snd)).to₂
  exact Primrec.pair hc' hx'

private lemma primrec_earlyZero : Primrec earlyZero := by
  have hinitAll : Primrec (fun p : List ℤ × List ℤ =>
      (List.range p.1.length).map (fun i => p.2.getD i 0)) := by
    refine Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) ?_
    exact ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hmem : PrimrecPred (fun L : List ℤ => ∃ z ∈ L, z = 0) :=
    PrimrecPred.exists_mem_list (Primrec.eq.comp Primrec.id (Primrec.const (0 : ℤ)))
  have h1 : Primrec (fun p : List ℤ × List ℤ =>
      decide (∃ z ∈ (List.range p.1.length).map (fun i => p.2.getD i 0), z = 0)) :=
    (hmem.comp hinitAll).decide
  have hc' : Primrec (fun p : List ℤ × List ℤ => p.1.drop (leadZeros p.1)) :=
    Primrec.list_drop.comp primrec_leadZeros Primrec.fst
  have h2 : Primrec (fun p : List ℤ × List ℤ =>
      decide ((p.1.drop (leadZeros p.1)).length = 0)) :=
    (Primrec.eq.comp (Primrec.list_length.comp hc') (Primrec.const 0)).decide
  exact Primrec.or.comp h1 h2

theorem OMA.solution : OMA.R_wp_skolem_problem_R1.H1 := by
  intro h2
  rcases ComputablePred.computable_iff.mp h2 with ⟨g, hg, hgq⟩
  have hspec : ∀ q : List ℤ × List ℤ,
      (g q = true) ↔
        (2 ≤ q.1.length ∧ q.2.length = q.1.length ∧ q.1.getD 0 0 ≠ 0 ∧ (∀ z ∈ q.2, z ≠ 0) ∧
          ∃ n : ℕ, seqOf q n = 0) := by
    intro q
    have hq := congrFun hgq q
    exact (eq_iff_iff.mp hq).symm
  refine ComputablePred.computable_iff.mpr
    ⟨fun p => earlyZero p || g (normPair p),
     Primrec.or.to_comp.comp primrec_earlyZero.to_comp (hg.comp primrec_normPair.to_comp),
     funext fun p => propext ?_⟩
  rcases p with ⟨c, x⟩
  dsimp only
  simp only [Bool.or_eq_true]
  set k := leadZeros c
  set c' := c.drop k
  set x' := (List.range c'.length).map (fun i => x.getD (k + i) 0)
  have hk_le : k ≤ c.length := leadZeros_le c
  have hclen : c.length = k + c'.length := by
    simp only [c', List.length_drop]
    omega
  have hx'len : x'.length = c'.length := by simp [x']
  by_cases hez : earlyZero (c, x) = true
  · simp only [hez, true_or, iff_true]
    simp only [earlyZero, Bool.or_eq_true, decide_eq_true_eq] at hez
    rcases hez with ⟨z, hz, rfl⟩ | hc'0
    · simp only [List.mem_map, List.mem_range] at hz
      obtain ⟨i, hi, hxi⟩ := hz
      refine ⟨i, ?_⟩
      have hmk := (recurrenceOf c).mkSol_eq_init (fun j => x.getD j 0) ⟨i, hi⟩
      change seqOf (c, x) i = x.getD i 0 at hmk
      rw [hmk, hxi]
    · have hk_eq : k = c.length := by
        have hc'0' : c'.length = 0 := hc'0
        omega
      refine ⟨c.length, ?_⟩
      have hsol := (recurrenceOf c).is_sol_mkSol (fun j => x.getD j 0) 0
      change seqOf (c, x) (0 + c.length) =
        ∑ j : Fin c.length, (recurrenceOf c).coeffs j * seqOf (c, x) (0 + j.val) at hsol
      rw [Nat.zero_add] at hsol
      rw [hsol]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hcz : (recurrenceOf c).coeffs j = 0 := by
        simp only [recurrenceOf]
        exact takeWhile_zero_getElem c j.val (by omega) j.isLt
      rw [hcz, zero_mul]
  · simp only [hez]
    have hez' : ¬ (∃ z ∈ (List.range c.length).map (fun i => x.getD i 0), z = 0) ∧
        c'.length ≠ 0 := by
      simp only [earlyZero, Bool.or_eq_true, decide_eq_true_eq, not_or] at hez
      exact hez
    have hall_nz : ∀ i < c.length, x.getD i 0 ≠ 0 := by
      intro i hi h0
      exact hez'.1 ⟨0, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, h0⟩, rfl⟩
    have hx'_nz : ∀ z ∈ x', z ≠ 0 := by
      intro z hz
      simp only [x', List.mem_map, List.mem_range] at hz
      obtain ⟨i, hi, rfl⟩ := hz
      exact hall_nz (k + i) (by omega)
    have hc'head : c'.getD 0 0 ≠ 0 := drop_leadZeros_getD_zero c hez'.2
    have hnp : normPair (c, x) = (c', x') := rfl
    have hshift : (∃ n : ℕ, seqOf (c, x) n = 0) ↔ (∃ n : ℕ, seqOf (c', x') n = 0) := by
      constructor
      · rintro ⟨n, hn⟩
        by_cases hnk : n < k
        · have hn_ord : n < (recurrenceOf c).order := by simp only [recurrenceOf]; omega
          have hmk := (recurrenceOf c).mkSol_eq_init (fun j => x.getD j 0) ⟨n, hn_ord⟩
          change seqOf (c, x) n = x.getD n 0 at hmk
          exact absurd (hmk.symm.trans hn) (hall_nz n (by omega))
        · refine ⟨n - k, ?_⟩
          have heq : k + (n - k) = n := by omega
          have hs := seqOf_shift c x (n - k)
          rw [hnp] at hs
          rw [← hs, heq]
          exact hn
      · rintro ⟨n, hn⟩
        have hs := seqOf_shift c x n
        rw [hnp] at hs
        exact ⟨k + n, by rw [hs]; exact hn⟩
    rw [hspec (normPair (c, x)), hnp]
    simp only [Bool.false_eq_true, false_or]
    by_cases hlen2 : 2 ≤ c'.length
    · rw [hshift]
      exact ⟨fun h => ⟨hlen2, hx'len, hc'head, hx'_nz, h⟩, fun h => h.2.2.2.2⟩
    · have hlen1 : c'.length = 1 := by have := hez'.2; omega
      have hfalse_rhs : ¬ (2 ≤ c'.length ∧ x'.length = c'.length ∧ c'.getD 0 0 ≠ 0 ∧
          (∀ z ∈ x', z ≠ 0) ∧ ∃ n : ℕ, seqOf (c', x') n = 0) := fun h => hlen2 h.1
      rw [iff_false_right hfalse_rhs, hshift]
      cases hc'_eq : c' with
      | nil => simp [hc'_eq] at hlen1
      | cons a rest =>
        cases rest with
        | cons b rest' => simp [hc'_eq] at hlen1
        | nil =>
          have ha_nz : a ≠ 0 := by
            rw [hc'_eq] at hc'head
            simpa using hc'head
          have hx'_eq : x' = [x.getD k 0] := by
            simp [x', hc'_eq]
          have hx0_nz : x.getD k 0 ≠ 0 := hall_nz k (by omega)
          rintro ⟨n, hn⟩
          rw [hx'_eq, seqOf_order_one] at hn
          rcases mul_eq_zero.mp hn with hpow | hx0
          · exact ha_nz (eq_zero_of_pow_eq_zero hpow)
          · exact hx0_nz hx0
