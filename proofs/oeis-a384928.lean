import OMAStatements.S_oeis_a384928

open OMA.S_oeis_a384928

private lemma even_sym_filter (L : ℕ) (p : ℕ → Bool)
    (hsym : ∀ i < L, p (L - 1 - i) = p i)
    (hmid : ∀ i < L, 2 * i + 1 = L → p i = false) :
    Even ((List.range L).filter p).length := by
  induction L using Nat.strong_induction_on generalizing p with
  | h L ih =>
    match L with
    | 0 => simp
    | 1 =>
      have h0 := hmid 0 (by omega) rfl
      simp [List.range_succ, h0]
    | L + 2 =>
      have hsplit : List.range (L + 2) = 0 :: (List.range L).map (· + 1) ++ [L + 1] := by
        rw [List.range_succ, List.range_succ_eq_map]
      rw [hsplit, List.filter_append, List.length_append, List.filter_cons, List.filter_map]
      have hend : p (L + 1) = p 0 := by simpa using hsym 0 (by omega)
      have hmid_even : Even ((List.range L).filter (p ∘ (· + 1))).length :=
        ih L (by omega) (p ∘ (· + 1))
          (fun i hi => by
            change p (L - 1 - i + 1) = p (i + 1)
            rw [show L - 1 - i + 1 = L + 2 - 1 - (i + 1) by omega]
            exact hsym (i + 1) (by omega))
          (fun i hi hm => hmid (i + 1) (by omega) (by omega))
      simp only [List.filter_cons, List.filter_nil, hend]
      cases p 0 <;> simp_all

theorem OMA.solution : type_of% @OMA.S_oeis_a384928.main := by
  intro k
  set m := tri (2 * k + 1)
  have hm : m = (2 * k + 1) * (k + 1) := by
    change (2 * k + 1) * (2 * k + 1 + 1) / 2 = (2 * k + 1) * (k + 1)
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, ← Nat.mul_assoc, Nat.mul_comm (2 * k + 1) 2,
      Nat.mul_assoc, Nat.mul_div_right _ (by decide)]
  have hm0 : 0 < m := by rw [hm]; exact Nat.mul_pos (by omega) (by omega)
  set ds := sortedDivisors m
  have hmem : ∀ d, d ∈ ds ↔ d ∣ m := fun d => by
    simp [ds, sortedDivisors, Nat.mem_divisors, hm0.ne']
  have hnodup : ds.Nodup := Finset.sort_nodup m.divisors (· ≤ ·)
  have hle : ds.Pairwise (· ≤ ·) := Finset.pairwise_sort m.divisors (· ≤ ·)
  have hlt : ds.Pairwise (· < ·) :=
    (List.pairwise_and_iff.mpr ⟨hle, hnodup⟩).imp fun ⟨a, b⟩ => lt_of_le_of_ne a b
  have hget_lt : ∀ {i j} (hi : i < ds.length) (hj : j < ds.length), i < j → ds[i] < ds[j] :=
    fun hi hj hij => List.pairwise_iff_getElem.mp hlt _ _ hi hj hij
  have hlen : 0 < ds.length := List.length_pos_of_mem ((hmem 1).mpr (one_dvd m))
  have hrev : ds.reverse = ds.map (m / ·) := by
    have hmap_nd : (ds.map (m / ·)).Nodup := by
      refine List.Nodup.map_on (fun a ha b hb hab => ?_) hnodup
      have ha' := Nat.mul_div_cancel' ((hmem a).mp ha)
      have hb' := Nat.mul_div_cancel' ((hmem b).mp hb)
      have hpos : 0 < m / a := Nat.div_pos (Nat.le_of_dvd hm0 ((hmem a).mp ha))
        (Nat.pos_of_dvd_of_pos ((hmem a).mp ha) hm0)
      rw [hab] at ha'
      exact Nat.eq_of_mul_eq_mul_right (hab ▸ hpos) (ha'.trans hb'.symm)
    have hperm : ds.reverse.Perm (ds.map (m / ·)) :=
      (List.perm_ext_iff_of_nodup (List.nodup_reverse.mpr hnodup) hmap_nd).mpr fun x => by
        simp only [List.mem_reverse, List.mem_map, hmem]
        exact ⟨fun hx => ⟨m / x, Nat.div_dvd_of_dvd hx, Nat.div_div_self hx hm0.ne'⟩,
          fun ⟨d, hd, hdx⟩ => hdx ▸ Nat.div_dvd_of_dvd hd⟩
    have hdec1 : ds.reverse.Pairwise (· > ·) := by
      rw [List.pairwise_reverse]; exact hlt
    have hdec2 : (ds.map (m / ·)).Pairwise (· > ·) := by
      rw [List.pairwise_map]
      refine hlt.imp_of_mem fun {a b} ha hb hab => ?_
      have ha' := Nat.mul_div_cancel' ((hmem a).mp ha)
      have hb' := Nat.mul_div_cancel' ((hmem b).mp hb)
      have ha0 : 0 < m / a := Nat.div_pos (Nat.le_of_dvd hm0 ((hmem a).mp ha))
        (Nat.pos_of_dvd_of_pos ((hmem a).mp ha) hm0)
      by_contra h
      have hle' : m / a ≤ m / b := Nat.not_lt.mp h
      have : a * (m / a) < b * (m / b) :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hab ha0) (Nat.mul_le_mul_left b hle')
      omega
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => (lt_asymm h1 h2).elim) hdec1 hdec2
  have hmul : ∀ (i j : ℕ) (hi : i < ds.length) (hj : j < ds.length),
      i + j + 1 = ds.length → ds[i] * ds[j] = m := fun i j hi hj hij => by
    have h1 : ds[j] = (ds.reverse)[i]'(by simp [hi]) := by
      simp [List.getElem_reverse, show ds.length - 1 - i = j by omega]
    simp only [h1, hrev, List.getElem_map]
    exact Nat.mul_div_cancel' ((hmem _).mp (List.getElem_mem hi))
  have hgetD : ∀ (i : ℕ) (hi : i < ds.length), ds.getD i 0 = ds[i] := fun i hi => by
    simp [List.getD_eq_getElem?_getD, hi]
  have hne : ds.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos hlen)
  change Odd (numTwoDenseSublists m)
  simp only [numTwoDenseSublists, show sortedDivisors m = ds from rfl, hne,
    Bool.false_eq_true, ↓reduceIte]
  suffices h : Even ((List.range (ds.length - 1)).filter
      (fun i => decide (2 * ds.getD i 0 < ds.getD (i + 1) 0))).length by
    obtain ⟨t, ht⟩ := h; exact ⟨t, by omega⟩
  refine even_sym_filter (ds.length - 1) _ (fun i hi => ?_) (fun i hi hmid => ?_)
  · set j := ds.length - 1 - 1 - i
    have hj : j + 1 < ds.length := by omega
    have hi1 : i + 1 < ds.length := by omega
    rw [hgetD j (by omega), hgetD (j + 1) hj, hgetD i (by omega), hgetD (i + 1) hi1]
    have hm1 := hmul i (j + 1) (by omega) hj (by omega)
    have hm2 := hmul (i + 1) j hi1 (by omega) (by omega)
    have hdi : 0 < ds[i] := Nat.pos_of_dvd_of_pos ((hmem _).mp (List.getElem_mem _)) hm0
    have hdi1 : 0 < ds[i + 1] := Nat.pos_of_dvd_of_pos ((hmem _).mp (List.getElem_mem _)) hm0
    have hdj : 0 < ds[j] := Nat.pos_of_dvd_of_pos ((hmem _).mp (List.getElem_mem _)) hm0
    have hdj1 : 0 < ds[j + 1] := Nat.pos_of_dvd_of_pos ((hmem _).mp (List.getElem_mem _)) hm0
    simp only [decide_eq_decide]
    constructor <;> intro h
    · have : m * (2 * ds[i]) < m * ds[i + 1] := by
        calc m * (2 * ds[i]) = 2 * ds[j] * ds[i + 1] * ds[i] := by rw [← hm2]; ac_rfl
          _ < ds[j + 1] * ds[i + 1] * ds[i] :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h hdi1) hdi
          _ = m * ds[i + 1] := by rw [← hm1]; ac_rfl
      exact Nat.lt_of_mul_lt_mul_left this
    · have : m * (2 * ds[j]) < m * ds[j + 1] := by
        calc m * (2 * ds[j]) = 2 * ds[i] * ds[j + 1] * ds[j] := by rw [← hm1]; ac_rfl
          _ < ds[i + 1] * ds[j + 1] * ds[j] :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h hdj1) hdj
          _ = m * ds[j + 1] := by rw [← hm2]; ac_rfl
      exact Nat.lt_of_mul_lt_mul_left this
  · have hi1 : i + 1 < ds.length := by omega
    rw [hgetD i (by omega), hgetD (i + 1) hi1, decide_eq_false_iff_not]
    have hprod : ds[i] * ds[i + 1] = m := hmul i (i + 1) (by omega) hi1 (by omega)
    have hk1_mem : k + 1 ∈ ds := (hmem (k + 1)).mpr (hm ▸ dvd_mul_left (k + 1) (2 * k + 1))
    obtain ⟨t, ht, hdt⟩ := List.getElem_of_mem hk1_mem
    have hge : k + 1 ≤ ds[i] := by
      by_contra hlt'
      have hti : i < t := by
        by_contra hle'
        have : t ≤ i := by omega
        rcases eq_or_lt_of_le this with rfl | hlt''
        · omega
        · have := hget_lt ht (by omega) hlt''; omega
      have hle1 : ds[i + 1] ≤ k + 1 := by
        rw [← hdt]
        rcases eq_or_lt_of_le (show i + 1 ≤ t by omega) with rfl | hlt''
        · exact le_rfl
        · exact (hget_lt hi1 ht hlt'').le
      have h1 : ds[i] * ds[i + 1] < (k + 1) * (k + 1) :=
        Nat.lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_dvd_of_pos ((hmem _).mp (List.getElem_mem _)) hm0))
          (Nat.mul_le_mul_left (k + 1) hle1)
      have h2 : (k + 1) * (k + 1) ≤ (2 * k + 1) * (k + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hle2 : ds[i + 1] ≤ 2 * k + 1 := by
      by_contra hgt
      have : (k + 1) * (2 * k + 1) < ds[i] * ds[i + 1] :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2 * k + 1) hge)
          (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
      rw [hprod, hm, Nat.mul_comm] at this
      omega
    omega
