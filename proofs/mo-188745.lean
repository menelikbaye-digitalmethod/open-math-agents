import OMAStatements.S_mo_188745

open OMA.S_mo_188745
open Polynomial Set
open scoped BigOperators

private theorem product_add (m n : Multiset ℝ) :
    rootProduct (m+n) = rootProduct m * rootProduct n := by
  simp [rootProduct]

private theorem product_monic (m : Multiset ℝ) : (rootProduct m).Monic := by
  apply monic_multiset_prod_of_monic
  exact fun _ _ => monic_X_sub_C _

private theorem product_roots (m : Multiset ℝ) : (rootProduct m).roots = m :=
  roots_multiset_prod_X_sub_C m

private theorem product_factor {m : Multiset ℝ} {a : ℝ} (ha : a ∈ m) :
    (X-C a)*rootProduct (m.erase a) = rootProduct m := by
  classical
  unfold rootProduct
  conv_rhs => rw [← Multiset.cons_erase ha]
  simp

private theorem product_eval (s : Finset ℝ) (x : ℝ) :
    (rootProduct s.val).eval x = ∏ t ∈ s, (x-t) := by
  rw [rootProduct, eval_multiset_prod, Multiset.map_map]
  change (s.val.map (fun t => (X-C t).eval x)).prod = (s.val.map (fun t => x-t)).prod
  simp only [eval_sub, eval_X,eval_C]

private theorem numerator_add (m n : Multiset ℝ) (w v : ℝ → ℝ)
    (hw : supported m w) (hv : supported n v) :
    numerator (m+n) (w+v) =
      numerator m w * rootProduct n + rootProduct m * numerator n v := by
  classical
  unfold numerator
  simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · have hs : m.toFinset ⊆ (m+n).toFinset := by simp
    rw [← Finset.sum_subset hs (fun t ht hn => by
      have h := hw t (by simpa using hn)
      simp [h])]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Multiset.erase_add_left_pos _ (by simpa using ht), product_add, mul_assoc]
  · have hs : n.toFinset ⊆ (m+n).toFinset := by simp
    rw [← Finset.sum_subset hs (fun t ht hn => by
      have h := hv t (by simpa using hn)
      simp [h])]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Multiset.erase_add_right_pos _ (by simpa using ht), product_add]
    ring

private theorem combine_encode (a b : ℝ) (m n : Multiset ℝ) (w v : ℝ → ℝ)
    (hw : supported m w) (hv : supported n v) :
    combine (encode a m w) (encode b n v) = encode (a*b) (m+n) (w+v) := by
  unfold combine encode
  simp only [product_add, numerator_add m n w v hw hv, map_mul, Prod.mk.injEq]
  constructor <;> ring

private theorem valid_add (m n : Multiset ℝ) (w v : ℝ → ℝ)
    (hw : residueData m w) (hv : residueData n v) :
    residueData (m+n) (w+v) := by
  refine ⟨?_, fun t => add_nonneg (hw.2.1 t) (hv.2.1 t), ?_⟩
  · intro t h
    rw [Multiset.mem_add, not_or] at h
    simp only [Pi.add_apply, hw.1 _ h.1, hv.1 _ h.2, add_zero]
  · intro h
    by_cases hm : m = 0
    · have hn : n ≠ 0 := by simpa [hm] using h
      obtain ⟨t,ht⟩ := hv.2.2 hn
      exact ⟨t, add_pos_of_nonneg_of_pos (hw.2.1 t) ht⟩
    · obtain ⟨t,ht⟩ := hw.2.2 hm
      exact ⟨t, add_pos_of_pos_of_nonneg ht (hv.2.1 t)⟩

private theorem eval_residue (s : Finset ℝ) (w : ℝ → ℝ) (a : ℝ) (ha : a ∈ s) :
    (numerator s.val w).eval a = w a * ∏ t ∈ s.erase a, (a-t) := by
  classical
  unfold numerator
  simp only [Finset.val_toFinset, eval_finsetSum, eval_mul, eval_C]
  rw [Finset.sum_eq_single a]
  · rw [← product_eval (s.erase a)]
    rfl
  · intro b hb hne
    have hab : a ∈ s.val.erase b := by
      change a ∈ s.erase b
      exact Finset.mem_erase.mpr ⟨hne.symm, ha⟩
    rw [← product_factor hab, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
      mul_zero]
  · exact fun h => False.elim (h ha)

private theorem omitted_factor_ne (s : Finset ℝ) (a : ℝ) :
    ∏ t ∈ s.erase a, (a-t) ≠ 0 := by
  classical
  exact Finset.prod_ne_zero_iff.mpr (fun t ht => sub_ne_zero.mpr (Finset.ne_of_mem_erase ht).symm)

private theorem cross_radius (m : Multiset ℝ) (w : ℝ → ℝ) :
    rootProduct m.toFinset.val * numerator m w =
      rootProduct m * numerator m.toFinset.val w := by
  classical
  unfold numerator
  simp only [Finset.val_toFinset, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hm : t ∈ m := Multiset.mem_toFinset.mp ht
  have hs : t ∈ m.toFinset.val := ht
  rw [← product_factor hs, ← product_factor hm]
  ring

private theorem encode_injective (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (m n : Multiset ℝ) (w v : ℝ → ℝ) (hw : supported m w) (hv : supported n v)
    (he : encode a m w = encode b n v) : a = b ∧ m = n ∧ w = v := by
  classical
  have hP := congrArg Prod.fst he
  have hl := congrArg Polynomial.leadingCoeff hP
  have hab : a = b := by
    simpa [encode, leadingCoeff_mul_monic (product_monic _)] using hl
  have hm := congrArg Polynomial.roots hP
  have hmn : m = n := by simpa [encode, product_roots, roots_C_mul _ ha, roots_C_mul _ hb] using hm
  subst b
  subst n
  refine ⟨rfl,rfl,?_⟩
  have hQ : C a * numerator m w = C a * numerator m v := congrArg Prod.snd he
  have hN := mul_left_cancel₀ (C_ne_zero.mpr ha) hQ
  have hx : numerator m.toFinset.val w = numerator m.toFinset.val v := by
    apply mul_left_cancel₀ (product_monic m).ne_zero
    rw [← cross_radius, ← cross_radius, hN]
  funext t
  by_cases ht : t ∈ m
  · have h := congrArg (Polynomial.eval t) hx
    rw [eval_residue _ _ _ (Multiset.mem_toFinset.mpr ht),
      eval_residue _ _ _ (Multiset.mem_toFinset.mpr ht)] at h
    exact mul_right_cancel₀ (omitted_factor_ne _ _) h
  · exact (hw _ ht).trans (hv _ ht).symm

private theorem numerator_degree (s : Finset ℝ) (w : ℝ → ℝ) :
    (numerator s.val w).degree < (s.card : WithBot ℕ) := by
  classical
  by_cases hs : s.Nonempty
  · have hn : (numerator s.val w).natDegree ≤ s.card-1 := by
      unfold numerator
      rw [Finset.val_toFinset]
      apply natDegree_sum_le_of_forall_le
      intro r hr
      have hr' : r ∈ s.val := hr
      calc
        _ ≤ (C (w r)).natDegree + (rootProduct (s.val.erase r)).natDegree :=
          natDegree_mul_le
        _ = _ := by
          rw [natDegree_C, zero_add, rootProduct, natDegree_multiset_prod_X_sub_C_eq_card,
            Multiset.card_erase_of_mem hr']
          rfl
    have hc : (numerator s.val w).natDegree < s.card :=
      hn.trans_lt (Nat.sub_lt (Finset.card_pos.mpr hs) (by decide : 0 < 1))
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hc)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [numerator]

private theorem interpolation (s : Finset ℝ) (p : ℝ[X])
    (hp : p.degree < (s.card : WithBot ℕ)) :
    p = numerator s.val (fun t => p.eval t / (rootProduct (s.val.erase t)).eval t) := by
  classical
  let n := numerator s.val (fun t => p.eval t / (rootProduct (s.val.erase t)).eval t)
  have he (r : ℝ) (hr : r ∈ s) : p.eval r = n.eval r := by
    dsimp [n]
    rw [eval_residue _ _ _ hr, ← product_eval (s.erase r)]
    have hn : (rootProduct (s.val.erase r)).eval r ≠ 0 := by
      rw [← show (s.erase r).val = s.val.erase r from rfl, product_eval]
      exact omitted_factor_ne s r
    change p.eval r = p.eval r / (rootProduct (s.val.erase r)).eval r *
      (rootProduct (s.val.erase r)).eval r
    rw [div_mul_cancel₀ _ hn]
  by_contra hn
  have hd : p-n ≠ 0 := sub_ne_zero.mpr hn
  have hroots : s.val ⊆ (p-n).roots := by
    intro r hr
    rw [mem_roots hd]
    change (p-n).eval r = 0
    rw [eval_sub, he r hr, sub_self]
  have hb : (s.card : WithBot ℕ) ≤ (p-n).degree := by
    rw [degree_eq_natDegree hd]
    exact_mod_cast card_le_degree_of_subset_roots hroots
  have hdeg := (degree_sub_le p n).trans_lt (max_lt hp (numerator_degree s _))
  exact (not_lt_of_ge hb) hdeg

private theorem eval_quotient (s : Finset ℝ) (w : ℝ → ℝ) (x : ℝ) (hx : x ∉ s) :
    (numerator s.val w).eval x / (rootProduct s.val).eval x =
      ∑ t ∈ s, w t/(x-t) := by
  classical
  have hD : (rootProduct s.val).eval x ≠ 0 := by
    rw [product_eval]
    exact Finset.prod_ne_zero_iff.mpr (fun r hr => sub_ne_zero.mpr (fun h => hx (h ▸ hr)))
  unfold numerator
  simp only [Finset.val_toFinset, eval_finsetSum, eval_mul, eval_C, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  have h := congrArg (Polynomial.eval x) (product_factor (show t ∈ s.val from ht))
  rw [eval_mul, eval_sub, eval_X, eval_C] at h
  have hm : (rootProduct (s.val.erase t)).eval x ≠ 0 := by
    intro hh
    rw [hh,mul_zero] at h
    exact hD h.symm
  have ht' : x ≠ t := fun hh => hx (hh ▸ ht)
  rw [← h]
  field_simp [hm, sub_ne_zero.mpr ht']

private theorem roots_in_gap (s : Finset ℝ) (w : ℝ → ℝ) (hw : ∀ t ∈ s, 0 < w t)
    (a : ℝ) (ha : a ∈ s) (b : ℝ) (hb : b ∈ s) (hab : a < b)
    (hgap : ∀ t ∈ s, t ≤ a ∨ b ≤ t) :
    ∃! c : ℝ, c ∈ Ioo a b ∧ (numerator s.val w).eval c = 0 := by
  classical
  let N := numerator s.val w
  have hba : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.ne', hb⟩
  have hab' : a ∈ s.erase b := Finset.mem_erase.mpr ⟨hab.ne, ha⟩
  have hprod :
      0 < ∏ t ∈ (s.erase a).erase b, ((a-t)*(b-t)) := by
    apply Finset.prod_pos
    intro t ht
    have h₁ := Finset.mem_erase.mp ht
    have h₂ := Finset.mem_erase.mp h₁.2
    rcases hgap t h₂.2 with ht' | ht'
    · exact mul_pos (sub_pos.mpr (lt_of_le_of_ne ht' h₂.1))
        (sub_pos.mpr (ht'.trans_lt hab))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hab.trans_le ht'))
        (sub_neg.mpr (lt_of_le_of_ne ht' h₁.1.symm))
  have hneg : N.eval a * N.eval b < 0 := by
    dsimp [N]
    rw [eval_residue s w a ha, eval_residue s w b hb,
      ← Finset.mul_prod_erase _ _ hba, ← Finset.mul_prod_erase _ _ hab',
      Finset.erase_right_comm (a := b) (b := a)]
    calc
      _ = ((w a*w b)*((a-b)*(b-a))) *
          (∏ t ∈ (s.erase a).erase b, (a-t)) * (∏ t ∈ (s.erase a).erase b, (b-t)) := by ring
      _ = ((w a*w b)*((a-b)*(b-a))) * ∏ t ∈ (s.erase a).erase b, ((a-t)*(b-t)) := by
        rw [mul_assoc, ← Finset.prod_mul_distrib]
      _ < 0 := mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (mul_pos (hw _ ha) (hw _ hb))
          (mul_neg_of_neg_of_pos (sub_neg.mpr hab) (sub_pos.mpr hab))) hprod
  have he : ∃ c ∈ Icc a b, N.eval c = 0 := by
    by_cases h : N.eval a < 0
    · have h' : 0 < N.eval b := by
        by_contra! h'
        exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos h.le h')) hneg
      exact intermediate_value_Icc hab.le N.continuous.continuousOn ⟨h.le,h'.le⟩
    · have h' : N.eval b < 0 := by
        by_contra! h'
        exact (not_lt_of_ge (mul_nonneg (le_of_not_gt h) h')) hneg
      exact intermediate_value_Icc' hab.le N.continuous.continuousOn ⟨h'.le,le_of_not_gt h⟩
  obtain ⟨c,hc,hcz⟩ := he
  have hca : c ≠ a := fun h => by rw [← h, hcz, zero_mul] at hneg; exact (lt_irrefl _ hneg)
  have hcb : c ≠ b := fun h => by rw [← h, hcz, mul_zero] at hneg; exact (lt_irrefl _ hneg)
  have hc' : c ∈ Ioo a b := ⟨lt_of_le_of_ne hc.1 hca.symm, lt_of_le_of_ne hc.2 hcb⟩
  refine ⟨c,⟨hc',hcz⟩,?_⟩
  have anti : StrictAntiOn (fun x : ℝ => ∑ t ∈ s, w t/(x-t)) (Ioo a b) := by
    intro x hx y hy hxy
    apply Finset.sum_lt_sum_of_nonempty ⟨a,ha⟩
    intro t ht
    have hden : 0 < (x-t)*(y-t) := by
      rcases hgap t ht with h | h
      · exact mul_pos (sub_pos.mpr (h.trans_lt hx.1)) (sub_pos.mpr (h.trans_lt hy.1))
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hx.2.trans_le h))
          (sub_neg.mpr (hy.2.trans_le h))
    have h₁ : x-t ≠ 0 := fun h => by rw [h,zero_mul] at hden; exact (lt_irrefl _ hden)
    have h₂ : y-t ≠ 0 := fun h => by rw [h,mul_zero] at hden; exact (lt_irrefl _ hden)
    apply sub_pos.mp
    have hv : w t/(x-t)-w t/(y-t) = (w t*(y-x))/((x-t)*(y-t)) := by
      field_simp
      ring
    rw [hv]
    exact div_pos (mul_pos (hw t ht) (sub_pos.mpr hxy)) hden
  have hnot (x : ℝ) (hx : x ∈ Ioo a b) : x ∉ s := fun h => by
    rcases hgap x h with h | h
    · exact (not_lt_of_ge h) hx.1
    · exact (not_lt_of_ge h) hx.2
  intro d hd
  apply anti.injOn hd.1 hc'
  change (∑ t ∈ s, w t/(d-t)) = (∑ t ∈ s, w t/(c-t))
  rw [← eval_quotient _ _ _ (hnot d hd.1), ← eval_quotient _ _ _ (hnot c hc'),
    hd.2,hcz,zero_div,zero_div]

theorem OMA.solution : type_of% @OMA.S_mo_188745.main := by
  exact ⟨combine_encode, valid_add, encode_injective, interpolation, roots_in_gap⟩
