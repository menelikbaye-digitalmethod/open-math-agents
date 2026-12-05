import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R3

theorem OMAfin_pow (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    (m + 1) ^ n * m ≤ m ^ n * (m + 3 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h3 : (m + 1) * (m + 3 ^ n) ≤ m * (m + 3 ^ (n + 1)) := by
      have h3n : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
      have ha : 3 ^ n ≤ 3 ^ n * m := Nat.le_mul_of_pos_right _ (by omega)
      have hb : m ≤ 3 ^ n * m := Nat.le_mul_of_pos_left _ (by omega)
      rw [pow_succ]
      nlinarith
    calc (m + 1) ^ (n + 1) * m = (m + 1) * ((m + 1) ^ n * m) := by ring
      _ ≤ (m + 1) * (m ^ n * (m + 3 ^ n)) := Nat.mul_le_mul_left _ ih
      _ = m ^ n * ((m + 1) * (m + 3 ^ n)) := by ring
      _ ≤ m ^ n * (m * (m + 3 ^ (n + 1))) := Nat.mul_le_mul_left _ h3
      _ = m ^ (n + 1) * (m + 3 ^ (n + 1)) := by ring

theorem OMAfin_L (m : ℕ) (T : Multiset ℕ) (h : ∀ x ∈ T, m ≤ x) :
    (T.map (fun x => x + 1)).prod * m ^ Multiset.card T ≤
      T.prod * (m + 1) ^ Multiset.card T := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : m ≤ a := h a (Multiset.mem_cons_self a s)
    have ih' := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, Multiset.card_cons,
      pow_succ, pow_succ]
    have h1 : (a + 1) * m ≤ a * (m + 1) := by nlinarith
    calc (a + 1) * (s.map (fun x => x + 1)).prod * (m ^ Multiset.card s * m)
        = ((s.map (fun x => x + 1)).prod * m ^ Multiset.card s) * ((a + 1) * m) := by ring
      _ ≤ (s.prod * (m + 1) ^ Multiset.card s) * (a * (m + 1)) := Nat.mul_le_mul ih' h1
      _ = a * s.prod * ((m + 1) ^ Multiset.card s * (m + 1)) := by ring

theorem OMAfin_L3 (T : Multiset ℕ) : T.prod ≤ (T.map (fun x => x + 1)).prod := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
    exact Nat.mul_le_mul (Nat.le_succ a) ih

theorem OMAfin_pos (T : Multiset ℕ) (h : ∀ x ∈ T, 0 < x) : 0 < T.prod := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact Nat.mul_pos (h a (Multiset.mem_cons_self a s))
      (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)))

theorem OMAfin_arith (A B m n P0 P1 : ℕ) (hA : 0 < A) (hm : 0 < m) (hP0 : 0 < P0)
    (hlt : P0 < P1) (hE : A * P1 = B * P0) (hL : P1 * m ^ n ≤ P0 * (m + 1) ^ n) :
    m ≤ A * 3 ^ n := by
  by_contra hcon
  have hcon' : A * 3 ^ n < m := by omega
  have hC := OMAfin_pow m hm n
  have hmn : 0 < m ^ n := pow_pos hm n
  have h0 : m ^ n * (P1 * m) ≤ m ^ n * (P0 * (m + 3 ^ n)) := by
    calc m ^ n * (P1 * m) = (P1 * m ^ n) * m := by ring
      _ ≤ (P0 * (m + 1) ^ n) * m := Nat.mul_le_mul_right m hL
      _ = P0 * ((m + 1) ^ n * m) := by ring
      _ ≤ P0 * (m ^ n * (m + 3 ^ n)) := Nat.mul_le_mul_left P0 hC
      _ = m ^ n * (P0 * (m + 3 ^ n)) := by ring
  have h1 : P1 * m ≤ P0 * (m + 3 ^ n) := le_of_mul_le_mul_left h0 hmn
  have h2 : A * (P1 * m) ≤ A * (P0 * (m + 3 ^ n)) := Nat.mul_le_mul_left A h1
  have h3 : A * 3 ^ n * P0 < m * P0 := Nat.mul_lt_mul_of_pos_right hcon' hP0
  have h4 : (A * P1) * m < ((A + 1) * P0) * m := by nlinarith
  have h5 : A * P1 < (A + 1) * P0 := lt_of_mul_lt_mul_right h4 (Nat.zero_le m)
  rw [hE] at h5
  have h6 : B < A + 1 := lt_of_mul_lt_mul_right h5 (Nat.zero_le P0)
  have h7 : B * P0 ≤ A * P0 := Nat.mul_le_mul_right P0 (by omega)
  have h8 : A * P0 < A * P1 := by nlinarith
  omega

theorem OMAfin_min (A B m : ℕ) (T' : Multiset ℕ) (hA : 0 < A) (hm : 0 < m)
    (hpos : ∀ x ∈ T', 0 < x) (hmin : ∀ x ∈ T', m ≤ x)
    (heq : A * ((m + 1) * (T'.map (fun x => x + 1)).prod) = B * (m * T'.prod)) :
    m ≤ A * 3 ^ (Multiset.card T' + 1) := by
  have hP0' := OMAfin_pos T' hpos
  have hL3 := OMAfin_L3 T'
  have hL := OMAfin_L m (m ::ₘ T') (by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · exact hmin x hx)
  rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, Multiset.card_cons] at hL
  have hlt : m * T'.prod < (m + 1) * (T'.map (fun x => x + 1)).prod := by nlinarith
  exact OMAfin_arith A B m _ _ _ hA hm (Nat.mul_pos hm hP0') hlt heq hL

theorem OMAfin_G (K : ℕ) : ∀ A B : ℕ, ∃ M : ℕ, ∀ T : Multiset ℕ, Multiset.card T ≤ K →
    (∀ x ∈ T, 0 < x) → 0 < A → A * (T.map (fun x => x + 1)).prod = B * T.prod →
    ∀ x ∈ T, x ≤ M := by
  induction K with
  | zero =>
    intro A B
    refine ⟨0, ?_⟩
    intro T hT _ _ _ x hx
    have hT0 : T = 0 := Multiset.card_eq_zero.mp (Nat.le_zero.mp hT)
    rw [hT0] at hx
    simp at hx
  | succ K ih =>
    intro A B
    choose f hf using ih
    refine ⟨A * 3 ^ (K + 1) + (Finset.range (A * 3 ^ (K + 1) + 1)).sup
      (fun m => f (A * (m + 1)) (B * m)), ?_⟩
    intro T hT hpos hA heq x hx
    have hne : T.toFinset.Nonempty := ⟨x, Multiset.mem_toFinset.mpr hx⟩
    obtain ⟨m, hmT, hmin⟩ := Finset.exists_min_image T.toFinset id hne
    have hmT' : m ∈ T := Multiset.mem_toFinset.mp hmT
    have hmin' : ∀ y ∈ T, m ≤ y := fun y hy => hmin y (Multiset.mem_toFinset.mpr hy)
    obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hmT'
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons] at heq
    have hm0 : 0 < m := hpos m (Multiset.mem_cons_self m T')
    have hpos' : ∀ y ∈ T', 0 < y := fun y hy => hpos y (Multiset.mem_cons_of_mem hy)
    have hmin'' : ∀ y ∈ T', m ≤ y := fun y hy => hmin' y (Multiset.mem_cons_of_mem hy)
    have hcard : Multiset.card T' ≤ K := by
      rw [Multiset.card_cons] at hT
      omega
    have hmb : m ≤ A * 3 ^ (K + 1) :=
      (OMAfin_min A B m T' hA hm0 hpos' hmin'' heq).trans
        (Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rcases Multiset.mem_cons.mp hx with rfl | hxT'
    · omega
    · have h1 := hf (A * (m + 1)) (B * m) T' hcard hpos' (Nat.mul_pos hA (Nat.succ_pos m))
        (by rw [mul_assoc, mul_assoc]; exact heq) x hxT'
      have h2 : f (A * (m + 1)) (B * m) ≤ (Finset.range (A * 3 ^ (K + 1) + 1)).sup
          (fun m => f (A * (m + 1)) (B * m)) :=
        Finset.le_sup (f := fun m => f (A * (m + 1)) (B * m)) (Finset.mem_range.mpr (by omega))
      omega

theorem OMAfin_main (c U K : ℕ) (hc : 0 < c) (hU : 0 < U) :
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ K ∧ (∀ p ∈ S, 0 < p) ∧
      ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)}.Finite := by
  obtain ⟨M, hM⟩ := OMAfin_G (K + 1) U (2 * c)
  apply Set.Finite.subset (Finset.range (M + 1)).finite_toSet
  rintro a ⟨S, hS, hpos, heq⟩
  have e1 : (S.val.map (fun x => x + 1)).prod = ∏ p ∈ S, (1 + p) := by
    rw [Finset.prod_eq_multiset_prod]
    congr 1
    exact Multiset.map_congr rfl (fun x _ => add_comm x 1)
  have e2 : S.val.prod = ∏ p ∈ S, p := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
  have h := hM ((2 ^ a) ::ₘ S.val)
    (by rw [Multiset.card_cons]; exact Nat.succ_le_succ hS)
    (by
      intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact pow_pos (by norm_num) a
      · exact hpos x hx)
    hU
    (by
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, e1, e2]
      calc U * ((2 ^ a + 1) * ∏ p ∈ S, (1 + p))
          = ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) := by ring
        _ = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := heq
        _ = 2 * c * (2 ^ a * ∏ p ∈ S, p) := by ring)
    (2 ^ a) (Multiset.mem_cons_self _ _)
  have h2 : a < 2 ^ a := Nat.lt_two_pow_self
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R3.H2 := by
  intro c U K hc hU
  exact OMAfin_main c U K hc hU
