import OMAStatements.S_oeis_a323557

namespace OMA.S_oeis_a323557_Proof

open PowerSeries

private def invOnePlusMod2 (m : ℕ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun i => if m ∣ i then 1 else 0

private lemma map_invOnePlus (m : ℕ) :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (OMA.S_oeis_a323557.invOnePlus m) =
      invOnePlusMod2 m := by
  ext i
  simp only [PowerSeries.coeff_map, OMA.S_oeis_a323557.invOnePlus, invOnePlusMod2,
    PowerSeries.coeff_mk]
  split_ifs
  · have hneg : (-1 : ZMod 2) = 1 := by decide
    simp [hneg]
  · simp

private lemma sum_choose_add (d q : ℕ) :
    ∑ a ∈ Finset.range (q + 1), (a + d).choose d = (q + d + 1).choose (d + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : q + 1 + d + 1 = (q + d + 1) + 1 := by omega
    have h2 : q + 1 + d = q + d + 1 := by omega
    rw [Finset.sum_range_succ, ih, h1, h2]
    rw [Nat.choose_succ_succ (q + d + 1) d]
    ring

private lemma coeff_invOnePlusMod2_pow (m : ℕ) (hm : 0 < m) (d t : ℕ) :
    PowerSeries.coeff t (invOnePlusMod2 m ^ (d + 1)) =
      if m ∣ t then (((t / m + d).choose d : ℕ) : ZMod 2) else 0 := by
  induction d generalizing t with
  | zero =>
    simp [invOnePlusMod2]
  | succ d ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    simp_rw [ih, invOnePlusMod2, PowerSeries.coeff_mk]
    by_cases ht : m ∣ t
    · rw [if_pos ht]
      obtain ⟨q, rfl⟩ := ht
      rw [Nat.mul_div_right q hm]
      have hsum :
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m * q),
              (if m ∣ p.1 then (((p.1 / m + d).choose d : ℕ) : ZMod 2) else 0) *
                (if m ∣ p.2 then (1 : ZMod 2) else 0) =
            ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (m * q)).filter (fun p => m ∣ p.1),
              (((p.1 / m + d).choose d : ℕ) : ZMod 2) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        by_cases h1 : m ∣ p.1
        · have h2 : m ∣ p.2 := by
            obtain ⟨a, ha⟩ := h1
            refine ⟨q - a, ?_⟩
            have haq : a ≤ q := by nlinarith
            zify [haq] at hp ⊢
            linarith
          simp [h1, h2]
        · simp [h1]
      rw [hsum]
      have hbij :
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (m * q)).filter (fun p => m ∣ p.1),
              (((p.1 / m + d).choose d : ℕ) : ZMod 2) =
            ∑ a ∈ Finset.range (q + 1), (((a + d).choose d : ℕ) : ZMod 2) := by
        refine Finset.sum_nbij' (fun p => p.1 / m) (fun a => (m * a, m * (q - a)))
          ?_ ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
            Finset.mem_range] at hp ⊢
          have hle : p.1 / m ≤ q := by
            rw [Nat.div_le_iff_le_mul_add_pred hm]
            omega
          omega
        · intro a ha
          simp only [Finset.mem_range, Finset.mem_filter,
            Finset.HasAntidiagonal.mem_antidiagonal] at ha ⊢
          refine ⟨?_, dvd_mul_right m a⟩
          have haq : a ≤ q := by omega
          zify [haq]
          ring
        · intro p hp
          simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
          rcases hp with ⟨hadd, ⟨a, ha⟩⟩
          have hdiv : p.1 / m = a := by rw [ha, Nat.mul_div_right a hm]
          rw [hdiv]
          ext
          · exact ha.symm
          · dsimp only
            have haq : a ≤ q := by nlinarith
            zify [haq] at hadd ⊢
            linarith
        · intro a ha
          exact Nat.mul_div_right a hm
        · intro p hp
          rfl
      rw [hbij, ← Nat.cast_sum, sum_choose_add]
      have heq : q + d + 1 = q + (d + 1) := by omega
      rw [heq]
    · rw [if_neg ht]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_cases h1 : m ∣ p.1
      · have h2 : ¬ m ∣ p.2 := fun h2 => ht (hp ▸ dvd_add h1 h2)
        simp [h1, h2]
      · simp [h1]

private lemma coeff_X_pow_mul_mod2 (s k : ℕ) (P : PowerSeries (ZMod 2)) :
    PowerSeries.coeff k (X ^ s * P) = if s ≤ k then PowerSeries.coeff (k - s) P else 0 := by
  rw [PowerSeries.coeff_mul]
  simp_rw [PowerSeries.coeff_X_pow]
  by_cases hsk : s ≤ k
  · rw [if_pos hsk]
    rw [Finset.sum_eq_single (s, k - s)]
    · simp
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hne1 : p.1 ≠ s := by
        intro h
        apply hne
        ext
        · exact h
        · omega
      simp [hne1]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
  · rw [if_neg hsk]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hne1 : p.1 ≠ s := by omega
    simp [hne1]

private lemma choose_mul_choose_eq (j r m : ℕ) :
    (j + r).choose j * (m + (j + r)).choose (j + r) =
      (j + r + m).choose j * (r + m).choose r := by
  simpa only [Nat.add_sub_cancel_left,
    show m + (j + r) = j + r + m by omega,
    show j + r + m - j = r + m by omega, mul_comm] using
      (Nat.choose_mul (n := m + (j + r)) (k := j + r) (s := j) (by omega))

lemma choose_two_mul_even (r : ℕ) (hr : 0 < r) :
    Even ((2 * r).choose r) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  have h1 : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
  rw [h1, Nat.choose_succ_succ]
  have h2 : (2 * s + 1).choose (s + 1) = (2 * s + 1).choose s := by
    have hsub : 2 * s + 1 - s = s + 1 := by omega
    rw [← hsub, Nat.choose_symm (by omega)]
  rw [h2]
  exact ⟨(2 * s + 1).choose s, rfl⟩

def tripleSet (k : ℕ) : Finset ((ℕ × ℕ) × ℕ) :=
  ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)) ×ˢ Finset.range (k + 1)).filter
    fun x => (x.1.1 + x.1.2) * (x.1.1 + 1) + (x.1.1 + x.1.2 + 1) * x.2 = k

def termMod2 (x : (ℕ × ℕ) × ℕ) : ZMod 2 :=
  (((x.1.1 + x.1.2 + x.2).choose x.1.1 * (x.1.2 + x.2).choose x.1.2 : ℕ) : ZMod 2)

lemma a_cast_zmod2 (k : ℕ) :
    ((OMA.S_oeis_a323557.a k : ℤ) : ZMod 2) = ∑ x ∈ tripleSet k, termMod2 x := by
  unfold OMA.S_oeis_a323557.a
  have hmap :
      ((PowerSeries.coeff k
        (∑ n ∈ Finset.range (k + 1),
          X ^ n * (1 + X ^ n) ^ n * OMA.S_oeis_a323557.invOnePlus (n + 1) ^ (n + 1)) : ℤ) :
          ZMod 2) =
      PowerSeries.coeff k
        (∑ n ∈ Finset.range (k + 1),
          X ^ n * (1 + X ^ n) ^ n * invOnePlusMod2 (n + 1) ^ (n + 1)) := by
    change (Int.castRingHom (ZMod 2)) (PowerSeries.coeff k _) = _
    rw [← PowerSeries.coeff_map (Int.castRingHom (ZMod 2))]
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [map_invOnePlus]
  rw [hmap, map_sum]
  have hterm : ∀ n ∈ Finset.range (k + 1),
      PowerSeries.coeff k (X ^ n * (1 + X ^ n) ^ n * invOnePlusMod2 (n + 1) ^ (n + 1)) =
        ∑ j ∈ Finset.range (n + 1),
          if n * (j + 1) ≤ k ∧ (n + 1) ∣ (k - n * (j + 1)) then
            (((n.choose j * ((k - n * (j + 1)) / (n + 1) + n).choose n : ℕ)) : ZMod 2)
          else 0 := by
    intro n _
    have hexp :
        X ^ n * (1 + X ^ n) ^ n * invOnePlusMod2 (n + 1) ^ (n + 1) =
          ∑ j ∈ Finset.range (n + 1),
            PowerSeries.C ((n.choose j : ℕ) : ZMod 2) *
              (X ^ (n * (j + 1)) * invOnePlusMod2 (n + 1) ^ (n + 1)) := by
      rw [add_comm (1 : PowerSeries (ZMod 2)) (X ^ n), add_pow]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [one_pow, mul_one, ← pow_mul]
      have hC : ((n.choose j : ℕ) : PowerSeries (ZMod 2)) =
          PowerSeries.C ((n.choose j : ℕ) : ZMod 2) := by
        simp
      have hpow : (X : PowerSeries (ZMod 2)) ^ n * X ^ (n * j) = X ^ (n * (j + 1)) := by
        rw [← pow_add]
        congr 1
        ring
      rw [hC]
      calc
        X ^ n * (X ^ (n * j) * PowerSeries.C ((n.choose j : ℕ) : ZMod 2)) *
            invOnePlusMod2 (n + 1) ^ (n + 1)
          = PowerSeries.C ((n.choose j : ℕ) : ZMod 2) *
            ((X ^ n * X ^ (n * j)) * invOnePlusMod2 (n + 1) ^ (n + 1)) := by ring
        _ = PowerSeries.C ((n.choose j : ℕ) : ZMod 2) *
            (X ^ (n * (j + 1)) * invOnePlusMod2 (n + 1) ^ (n + 1)) := by rw [hpow]
    rw [hexp, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PowerSeries.coeff_C_mul, coeff_X_pow_mul_mod2]
    by_cases hle : n * (j + 1) ≤ k
    · rw [if_pos hle, coeff_invOnePlusMod2_pow (n + 1) (Nat.succ_pos n)]
      by_cases hdvd : (n + 1) ∣ (k - n * (j + 1))
      · rw [if_pos hdvd, if_pos ⟨hle, hdvd⟩]
        push_cast
        rfl
      · rw [if_neg hdvd, mul_zero, if_neg (fun h => hdvd h.2)]
    · rw [if_neg hle, mul_zero, if_neg (fun h => hle h.1)]
  rw [Finset.sum_congr rfl hterm]
  have hsig :
      (∑ x ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (x + 1),
        if x * (j + 1) ≤ k ∧ x + 1 ∣ k - x * (j + 1) then
          (((x.choose j * ((k - x * (j + 1)) / (x + 1) + x).choose x : ℕ)) : ZMod 2)
        else 0) =
      ∑ p ∈ ((Finset.range (k + 1)).sigma fun n => Finset.range (n + 1)).filter
        (fun p => p.1 * (p.2 + 1) ≤ k ∧ p.1 + 1 ∣ k - p.1 * (p.2 + 1)),
        (((p.1.choose p.2 * ((k - p.1 * (p.2 + 1)) / (p.1 + 1) + p.1).choose p.1 : ℕ)) : ZMod 2) := by
    rw [Finset.sum_filter, Finset.sum_sigma]
  rw [hsig]
  refine Finset.sum_nbij'
    (fun p : Σ _ : ℕ, ℕ => ((p.2, p.1 - p.2), (k - p.1 * (p.2 + 1)) / (p.1 + 1)))
    (fun x : (ℕ × ℕ) × ℕ => ⟨x.1.1 + x.1.2, x.1.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, tripleSet,
      Finset.mem_product] at hp ⊢
    rcases hp with ⟨⟨h1, h2⟩, hle, hdvd⟩
    have hjn : p.2 ≤ p.1 := by omega
    have hadd : p.2 + (p.1 - p.2) = p.1 := by omega
    refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · have hdiv : (k - p.1 * (p.2 + 1)) / (p.1 + 1) ≤ k :=
        le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
      omega
    · rw [hadd, Nat.mul_div_cancel' hdvd]
      omega
  · intro x hx
    simp only [tripleSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_sigma] at hx ⊢
    rcases hx with ⟨⟨⟨_, _⟩, _⟩, heq⟩
    have hle1 : (x.1.1 + x.1.2) * (x.1.1 + 1) ≤ k := by omega
    have hle2 : x.1.1 + x.1.2 ≤ (x.1.1 + x.1.2) * (x.1.1 + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    refine ⟨⟨by omega, by omega⟩, hle1, ?_⟩
    refine ⟨x.2, ?_⟩
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hp
    rcases hp with ⟨⟨_, h2⟩, _, _⟩
    ext
    · dsimp only
      omega
    · rfl
  · intro x hx
    simp only [tripleSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    rcases hx with ⟨_, heq⟩
    have hsub : k - (x.1.1 + x.1.2) * (x.1.1 + 1) = (x.1.1 + x.1.2 + 1) * x.2 := by omega
    ext
    · rfl
    · dsimp only
      omega
    · dsimp only
      rw [hsub, Nat.mul_div_right _ (Nat.succ_pos _)]
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hp
    rcases hp with ⟨⟨_, h2⟩, _, _⟩
    have hadd : p.2 + (p.1 - p.2) = p.1 := by omega
    unfold termMod2
    dsimp only
    rw [← choose_mul_choose_eq p.2 (p.1 - p.2) ((k - p.1 * (p.2 + 1)) / (p.1 + 1)), hadd]

end OMA.S_oeis_a323557_Proof

open OMA.S_oeis_a323557_Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a323557.main := by
  intro k hodd
  by_contra hno
  have hcast_ne : ((OMA.S_oeis_a323557.a k : ℤ) : ZMod 2) ≠ 0 := by
    rcases hodd with ⟨t, ht⟩
    rw [ht]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  apply hcast_ne
  rw [a_cast_zmod2]
  let S := tripleSet k
  let Slt := S.filter fun x => x.1.2 < x.2
  let Sgt := S.filter fun x => x.2 < x.1.2
  let Seq := S.filter fun x => x.1.2 = x.2
  have hpart : ∑ x ∈ S, termMod2 x =
      (∑ x ∈ Slt, termMod2 x + ∑ x ∈ Sgt, termMod2 x) + ∑ x ∈ Seq, termMod2 x := by
    have hunion1 : S = (Slt ∪ Sgt) ∪ Seq := by
      ext x
      simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        rcases lt_trichotomy x.1.2 x.2 with h | h | h
        · exact Or.inl (Or.inl ⟨hx, h⟩)
        · exact Or.inr ⟨hx, h⟩
        · exact Or.inl (Or.inr ⟨hx, h⟩)
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    have hdisj1 : Disjoint Slt Sgt := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Slt, Sgt, Finset.mem_filter] at hx1 hx2
      omega
    have hdisj2 : Disjoint (Slt ∪ Sgt) Seq := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter] at hx1 hx2
      omega
    conv_lhs => rw [hunion1]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  rw [hpart]
  have hpair : ∑ x ∈ Slt, termMod2 x = ∑ x ∈ Sgt, termMod2 x := by
    refine Finset.sum_nbij'
      (fun x : (ℕ × ℕ) × ℕ => ((x.1.1, x.2), x.1.2))
      (fun x : (ℕ × ℕ) × ℕ => ((x.1.1, x.2), x.1.2))
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Slt, Sgt, S, tripleSet, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hx ⊢
      rcases hx with ⟨⟨⟨⟨h1, h2⟩, h3⟩, heq⟩, hlt⟩
      refine ⟨⟨⟨⟨h1, h3⟩, h2⟩, ?_⟩, hlt⟩
      linarith
    · intro x hx
      simp only [Slt, Sgt, S, tripleSet, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hx ⊢
      rcases hx with ⟨⟨⟨⟨h1, h2⟩, h3⟩, heq⟩, hlt⟩
      refine ⟨⟨⟨⟨h1, h3⟩, h2⟩, ?_⟩, hlt⟩
      linarith
    · intro x _; rfl
    · intro x _; rfl
    · intro x _
      unfold termMod2
      dsimp only
      have h1 : x.1.1 + x.1.2 + x.2 = x.1.1 + x.2 + x.1.2 := by omega
      have h2 : (x.1.2 + x.2).choose x.1.2 = (x.2 + x.1.2).choose x.2 := by
        rw [add_comm x.1.2 x.2, ← Nat.choose_symm (Nat.le_add_right x.2 x.1.2)]
        congr 1
        omega
      rw [h1, h2]
  have hdiag : ∑ x ∈ Seq, termMod2 x = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Seq, S, tripleSet, Finset.mem_filter] at hx
    rcases hx with ⟨⟨_, heq⟩, hrm⟩
    have hrpos : 0 < x.1.2 := by
      by_contra h0
      have hr0 : x.1.2 = 0 := by omega
      have hm0 : x.2 = 0 := by omega
      apply hno
      refine ⟨x.1.1, ?_⟩
      rw [hr0, hm0] at heq
      linarith
    unfold termMod2
    rw [← hrm, show x.1.2 + x.1.2 = 2 * x.1.2 by omega]
    rcases choose_two_mul_even x.1.2 hrpos with ⟨c, hc⟩
    rw [hc, show c + c = 2 * c by omega]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  rw [hpair, hdiag, add_zero]
  exact CharTwo.add_self_eq_zero _
