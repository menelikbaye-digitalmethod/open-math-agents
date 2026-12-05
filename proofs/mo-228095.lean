import OMAStatements.S_mo_228095

namespace OMA.P228095

private lemma inv_succ_le_log_diff (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hdiv : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / k := div_pos hk1 hk0
  have h := Real.one_sub_inv_le_log_of_pos hdiv
  rw [Real.log_div hk1.ne' hk0.ne'] at h
  have heq : (1 : ℝ) - (((k + 1 : ℕ) : ℝ) / k)⁻¹ = 1 / ((k + 1 : ℕ) : ℝ) := by
    push_cast
    field_simp
    ring
  linarith

private lemma sum_inv_Icc_le_log_diff (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc (a + 1) b, (1 : ℝ) / k ≤ Real.log b - Real.log a := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le hab with h | hlt
    · have hemp : Finset.Icc (a + 1) (b + 1) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty, h, sub_self]
    · have hab' : a ≤ b := by omega
      have hsucc : a + 1 ≤ b + 1 := by omega
      rw [Finset.sum_Icc_succ_top hsucc]
      have h1 := ih hab'
      have h2 := inv_succ_le_log_diff b (by omega)
      linarith

private lemma sum_inv_Icc_one_le (α : ℕ) (hα : 1 ≤ α) :
    ∑ k ∈ Finset.Icc 1 α, (1 : ℝ) / k ≤ 1 + Real.log α := by
  have hsplit : Finset.Icc 1 α = insert 1 (Finset.Icc 2 α) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h := sum_inv_Icc_le_log_diff 1 α (by omega) hα
  simp only [Nat.cast_one, Real.log_one, sub_zero, div_one] at h ⊢
  linarith

private lemma sum_Icc_succ_eq (α : ℕ) :
    ∑ t ∈ Finset.Icc (α + 1) (2 * α), (t : ℝ) = (3 * (α : ℝ) ^ 2 + α) / 2 := by
  have himg : Finset.Icc (α + 1) (2 * α) = (Finset.range α).image (fun k => α + 1 + k) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨t - (α + 1), by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [himg, Finset.sum_image (fun x _ y _ h => Nat.add_left_cancel h)]
  have hsum : ∑ k ∈ Finset.range α, ((α + 1 + k : ℕ) : ℝ) =
      ∑ k ∈ Finset.range α, ((α + 1 : ℝ) + (k : ℝ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hid : ∑ k ∈ Finset.range α, (k : ℝ) = (α : ℝ) * ((α : ℝ) - 1) / 2 := by
    have hnat := Finset.sum_range_id α
    have hcast : (∑ k ∈ Finset.range α, (k : ℝ)) = ((∑ k ∈ Finset.range α, k : ℕ) : ℝ) := by
      push_cast; rfl
    rw [hcast, hnat]
    rcases α with _ | a
    · simp
    · rw [show a + 1 - 1 = a by omega]
      have hev : 2 * ((a + 1) * a / 2) = (a + 1) * a := by
        obtain ⟨m, hm⟩ := Nat.even_mul_pred_self (a + 1)
        simp only [Nat.add_sub_cancel] at hm
        rw [hm]
        omega
      have hdiv : (((a + 1) * a / 2 : ℕ) : ℝ) = ((a + 1 : ℕ) : ℝ) * a / 2 := by
        have h1 : (2 : ℝ) * (((a + 1) * a / 2 : ℕ) : ℝ) = ((a + 1 : ℕ) : ℝ) * a := by
          exact_mod_cast hev
        linarith
      rw [hdiv]
      push_cast
      ring
  rw [hid]
  ring

private lemma card_Icc_two_mul_div_le (M t : ℕ) (ht : 0 < t) :
    (((Finset.Icc (M / t + 1) ((2 * M) / t)).card : ℕ) : ℝ) ≤ (M : ℝ) / t + 1 / 2 := by
  rw [Nat.card_Icc]
  have hle : M / t ≤ (2 * M) / t := Nat.div_le_div_right (by omega)
  have hsub : (2 * M) / t + 1 - (M / t + 1) = (2 * M) / t - M / t := by omega
  rw [hsub]
  set q := M / t
  set r := M % t
  have hM : M = t * q + r := (Nat.div_add_mod M t).symm
  have hr : r < t := Nat.mod_lt M ht
  have htpos : (0 : ℝ) < t := by positivity
  by_cases h2r : 2 * r < t
  · have h2M : 2 * M = t * (2 * q) + 2 * r := by
      have hmul : t * (2 * q) = 2 * (t * q) := by ring
      omega
    have hdiv2 : (2 * M) / t = 2 * q := by
      rw [h2M, Nat.mul_add_div ht, Nat.div_eq_of_lt h2r, add_zero]
    have hdiff : (2 * M) / t - M / t = q := by omega
    rw [hdiff]
    have hqle : (q : ℝ) ≤ (M : ℝ) / t := by
      rw [le_div_iff₀ htpos]
      exact_mod_cast (show q * t ≤ M by nlinarith)
    linarith
  · have h2rge : t ≤ 2 * r := by omega
    have h2rlt : 2 * r - t < t := by omega
    have h2M : 2 * M = t * (2 * q + 1) + (2 * r - t) := by
      have hmul : t * (2 * q + 1) = 2 * (t * q) + t := by ring
      omega
    have hdiv2 : (2 * M) / t = 2 * q + 1 := by
      rw [h2M, Nat.mul_add_div ht, Nat.div_eq_of_lt h2rlt, add_zero]
    have hdiff : (2 * M) / t - M / t = q + 1 := by omega
    rw [hdiff]
    have hle2 : t * (2 * q + 1) ≤ 2 * M := by omega
    have hleR : (t : ℝ) * (2 * q + 1) ≤ 2 * (M : ℝ) := by exact_mod_cast hle2
    have hqhalf : (q : ℝ) + 1 / 2 ≤ (M : ℝ) / t := by
      rw [le_div_iff₀ htpos]
      linarith
    push_cast
    linarith

private lemma card_Icc_le_real_diff (lo hi : ℕ) (A B : ℝ)
    (hlo : A ≤ lo) (hhi : (hi : ℝ) ≤ B) (hAB : A ≤ B) :
    ((Finset.Icc lo hi).card : ℝ) ≤ B - A + 1 := by
  rw [Nat.card_Icc]
  by_cases h : hi < lo
  · have hz : hi + 1 - lo = 0 := by omega
    rw [hz, Nat.cast_zero]
    linarith
  · have hle : lo ≤ hi := by omega
    have hsub : ((hi + 1 - lo : ℕ) : ℝ) = (hi : ℝ) + 1 - lo := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [hsub]
    linarith

private def yBound (α β t : ℕ) : Finset ℕ :=
  if t ≤ α then
    Finset.Icc ((β * (α + t)) / t + 1) ((2 * β * (α + t)) / t)
  else if β = 1 then
    {3}
  else
    Finset.Icc ((β * (α + t) + α - 1) / α) ((2 * β * (α + t)) / t)

private lemma yBound_sum_le (α β : ℕ) (hα : 0 < α) (hβ : 0 < β) :
    ((∑ t ∈ Finset.Icc 1 (2 * α), (yBound α β t).card : ℕ) : ℝ) ≤
      (α : ℝ) * β * (3 + Real.log (2 * α)) := by
  have hsplit : Finset.Icc 1 (2 * α) = Finset.Icc 1 α ∪ Finset.Icc (α + 1) (2 * α) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 α) (Finset.Icc (α + 1) (2 * α)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    simp only [Finset.mem_Icc] at ht1 ht2
    omega
  push_cast
  rw [hsplit, Finset.sum_union hdisj]
  have hleft :
      ∑ t ∈ Finset.Icc 1 α, ((yBound α β t).card : ℝ) ≤
        (α : ℝ) * β * (1 + Real.log α) + α * β + α / 2 := by
    have hterm : ∀ t ∈ Finset.Icc 1 α,
        ((yBound α β t).card : ℝ) ≤ (α : ℝ) * β / t + β + 1 / 2 := by
      intro t ht
      simp only [Finset.mem_Icc] at ht
      have htpos : 0 < t := by omega
      have hle : t ≤ α := ht.2
      simp only [yBound, hle, ↓reduceIte]
      have hc := card_Icc_two_mul_div_le (β * (α + t)) t htpos
      have hmul : 2 * (β * (α + t)) = 2 * β * (α + t) := by ring
      rw [hmul] at hc
      have heq : ((β * (α + t) : ℕ) : ℝ) / t + 1 / 2 = (α : ℝ) * β / t + β + 1 / 2 := by
        have htR : (t : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp
      linarith
    calc
      ∑ t ∈ Finset.Icc 1 α, ((yBound α β t).card : ℝ)
        ≤ ∑ t ∈ Finset.Icc 1 α, ((α : ℝ) * β / t + β + 1 / 2) := Finset.sum_le_sum hterm
      _ = ∑ t ∈ Finset.Icc 1 α, ((α : ℝ) * β * ((1 : ℝ) / t)) +
            ∑ _t ∈ Finset.Icc 1 α, ((β : ℝ) + 1 / 2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => by ring
      _ = (α : ℝ) * β * ∑ t ∈ Finset.Icc 1 α, (1 : ℝ) / t +
            ∑ _t ∈ Finset.Icc 1 α, ((β : ℝ) + 1 / 2) := by
          rw [Finset.mul_sum]
      _ ≤ (α : ℝ) * β * (1 + Real.log α) + α * ((β : ℝ) + 1 / 2) := by
          rw [Finset.sum_const, Nat.card_Icc, show α + 1 - 1 = α by omega, nsmul_eq_mul]
          have hlog := sum_inv_Icc_one_le α hα
          have hαβ : (0 : ℝ) ≤ α * β := by positivity
          nlinarith
      _ = (α : ℝ) * β * (1 + Real.log α) + α * β + α / 2 := by ring
  have hlog2gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlogprod : Real.log (2 * (α : ℝ)) = Real.log 2 + Real.log α := by
    rw [Real.log_mul (by norm_num) (by positivity)]
  by_cases hβ1 : β = 1
  · subst hβ1
    have hright :
        ∑ t ∈ Finset.Icc (α + 1) (2 * α), ((yBound α 1 t).card : ℝ) = α := by
      have hterm : ∀ t ∈ Finset.Icc (α + 1) (2 * α),
          ((yBound α 1 t).card : ℝ) = 1 := by
        intro t ht
        simp only [Finset.mem_Icc] at ht
        have hnot : ¬ t ≤ α := by omega
        simp [yBound, hnot]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
        show 2 * α + 1 - (α + 1) = α by omega, nsmul_eq_mul, mul_one]
    have hαpos : (0 : ℝ) < α := by positivity
    rw [hright]
    simp only [Nat.cast_one, mul_one] at hleft ⊢
    nlinarith
  · have hβge : 2 ≤ β := by omega
    have hright :
        ∑ t ∈ Finset.Icc (α + 1) (2 * α), ((yBound α β t).card : ℝ) ≤
          2 * (α : ℝ) * β * Real.log 2 - (α : ℝ) * β / 2 - β / 2 + α := by
      have hterm : ∀ t ∈ Finset.Icc (α + 1) (2 * α),
          ((yBound α β t).card : ℝ) ≤
            2 * (α : ℝ) * β / t + β - β * (t : ℝ) / α + 1 := by
        intro t ht
        simp only [Finset.mem_Icc] at ht
        have hnot : ¬ t ≤ α := by omega
        simp only [yBound, hnot, hβ1, ↓reduceIte]
        set A : ℝ := (β : ℝ) * ((α : ℝ) + t) / α
        set B : ℝ := 2 * (β : ℝ) * ((α : ℝ) + t) / t
        have hαpos : (0 : ℝ) < α := by positivity
        have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
        have hlo : A ≤ ((β * (α + t) + α - 1) / α : ℕ) := by
          rw [div_le_iff₀ hαpos]
          have hdiv : β * (α + t) ≤ α * ((β * (α + t) + α - 1) / α) := by
            set M := β * (α + t) + α - 1
            have hrem : M % α < α := Nat.mod_lt M hα
            have hdivmod : M = α * (M / α) + M % α := (Nat.div_add_mod M α).symm
            omega
          have hdivR : (β : ℝ) * ((α : ℝ) + t) ≤ α * (((β * (α + t) + α - 1) / α : ℕ) : ℝ) := by
            exact_mod_cast hdiv
          linarith
        have hhi : (((2 * β * (α + t)) / t : ℕ) : ℝ) ≤ B := by
          rw [le_div_iff₀ htpos]
          have hdiv : ((2 * β * (α + t)) / t) * t ≤ 2 * β * (α + t) := Nat.div_mul_le_self _ _
          have hdivR : (((2 * β * (α + t)) / t : ℕ) : ℝ) * t ≤ 2 * (β : ℝ) * ((α : ℝ) + t) := by
            exact_mod_cast hdiv
          linarith
        have hAB : A ≤ B := by
          have h2t : (t : ℝ) ≤ 2 * α := by exact_mod_cast ht.2
          have hmul : (β : ℝ) * ((α : ℝ) + t) * t ≤ 2 * (β : ℝ) * ((α : ℝ) + t) * α := by
            have hnn : 0 ≤ (β : ℝ) * ((α : ℝ) + t) := by positivity
            nlinarith
          dsimp [A, B]
          rw [div_le_div_iff₀ hαpos htpos]
          linarith
        have hc := card_Icc_le_real_diff ((β * (α + t) + α - 1) / α) ((2 * β * (α + t)) / t) A B
          hlo hhi hAB
        have heq : B - A + 1 = 2 * (α : ℝ) * β / t + β - β * (t : ℝ) / α + 1 := by
          dsimp [A, B]
          have hαne : (α : ℝ) ≠ 0 := hαpos.ne'
          have htne : (t : ℝ) ≠ 0 := htpos.ne'
          field_simp
          ring
        linarith
      calc
        ∑ t ∈ Finset.Icc (α + 1) (2 * α), ((yBound α β t).card : ℝ)
          ≤ ∑ t ∈ Finset.Icc (α + 1) (2 * α),
              (2 * (α : ℝ) * β / t + (β : ℝ) - β * (t : ℝ) / α + 1) :=
            Finset.sum_le_sum hterm
        _ = 2 * (α : ℝ) * β * ∑ t ∈ Finset.Icc (α + 1) (2 * α), (1 : ℝ) / t +
              (α : ℝ) * ((β : ℝ) + 1) -
              ((β : ℝ) / α) * ∑ t ∈ Finset.Icc (α + 1) (2 * α), (t : ℝ) := by
            have hrew : ∀ t ∈ Finset.Icc (α + 1) (2 * α),
                2 * (α : ℝ) * β / t + (β : ℝ) - β * (t : ℝ) / α + 1 =
                  2 * (α : ℝ) * β * ((1 : ℝ) / t) + ((β : ℝ) + 1) - ((β : ℝ) / α) * (t : ℝ) := by
              intro t _; ring
            rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
              show 2 * α + 1 - (α + 1) = α by omega, nsmul_eq_mul]
        _ ≤ 2 * (α : ℝ) * β * Real.log 2 + (α : ℝ) * ((β : ℝ) + 1) -
              ((β : ℝ) / α) * ((3 * (α : ℝ) ^ 2 + α) / 2) := by
            rw [sum_Icc_succ_eq]
            have hinv := sum_inv_Icc_le_log_diff α (2 * α) hα (by omega)
            have hlogeq : Real.log ((2 * α : ℕ) : ℝ) - Real.log α = Real.log 2 := by
              have hαpos : (0 : ℝ) < α := by positivity
              push_cast
              rw [Real.log_mul (by norm_num) hαpos.ne']
              ring
            rw [hlogeq] at hinv
            have hαβ : (0 : ℝ) ≤ 2 * (α : ℝ) * β := by positivity
            nlinarith
        _ = 2 * (α : ℝ) * β * Real.log 2 - (α : ℝ) * β / 2 - β / 2 + α := by
            have hαne : (α : ℝ) ≠ 0 := by positivity
            field_simp
            ring
    have hαpos : (0 : ℝ) < α := by positivity
    have hβR : (2 : ℝ) ≤ β := by exact_mod_cast hβge
    have hαβpos : (0 : ℝ) ≤ α * β := by positivity
    have h32 : (3 / 2 : ℝ) * α ≤ (3 / 4 : ℝ) * α * β := by nlinarith
    have hneg : -(β : ℝ) / 2 ≤ 0 := by linarith
    have hlogbound :
        (α : ℝ) * β * (Real.log α + 2 * Real.log 2 + 3 / 2) + (3 / 4 : ℝ) * α * β ≤
          (α : ℝ) * β * (3 + Real.log (2 * α)) := by
      rw [hlogprod]
      nlinarith
    linarith

private lemma sector_finite_and_bound (α β γ : ℕ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    let S : Set (ℕ × ℕ × ℕ) :=
      {x | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧
        (α : ℝ) / x.1 + (β : ℝ) / x.2.1 + (γ : ℝ) / x.2.2 = 1 ∧
        (β : ℝ) / x.2.1 ≤ (α : ℝ) / x.1 ∧ (γ : ℝ) / x.2.2 ≤ (β : ℝ) / x.2.1}
    S.Finite ∧ (S.ncard : ℝ) ≤ (α : ℝ) * β * (3 + Real.log (2 * α)) := by
  intro S
  let box : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 (2 * α)).sigma (yBound α β)
  let φ : (ℕ × ℕ × ℕ) → (Σ _ : ℕ, ℕ) := fun x => ⟨x.1 - α, x.2.1⟩
  have hmaps : Set.MapsTo φ S (box : Set (Σ _ : ℕ, ℕ)) := by
    intro ⟨x, y, z⟩ ⟨hx0, hy0, hz0, heq, hxy, hyz⟩
    have hxpos : (0 : ℝ) < x := by positivity
    have hypos : (0 : ℝ) < y := by positivity
    have hzpos : (0 : ℝ) < z := by positivity
    have hαpos : (0 : ℝ) < α := by positivity
    have hβpos : (0 : ℝ) < β := by positivity
    have hγpos : (0 : ℝ) < γ := by positivity
    have haxlt : (α : ℝ) / x < 1 := by
      have h1 : 0 < (β : ℝ) / y := div_pos hβpos hypos
      have h2 : 0 < (γ : ℝ) / z := div_pos hγpos hzpos
      linarith
    have hαlt : α < x := by
      exact_mod_cast (div_lt_one hxpos).mp haxlt
    have hxle : x ≤ 3 * α := by
      have h3 : (1 : ℝ) ≤ 3 * ((α : ℝ) / x) := by linarith
      have hmul : (x : ℝ) ≤ 3 * α := by
        rw [← one_mul (x : ℝ)]
        calc
          1 * (x : ℝ) ≤ 3 * ((α : ℝ) / x) * x := by nlinarith
          _ = 3 * α := by field_simp
      exact_mod_cast hmul
    set t := x - α
    have ht1 : 1 ≤ t := by omega
    have ht2 : t ≤ 2 * α := by omega
    have hxt : x = α + t := by omega
    have htz : (β : ℝ) / y + (γ : ℝ) / z = (t : ℝ) / x := by
      have hxtR : (x : ℝ) = (α : ℝ) + t := by exact_mod_cast hxt
      have hxne : (x : ℝ) ≠ 0 := hxpos.ne'
      calc
        (β : ℝ) / y + (γ : ℝ) / z = 1 - (α : ℝ) / x := by linarith
        _ = (t : ℝ) / x := by rw [hxtR]; field_simp; ring
    have htpos : 0 < t := by omega
    have htRpos : (0 : ℝ) < t := by positivity
    have hupper : y ≤ (2 * β * (α + t)) / t := by
      have h2 : (t : ℝ) / x ≤ 2 * ((β : ℝ) / y) := by linarith
      have hmul : (t : ℝ) * y ≤ 2 * (β : ℝ) * x := by
        calc
          (t : ℝ) * y = ((t : ℝ) / x) * x * y := by field_simp
          _ ≤ (2 * ((β : ℝ) / y)) * x * y :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hxpos.le) hypos.le
          _ = 2 * (β : ℝ) * x := by field_simp
      have hmulN : t * y ≤ 2 * β * (α + t) := by
        rw [← hxt]
        exact_mod_cast hmul
      exact (Nat.le_div_iff_mul_le htpos).mpr (by linarith)
    have hβx_lt : β * (α + t) < t * y := by
      have hlt : (β : ℝ) / y < (t : ℝ) / x := by
        have hpos : 0 < (γ : ℝ) / z := div_pos hγpos hzpos
        linarith
      rw [div_lt_div_iff₀ hypos hxpos] at hlt
      rw [← hxt]
      exact_mod_cast hlt
    have hβx_le : β * (α + t) ≤ α * y := by
      have hmul : (β : ℝ) * x ≤ (α : ℝ) * y := by
        rw [div_le_div_iff₀ hypos hxpos] at hxy
        linarith
      rw [← hxt]
      exact_mod_cast hmul
    have hyin : y ∈ yBound α β t := by
      by_cases htle : t ≤ α
      · simp only [yBound, htle, ↓reduceIte, Finset.mem_Icc]
        refine ⟨?_, hupper⟩
        exact Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul htpos).mpr (by linarith))
      · have htgt : α < t := by omega
        by_cases hβ1 : β = 1
        · subst hβ1
          simp only [yBound, htle, ↓reduceIte, Finset.mem_singleton]
          have h1 : 2 * α < α * y := by nlinarith
          have h2 : 2 < y := by nlinarith
          have hy_mul : y * t ≤ 2 * 1 * (α + t) :=
            le_trans (Nat.mul_le_mul_right t hupper) (Nat.div_mul_le_self _ _)
          have h3 : t * y < 4 * t := by
            have hty : t * y ≤ 2 * (α + t) := by rw [Nat.mul_comm]; simpa using hy_mul
            omega
          have h4 : y < 4 := by nlinarith
          omega
        · simp only [yBound, htle, hβ1, ↓reduceIte, Finset.mem_Icc]
          refine ⟨?_, hupper⟩
          have hmul : α * (y + 1) = α * y + α := by ring
          have hlt : β * (α + t) + α - 1 < α * (y + 1) := by omega
          have hdiv : (β * (α + t) + α - 1) / α < y + 1 :=
            (Nat.div_lt_iff_lt_mul hα).mpr (by linarith)
          omega
    simp only [Finset.mem_coe, box, Finset.mem_sigma, Finset.mem_Icc]
    exact ⟨⟨ht1, ht2⟩, hyin⟩
  have hinj : Set.InjOn φ S := by
    rintro ⟨x₁, y₁, z₁⟩ hx₁ ⟨x₂, y₂, z₂⟩ hx₂ hφ
    simp only [φ, Sigma.mk.inj_iff, heq_eq_eq] at hφ
    rcases hφ with ⟨hxsub, rfl⟩
    rcases hx₁ with ⟨hx1pos, hy1pos, hz1pos, heq1, hxy1, hyz1⟩
    rcases hx₂ with ⟨hx2pos, hy2pos, hz2pos, heq2, _, _⟩
    have hx1posR : (0 : ℝ) < x₁ := by positivity
    have hx2posR : (0 : ℝ) < x₂ := by positivity
    have hy1posR : (0 : ℝ) < y₁ := by positivity
    have hαpos : (0 : ℝ) < α := by positivity
    have hβpos : (0 : ℝ) < β := by positivity
    have hγpos : (0 : ℝ) < γ := by positivity
    have hαlt1 : α < x₁ := by
      have : (α : ℝ) / x₁ < 1 := by
        have h1 : 0 < (β : ℝ) / y₁ := div_pos hβpos hy1posR
        have h2 : 0 < (γ : ℝ) / z₁ := div_pos hγpos (by positivity)
        linarith
      exact_mod_cast (div_lt_one hx1posR).mp this
    have hαlt2 : α < x₂ := by
      have : (α : ℝ) / x₂ < 1 := by
        have h1 : 0 < (β : ℝ) / y₁ := div_pos hβpos hy1posR
        have h2 : 0 < (γ : ℝ) / z₂ := div_pos hγpos (by positivity)
        linarith
      exact_mod_cast (div_lt_one hx2posR).mp this
    have hx12 : x₁ = x₂ := by omega
    subst hx12
    have hzeq : (γ : ℝ) / z₁ = (γ : ℝ) / z₂ := by linarith
    have hzR : (z₁ : ℝ) = (z₂ : ℝ) := by
      have hz1ne : (z₁ : ℝ) ≠ 0 := by positivity
      have hz2ne : (z₂ : ℝ) ≠ 0 := by positivity
      have hγne : (γ : ℝ) ≠ 0 := hγpos.ne'
      field_simp at hzeq
      nlinarith
    have hz12 : z₁ = z₂ := by exact_mod_cast hzR
    subst hz12
    rfl
  have hfin : S.Finite := Set.Finite.of_finite_image (box.finite_toSet.subset hmaps.image_subset) hinj
  have hcard : S.ncard ≤ box.card := by
    have h1 := Set.ncard_le_ncard_of_injOn φ hmaps hinj box.finite_toSet
    simpa [Set.ncard_coe_finset] using h1
  refine ⟨hfin, ?_⟩
  have hleR : (S.ncard : ℝ) ≤ (box.card : ℝ) := by exact_mod_cast hcard
  have hboxcard : box.card = ∑ t ∈ Finset.Icc 1 (2 * α), (yBound α β t).card := by
    simp [box, Finset.card_sigma]
  rw [hboxcard] at hleR
  exact le_trans hleR (yBound_sum_le α β hα hβ)

private lemma perm_piece_bound (a₁ a₂ : ℕ) {α β γ : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hαle : α ≤ a₁) (hαβle : α * β ≤ a₁ * a₂)
    (T : Set (ℕ × ℕ × ℕ)) (f : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ)) (hf : Function.Injective f)
    (hT : Set.MapsTo f T
      {x | 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧
        (α : ℝ) / x.1 + (β : ℝ) / x.2.1 + (γ : ℝ) / x.2.2 = 1 ∧
        (β : ℝ) / x.2.1 ≤ (α : ℝ) / x.1 ∧ (γ : ℝ) / x.2.2 ≤ (β : ℝ) / x.2.1}) :
    T.Finite ∧ (T.ncard : ℝ) ≤ (a₁ : ℝ) * a₂ * (3 + Real.log (2 * a₁)) := by
  have hS := sector_finite_and_bound α β γ hα hβ hγ
  have hfin : T.Finite := Set.Finite.of_finite_image (hS.1.subset hT.image_subset) hf.injOn
  have hle1 : (T.ncard : ℝ) ≤ (α : ℝ) * β * (3 + Real.log (2 * α)) := by
    have hnc : T.ncard ≤ _ := Set.ncard_le_ncard_of_injOn f hT hf.injOn hS.1
    exact le_trans (by exact_mod_cast hnc) hS.2
  have hlog : Real.log (2 * (α : ℝ)) ≤ Real.log (2 * (a₁ : ℝ)) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast (by omega : 2 * α ≤ 2 * a₁)
  have hposlog : 0 < 3 + Real.log (2 * (α : ℝ)) := by
    have h1 : (1 : ℝ) < 2 * α := by exact_mod_cast (by omega : 1 < 2 * α)
    have h2 : 0 < Real.log (2 * (α : ℝ)) := Real.log_pos h1
    linarith
  have hαβR : (α : ℝ) * β ≤ (a₁ : ℝ) * a₂ := by exact_mod_cast hαβle
  have hle2 : (α : ℝ) * β * (3 + Real.log (2 * α)) ≤ (a₁ : ℝ) * a₂ * (3 + Real.log (2 * a₁)) :=
    mul_le_mul hαβR (by linarith) hposlog.le (by positivity)
  exact ⟨hfin, le_trans hle1 hle2⟩

end OMA.P228095

open OMA.S_mo_228095 OMA.P228095 in
theorem OMA.solution : type_of% @OMA.S_mo_228095.main := by
  intro a₁ a₂ a₃ ha₃ ha₃₂ ha₂₁
  have ha₁ : 0 < a₁ := by omega
  have ha₂ : 0 < a₂ := by omega
  let S := solutions a₁ a₂ a₃
  let q₁ : (ℕ × ℕ × ℕ) → ℝ := fun x => (a₁ : ℝ) / x.1
  let q₂ : (ℕ × ℕ × ℕ) → ℝ := fun x => (a₂ : ℝ) / x.2.1
  let q₃ : (ℕ × ℕ × ℕ) → ℝ := fun x => (a₃ : ℝ) / x.2.2
  let T₁₂₃ : Set (ℕ × ℕ × ℕ) := {x ∈ S | q₂ x ≤ q₁ x ∧ q₃ x ≤ q₂ x}
  let T₁₃₂ : Set (ℕ × ℕ × ℕ) := {x ∈ S | q₃ x ≤ q₁ x ∧ q₂ x ≤ q₃ x}
  let T₂₁₃ : Set (ℕ × ℕ × ℕ) := {x ∈ S | q₁ x ≤ q₂ x ∧ q₃ x ≤ q₁ x}
  let T₂₃₁ : Set (ℕ × ℕ × ℕ) := {x ∈ S | q₃ x ≤ q₂ x ∧ q₁ x ≤ q₃ x}
  let T₃₁₂ : Set (ℕ × ℕ × ℕ) := {x ∈ S | q₁ x ≤ q₃ x ∧ q₂ x ≤ q₁ x}
  let T₃₂₁ : Set (ℕ × ℕ × ℕ) := {x ∈ S | q₂ x ≤ q₃ x ∧ q₁ x ≤ q₂ x}
  have hcov : S ⊆ T₁₂₃ ∪ (T₁₃₂ ∪ (T₂₁₃ ∪ (T₂₃₁ ∪ (T₃₁₂ ∪ T₃₂₁)))) := by
    intro x hx
    rcases le_total (q₁ x) (q₂ x) with h12 | h21
    · rcases le_total (q₂ x) (q₃ x) with h23 | h32
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, h23, h12⟩))))
      · rcases le_total (q₁ x) (q₃ x) with h13 | h31
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, h32, h13⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨hx, h12, h31⟩))
    · rcases le_total (q₁ x) (q₃ x) with h13 | h31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, h13, h21⟩))))
      · rcases le_total (q₂ x) (q₃ x) with h23 | h32
        · exact Or.inr (Or.inl ⟨hx, h31, h23⟩)
        · exact Or.inl ⟨hx, h21, h32⟩
  have h123 := perm_piece_bound a₁ a₂ ha₁ ha₂ ha₃ (le_refl a₁) (le_refl (a₁ * a₂)) T₁₂₃
    (fun x => (x.1, x.2.1, x.2.2))
    (fun x y h => by rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩; simp_all)
    (fun x ⟨⟨h1, h2, h3, heq⟩, hp, hq⟩ => ⟨h1, h2, h3, heq, hp, hq⟩)
  have h132 := perm_piece_bound a₁ a₂ ha₁ ha₃ ha₂ (le_refl a₁) (Nat.mul_le_mul_left a₁ ha₃₂) T₁₃₂
    (fun x => (x.1, x.2.2, x.2.1))
    (fun x y h => by rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩; simp_all)
    (fun x ⟨⟨h1, h2, h3, heq⟩, hp, hq⟩ => ⟨h1, h3, h2, by linarith, hp, hq⟩)
  have h213 := perm_piece_bound a₁ a₂ ha₂ ha₁ ha₃ ha₂₁ (by rw [Nat.mul_comm]) T₂₁₃
    (fun x => (x.2.1, x.1, x.2.2))
    (fun x y h => by rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩; simp_all)
    (fun x ⟨⟨h1, h2, h3, heq⟩, hp, hq⟩ => ⟨h2, h1, h3, by linarith, hp, hq⟩)
  have h231 := perm_piece_bound a₁ a₂ ha₂ ha₃ ha₁ ha₂₁ (Nat.mul_le_mul ha₂₁ ha₃₂) T₂₃₁
    (fun x => (x.2.1, x.2.2, x.1))
    (fun x y h => by rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩; simp_all)
    (fun x ⟨⟨h1, h2, h3, heq⟩, hp, hq⟩ => ⟨h2, h3, h1, by linarith, hp, hq⟩)
  have h312 := perm_piece_bound a₁ a₂ ha₃ ha₁ ha₂ (le_trans ha₃₂ ha₂₁)
    (by nlinarith) T₃₁₂
    (fun x => (x.2.2, x.1, x.2.1))
    (fun x y h => by rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩; simp_all)
    (fun x ⟨⟨h1, h2, h3, heq⟩, hp, hq⟩ => ⟨h3, h1, h2, by linarith, hp, hq⟩)
  have h321 := perm_piece_bound a₁ a₂ ha₃ ha₂ ha₁ (le_trans ha₃₂ ha₂₁)
    (Nat.mul_le_mul_right a₂ (le_trans ha₃₂ ha₂₁)) T₃₂₁
    (fun x => (x.2.2, x.2.1, x.1))
    (fun x y h => by rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩; simp_all)
    (fun x ⟨⟨h1, h2, h3, heq⟩, hp, hq⟩ => ⟨h3, h2, h1, by linarith, hp, hq⟩)
  have hUfin : (T₁₂₃ ∪ (T₁₃₂ ∪ (T₂₁₃ ∪ (T₂₃₁ ∪ (T₃₁₂ ∪ T₃₂₁))))).Finite :=
    h123.1.union (h132.1.union (h213.1.union (h231.1.union (h312.1.union h321.1))))
  have hSfin : S.Finite := hUfin.subset hcov
  refine ⟨hSfin, ?_⟩
  have hnc1 : S.ncard ≤ T₁₂₃.ncard + (T₁₃₂ ∪ (T₂₁₃ ∪ (T₂₃₁ ∪ (T₃₁₂ ∪ T₃₂₁)))).ncard :=
    (Set.ncard_le_ncard hcov hUfin).trans (Set.ncard_union_le _ _)
  have hnc2 : (T₁₃₂ ∪ (T₂₁₃ ∪ (T₂₃₁ ∪ (T₃₁₂ ∪ T₃₂₁)))).ncard ≤
      T₁₃₂.ncard + (T₂₁₃ ∪ (T₂₃₁ ∪ (T₃₁₂ ∪ T₃₂₁))).ncard := Set.ncard_union_le _ _
  have hnc3 : (T₂₁₃ ∪ (T₂₃₁ ∪ (T₃₁₂ ∪ T₃₂₁))).ncard ≤
      T₂₁₃.ncard + (T₂₃₁ ∪ (T₃₁₂ ∪ T₃₂₁)).ncard := Set.ncard_union_le _ _
  have hnc4 : (T₂₃₁ ∪ (T₃₁₂ ∪ T₃₂₁)).ncard ≤
      T₂₃₁.ncard + (T₃₁₂ ∪ T₃₂₁).ncard := Set.ncard_union_le _ _
  have hnc5 : (T₃₁₂ ∪ T₃₂₁).ncard ≤ T₃₁₂.ncard + T₃₂₁.ncard := Set.ncard_union_le _ _
  have hsum : (S.ncard : ℝ) ≤ (T₁₂₃.ncard : ℝ) + T₁₃₂.ncard + T₂₁₃.ncard +
      T₂₃₁.ncard + T₃₁₂.ncard + T₃₂₁.ncard := by
    exact_mod_cast (by omega : S.ncard ≤ T₁₂₃.ncard + T₁₃₂.ncard + T₂₁₃.ncard + T₂₃₁.ncard + T₃₁₂.ncard + T₃₂₁.ncard)
  linarith [h123.2, h132.2, h213.2, h231.2, h312.2, h321.2]
