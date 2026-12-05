import OMAStatements.S_oeis_a124254

namespace OMA.A124254Proof

open OMA.S_oeis_a124254




lemma core (U V N R S : ℝ) (hS1 : 1 ≤ S) (hS2 : S ≤ N - 1) (hV : 0 ≤ V)
    (hz : (U - N) ^ 2 + V ^ 2 ≤ N * R) (hNR : 1 ≤ N * R) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (t * U - S) ^ 2 + (t * V - 1) ^ 2 ≤ N * R := by
  by_cases h : S ≤ U
  · have hU : 0 < U := by linarith
    refine ⟨S / U, by positivity, (div_le_one hU).2 h, ?_⟩
    have e1 : S / U * U = S := by field_simp
    rw [e1]
    have hX0 : 0 ≤ S / U * V := by positivity
    have hX1 : S / U * V ≤ V := by
      have : S / U ≤ 1 := (div_le_one hU).2 h
      nlinarith
    set X := S / U * V
    have hV2 : V ^ 2 ≤ N * R := by nlinarith
    rcases le_total X 1 with hx | hx
    · nlinarith
    · nlinarith
  · push Not at h
    refine ⟨1, by norm_num, le_rfl, ?_⟩
    simp only [one_mul]
    nlinarith

lemma ident (a b x y c e : ℝ) :
    (a ^ 2 + b ^ 2) * ((x - c) ^ 2 + (y - e) ^ 2) =
      ((a * x + b * y) - (a * c + b * e)) ^ 2 + ((a * y - b * x) - (a * e - b * c)) ^ 2 := by
  ring

/-- A multiple of the trunk direction. -/
lemma multiple (a b c e : ℤ) (hg : Int.gcd a b = 1) (h : a * e - b * c = 0) :
    ∃ m : ℤ, c = m * a ∧ e = m * b := by
  have hb := Int.gcd_eq_gcd_ab a b
  rw [hg] at hb
  push_cast at hb
  refine ⟨c * Int.gcdA a b + e * Int.gcdB a b, ?_, ?_⟩
  · linear_combination c * hb - (Int.gcdB a b) * h
  · linear_combination e * hb + (Int.gcdA a b) * h

lemma visible_of (n : ℕ) (hn : 2 ≤ n) (q : ℤ × ℤ) (hg : Int.gcd q.1 q.2 = 1)
    (hN : q.1 ^ 2 + q.2 ^ 2 < (n : ℤ) ^ 2) : IsVisible n q := by
  obtain ⟨a, b⟩ := q
  simp only at hg hN
  have hq0 : (a, b) ≠ 0 := by
    rintro h
    simp [Prod.ext_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hg
  refine ⟨hq0, ((a : ℝ), (b : ℝ)), by simp [trunk], ?_⟩
  rintro ⟨c, e⟩ hp0 hpq t ht0 ht1 hmem
  simp only [trunk, Set.mem_ofPred_eq] at hmem
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hR : (1 / (n : ℝ)) ^ 2 * (n : ℝ) ^ 2 = 1 := by field_simp
  have hNr : ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) < (n : ℝ) ^ 2 := by exact_mod_cast hN
  have hNpos : (1 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ a ^ 2 + b ^ 2 := by
      rcases eq_or_ne a 0 with ha | ha
      · subst ha
        have : b ≠ 0 := by rintro rfl; simp at hg
        have h2 : 0 < b ^ 2 := by positivity
        linarith [Int.add_one_le_iff.mpr h2]
      · have : 0 < a ^ 2 := by positivity
        nlinarith [sq_nonneg b]
    exact_mod_cast this
  have key := ident a b (t * a) (t * b) c e
  by_cases hV : a * e - b * c = 0
  · obtain ⟨m, rfl, rfl⟩ := multiple a b c e hg hV
    have hm0 : m ≠ 0 := by rintro rfl; simp at hp0
    have hm1 : m ≠ 1 := by rintro rfl; simp at hpq
    have hdist : (t * a - (m * a : ℤ)) ^ 2 + (t * b - (m * b : ℤ)) ^ 2 =
        (t - m) ^ 2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) := by push_cast; ring
    rw [hdist] at hmem
    have htm : (1 : ℝ) ≤ (t - m) ^ 2 := by
      rcases lt_or_gt_of_ne hm0 with h | h
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
        nlinarith
      · have : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
        nlinarith
    have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have : (1 / (n : ℝ)) ^ 2 < 1 := by
      rw [div_pow, one_pow, div_lt_one (by positivity)]; linarith
    nlinarith
  · have hV1 : (1 : ℝ) ≤ ((a : ℝ) * e - b * c) ^ 2 := by
      have : (1 : ℤ) ≤ (a * e - b * c) ^ 2 := by
        have h2 := sq_pos_of_ne_zero hV
        linarith [Int.add_one_le_iff.mpr h2]
      exact_mod_cast this
    have : ((a : ℝ) ^ 2 + b ^ 2) * ((t * a - c) ^ 2 + (t * b - e) ^ 2) ≥ 1 := by
      rw [key]
      have h0 : (a : ℝ) * (t * b) - b * (t * a) = 0 := by ring
      rw [h0]
      nlinarith [sq_nonneg ((a : ℝ) * (t * a) + b * (t * b) - (a * c + b * e))]
    have : ((a : ℝ) ^ 2 + b ^ 2) * ((t * a - c) ^ 2 + (t * b - e) ^ 2) ≤
        ((a : ℝ) ^ 2 + b ^ 2) * (1 / (n : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hmem (by positivity)
    nlinarith


lemma hidden_nonprim (n : ℕ) (q : ℤ × ℤ) (hq : q ≠ 0) (hg : Int.gcd q.1 q.2 ≠ 1) :
    ¬ IsVisible n q := by
  rintro ⟨-, ⟨x, y⟩, hz, hvis⟩
  obtain ⟨a, b⟩ := q
  simp only at hg
  set g := Int.gcd a b with hgdef
  have hg0 : g ≠ 0 := by
    intro h0
    rw [Int.gcd_eq_zero_iff] at h0
    exact hq (by simp [h0.1, h0.2])
  have hg2 : 2 ≤ g := by omega
  obtain ⟨a0, ha0⟩ := Int.gcd_dvd_left (a := a) (b := b)
  obtain ⟨b0, hb0⟩ := Int.gcd_dvd_right (a := a) (b := b)
  rw [← hgdef] at ha0 hb0
  have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
  have hgpos : (0 : ℝ) < g := by linarith
  apply hvis (a0, b0) ?_ ?_ (1 / g) (by positivity) ?_
  · simp only [trunk, Set.mem_ofPred_eq] at hz ⊢
    have ea : (a : ℝ) = g * a0 := by rw [ha0]; push_cast; ring
    have eb : (b : ℝ) = g * b0 := by rw [hb0]; push_cast; ring
    rw [ea, eb] at hz
    have : (1 / (g : ℝ) * x - a0) ^ 2 + (1 / g * y - b0) ^ 2 =
        ((x - g * a0) ^ 2 + (y - g * b0) ^ 2) / (g : ℝ) ^ 2 := by
      field_simp
    rw [this, div_le_iff₀ (by positivity)]
    have h1 : (0 : ℝ) ≤ (1 / (n : ℝ)) ^ 2 := by positivity
    have hg1 : (1 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hg1 h1]
  · rintro h
    simp [Prod.ext_iff] at h
    apply hq
    simp [Prod.ext_iff, ha0, hb0, h.1, h.2]
  · rintro h
    simp [Prod.ext_iff] at h
    apply hg
    have : (a0, b0) ≠ ((0 : ℤ), (0 : ℤ)) := by
      rintro h'
      simp [Prod.ext_iff] at h'
      apply hq; simp [Prod.ext_iff, ha0, hb0, h'.1, h'.2]
    rcases h with ⟨h1, h2⟩
    by_cases ha : a0 = 0
    · have hb : b0 ≠ 0 := by rintro hb; exact this (by simp [ha, hb])
      have : (g : ℤ) * b0 = 1 * b0 := by rw [← hb0, h2]; ring
      exact_mod_cast mul_right_cancel₀ hb this
    · have : (g : ℤ) * a0 = 1 * a0 := by rw [← ha0, h1]; ring
      exact_mod_cast mul_right_cancel₀ ha this
  · exact div_le_one_of_le₀ (by linarith) hgpos.le

lemma hidden_far (n : ℕ) (hn : 2 ≤ n) (q : ℤ × ℤ) (hg : Int.gcd q.1 q.2 = 1)
    (hN : (n : ℤ) ^ 2 ≤ q.1 ^ 2 + q.2 ^ 2) : ¬ IsVisible n q := by
  rintro ⟨-, ⟨x, y⟩, hz, hvis⟩
  obtain ⟨a, b⟩ := q
  simp only at hg hN
  set N : ℤ := a ^ 2 + b ^ 2 with hNdef
  have hn4 : (4 : ℤ) ≤ (n : ℤ) ^ 2 := by
    have : (2 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hN4 : 4 ≤ N := le_trans hn4 hN
  have hb := Int.gcd_eq_gcd_ab a b
  rw [hg] at hb
  push_cast at hb
  set c0 := - Int.gcdB a b
  set e0 := Int.gcdA a b
  have hcross0 : a * e0 - b * c0 = 1 := by simp only [c0, e0]; linarith
  set s0 := a * c0 + b * e0
  set k := s0 / N
  set c := c0 - k * a
  set e := e0 - k * b
  have hcross : a * e - b * c = 1 := by simp only [c, e]; linear_combination hcross0
  have hdot : a * c + b * e = s0 % N := by
    rw [Int.emod_def]; simp only [c, e, k, N]; ring
  set s := s0 % N
  have hs0 : 0 ≤ s := Int.emod_nonneg _ (by omega)
  have hs1 : s < N := Int.emod_lt_of_pos _ (by omega)
  have hsne : s ≠ 0 := by
    intro h0
    have hid : N * (c ^ 2 + e ^ 2) = (a * c + b * e) ^ 2 + (a * e - b * c) ^ 2 := by
      simp only [N]; ring
    rw [hdot, hcross, h0] at hid
    have hM : 0 ≤ c ^ 2 + e ^ 2 := by positivity
    rcases eq_or_lt_of_le hM with h | h
    · rw [← h] at hid; simp at hid
    · nlinarith
  -- real data
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set R : ℝ := (1 / (n : ℝ)) ^ 2
  have hNR : (1 : ℝ) ≤ (N : ℝ) * R := by
    have : ((n : ℤ) : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hN
    simp only [R, div_pow, one_pow]
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    push_cast at this; linarith
  have hNr : (N : ℝ) = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by simp [N]
  simp only [trunk, Set.mem_ofPred_eq] at hz
  have hz' : ((a * x + b * y) - N) ^ 2 + (a * y - b * x) ^ 2 ≤ (N : ℝ) * R := by
    have := ident a b x y a b
    rw [← hNr] at this
    have h2 : (N : ℝ) * ((x - a) ^ 2 + (y - b) ^ 2) ≤ N * R :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    have e1 : (a : ℝ) * a + b * b = N := by rw [hNr]; ring
    have e2 : (a : ℝ) * b - b * a = 0 := by ring
    rw [e1, e2, sub_zero] at this
    linarith
  set U : ℝ := a * x + b * y
  set V : ℝ := a * y - b * x
  have hsR1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
  have hsR2 : (s : ℝ) ≤ N - 1 := by exact_mod_cast (by omega : s ≤ N - 1)
  have tr : ∀ (c' e' : ℤ) (t : ℝ), (a * c' + b * e' : ℝ) = (a * c' + b * e' : ℤ) →
      (t * U - (a * c' + b * e' : ℤ)) ^ 2 + (t * V - (a * e' - b * c' : ℤ)) ^ 2 ≤ N * R →
      (t * x, t * y) ∈ trunk n (c', e') := by
    intro c' e' t _ h
    simp only [trunk, Set.mem_ofPred_eq]
    have := ident a b (t * x) (t * y) c' e'
    rw [← hNr] at this
    have e1 : (a : ℝ) * (t * x) + b * (t * y) = t * U := by simp only [U]; ring
    have e2 : (a : ℝ) * (t * y) - b * (t * x) = t * V := by simp only [V]; ring
    rw [e1, e2] at this
    push_cast at h
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : (0 : ℤ) < N)
    have : (N : ℝ) * ((t * x - c') ^ 2 + (t * y - e') ^ 2) ≤ N * R := by linarith
    exact le_of_mul_le_mul_left this hNpos
  rcases le_or_gt 0 V with hV | hV
  · obtain ⟨t, ht0, ht1, ht⟩ := core U V N R s hsR1 hsR2 hV hz' hNR
    apply hvis (c, e) ?_ ?_ t ht0 ht1 (tr c e t (by push_cast; rfl) (by rw [hdot, hcross]; push_cast; exact ht))
    · rintro h; simp [Prod.ext_iff] at h; rw [h.1, h.2] at hcross; simp at hcross
    · rintro h; simp [Prod.ext_iff] at h; rw [h.1, h.2] at hcross; ring_nf at hcross; simp at hcross
  · obtain ⟨t, ht0, ht1, ht⟩ := core U (-V) N R (N - s) (by linarith) (by linarith) (by linarith)
      (by nlinarith) hNR
    have hdot' : a * (a - c) + b * (b - e) = N - s := by rw [← hdot]; simp only [N]; ring
    have hcross' : a * (b - e) - b * (a - c) = -1 := by linear_combination -hcross
    apply hvis (a - c, b - e) ?_ ?_ t ht0 ht1 (tr (a - c) (b - e) t (by push_cast; rfl)
      (by rw [hdot', hcross']; push_cast; nlinarith))
    · rintro h; simp [Prod.ext_iff] at h; rw [h.1, h.2] at hcross'; simp at hcross'
    · rintro h; simp [Prod.ext_iff] at h
      have h1 : c = 0 := by linarith [h.1]
      have h2 : e = 0 := by linarith [h.2]
      rw [h1, h2] at hcross; simp at hcross

lemma card_invol {α : Type*} [DecidableEq α] (s : Finset α) (σ : α → α) (hσ : ∀ x, σ (σ x) = x)
    (hs : ∀ x ∈ s, σ x ∈ s) (A B : α → Prop) [DecidablePred A] [DecidablePred B]
    (h : ∀ x ∈ s, A (σ x) ↔ B x) : (s.filter A).card = (s.filter B).card := by
  apply Finset.card_nbij' σ σ
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx ⊢
    refine ⟨hs x hx.1, ?_⟩
    rw [← h (σ x) (hs x hx.1), hσ]; exact hx.2
  · intro x hx
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨hs x hx.1, (h x hx.1).2 hx.2⟩
  · intro x _; exact hσ x
  · intro x _; exact hσ x

def P (n : ℕ) (q : ℤ × ℤ) : Prop := Int.gcd q.1 q.2 = 1 ∧ q.1 ^ 2 + q.2 ^ 2 < (n : ℤ) ^ 2

instance (n : ℕ) : DecidablePred (P n) := fun q => by unfold P; infer_instance

noncomputable def box (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter (P n)

lemma mem_box (n : ℕ) (q : ℤ × ℤ) : q ∈ box n ↔ P n q := by
  simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, h⟩ <;>
    · have := h.2
      have h1 := sq_nonneg q.1
      have h2 := sq_nonneg q.2
      have hn : (0 : ℤ) ≤ n := by positivity
      nlinarith

lemma P_neg1 (n : ℕ) (a b : ℤ) : P n (-a, b) ↔ P n (a, b) := by simp [P]
lemma P_neg2 (n : ℕ) (a b : ℤ) : P n (a, -b) ↔ P n (a, b) := by simp [P]
lemma P_swap (n : ℕ) (a b : ℤ) : P n (b, a) ↔ P n (a, b) := by
  simp only [P, Int.gcd_comm]; constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩)

lemma count (n : ℕ) (hn : 2 ≤ n) :
    (box n).card = 8 * ((box n).filter (fun q => 0 < q.1 ∧ q.1 ≤ q.2)).card := by
  set s := box n with hsdef
  have hP : ∀ q ∈ s, P n q := fun q hq => (mem_box n q).1 hq
  have hsplit : s.card = (s.filter (fun q => q.1 = 0 ∨ q.2 = 0)).card
      + (s.filter (fun q => 0 < q.1 ∧ 0 < q.2)).card + (s.filter (fun q => q.1 < 0 ∧ 0 < q.2)).card
      + (s.filter (fun q => q.1 < 0 ∧ q.2 < 0)).card + (s.filter (fun q => 0 < q.1 ∧ q.2 < 0)).card := by
    rw [Finset.card_eq_sum_ones s]
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> omega
  have hsplit2 : (s.filter (fun q => 0 < q.1 ∧ 0 < q.2)).card =
      (s.filter (fun q => 0 < q.1 ∧ q.1 = q.2)).card + (s.filter (fun q => 0 < q.1 ∧ q.1 < q.2)).card
      + (s.filter (fun q => 0 < q.2 ∧ q.2 < q.1)).card := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> omega
  have hsplit3 : (s.filter (fun q => 0 < q.1 ∧ q.1 ≤ q.2)).card =
      (s.filter (fun q => 0 < q.1 ∧ q.1 = q.2)).card + (s.filter (fun q => 0 < q.1 ∧ q.1 < q.2)).card := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> omega
  have hinv1 : ∀ x, (fun q : ℤ × ℤ => (-q.1, q.2)) ((fun q : ℤ × ℤ => (-q.1, q.2)) x) = x := by simp
  have hinv2 : ∀ x, (fun q : ℤ × ℤ => (q.1, -q.2)) ((fun q : ℤ × ℤ => (q.1, -q.2)) x) = x := by simp
  have hinv3 : ∀ x, (fun q : ℤ × ℤ => (-q.1, -q.2)) ((fun q : ℤ × ℤ => (-q.1, -q.2)) x) = x := by simp
  have hinv4 : ∀ x, (fun q : ℤ × ℤ => (q.2, q.1)) ((fun q : ℤ × ℤ => (q.2, q.1)) x) = x := by simp
  have hs1 : ∀ x ∈ s, (fun q : ℤ × ℤ => (-q.1, q.2)) x ∈ s := by
    intro x hx; rw [mem_box] at hx ⊢; exact (P_neg1 n x.1 x.2).2 hx
  have hs2 : ∀ x ∈ s, (fun q : ℤ × ℤ => (q.1, -q.2)) x ∈ s := by
    intro x hx; rw [mem_box] at hx ⊢; exact (P_neg2 n x.1 x.2).2 hx
  have hs3 : ∀ x ∈ s, (fun q : ℤ × ℤ => (-q.1, -q.2)) x ∈ s := by
    intro x hx; rw [mem_box] at hx ⊢; exact (P_neg1 n _ _).2 ((P_neg2 n x.1 x.2).2 hx)
  have hs4 : ∀ x ∈ s, (fun q : ℤ × ℤ => (q.2, q.1)) x ∈ s := by
    intro x hx; rw [mem_box] at hx ⊢; exact (P_swap n x.1 x.2).2 hx
  have e2 := card_invol s _ hinv1 hs1 (fun q => q.1 < 0 ∧ 0 < q.2) (fun q => 0 < q.1 ∧ 0 < q.2)
    (fun x _ => by simp)
  have e3 := card_invol s _ hinv3 hs3 (fun q => q.1 < 0 ∧ q.2 < 0) (fun q => 0 < q.1 ∧ 0 < q.2)
    (fun x _ => by simp)
  have e4 := card_invol s _ hinv2 hs2 (fun q => 0 < q.1 ∧ q.2 < 0) (fun q => 0 < q.1 ∧ 0 < q.2)
    (fun x _ => by simp)
  have e5 := card_invol s _ hinv4 hs4 (fun q => 0 < q.2 ∧ q.2 < q.1) (fun q => 0 < q.1 ∧ q.1 < q.2)
    (fun x _ => by simp)
  have hax : s.filter (fun q => q.1 = 0 ∨ q.2 = 0) = {(1, 0), (-1, 0), (0, 1), (0, -1)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, hsdef, mem_box, P, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    have hn' : (4 : ℤ) ≤ (n : ℤ) ^ 2 := by
      have : (2 : ℤ) ≤ n := by exact_mod_cast hn
      nlinarith
    constructor
    · rintro ⟨⟨hg, -⟩, h | h⟩ <;> subst h <;> simp [Int.gcd] at hg <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp <;> omega
  have hdiag : s.filter (fun q => 0 < q.1 ∧ q.1 = q.2) = {(1, 1)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, hsdef, mem_box, P, Finset.mem_singleton, Prod.mk.injEq]
    have hn' : (4 : ℤ) ≤ (n : ℤ) ^ 2 := by
      have : (2 : ℤ) ≤ n := by exact_mod_cast hn
      nlinarith
    constructor
    · rintro ⟨⟨hg, -⟩, h1, rfl⟩
      simp [Int.gcd] at hg; omega
    · rintro ⟨rfl, rfl⟩; simp; omega
  rw [hax] at hsplit
  rw [hdiag] at hsplit2 hsplit3
  simp only [Finset.card_singleton] at hsplit2 hsplit3
  rw [hsplit3, hsplit, e2, e3, e4, hsplit2, e5]
  simp
  ring

lemma vis_iff (n : ℕ) (hn : 2 ≤ n) (q : ℤ × ℤ) : IsVisible n q ↔ P n q := by
  constructor
  · intro h
    by_contra hP
    simp only [P, not_and_or, not_lt] at hP
    rcases hP with hg | hN
    · exact hidden_nonprim n q h.1 hg h
    · by_cases hg : Int.gcd q.1 q.2 = 1
      · exact hidden_far n hn q hg hN h
      · exact hidden_nonprim n q h.1 hg h
  · intro h
    exact visible_of n hn q h.1 h.2

lemma S_eq (n : ℕ) :
    (↑((box n).filter (fun q => 0 < q.1 ∧ q.1 ≤ q.2)) : Set (ℤ × ℤ)) =
      (fun xy : ℕ × ℕ => ((xy.1 : ℤ), (xy.2 : ℤ))) ''
        {xy : ℕ × ℕ | 0 < xy.1 ∧ xy.1 ≤ xy.2 ∧ Nat.Coprime xy.1 xy.2 ∧
          xy.1 ^ 2 + xy.2 ^ 2 < n ^ 2} := by
  ext ⟨a, b⟩
  simp only [Finset.coe_filter, mem_box, P, Set.mem_ofPred_eq, Set.mem_image, Prod.mk.injEq,
    Prod.exists]
  constructor
  · rintro ⟨⟨hg, hN⟩, ha, hab⟩
    refine ⟨a.toNat, b.toNat, ⟨by omega, by omega, ?_, ?_⟩, by omega, by omega⟩
    · have e1 : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg (by omega)
      have e2 : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg (by omega)
      rw [← e1, ← e2, Int.gcd_natCast_natCast] at hg
      exact hg
    · have e1 : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg (by omega)
      have e2 : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg (by omega)
      rw [← e1, ← e2] at hN
      exact_mod_cast hN
  · rintro ⟨x, y, ⟨hx, hxy, hc, hN⟩, rfl, rfl⟩
    refine ⟨⟨?_, by exact_mod_cast hN⟩, by exact_mod_cast hx, by exact_mod_cast hxy⟩
    rw [Int.gcd_natCast_natCast]; exact hc

end OMA.A124254Proof

open OMA.S_oeis_a124254 in
theorem OMA.solution : type_of% @OMA.S_oeis_a124254.main := by
  intro n hn
  have hset : {q : ℤ × ℤ | IsVisible n q} = ↑(OMA.A124254Proof.box n) := by
    ext q
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, OMA.A124254Proof.mem_box]
    exact OMA.A124254Proof.vis_iff n hn q
  unfold a
  rw [hset, Set.ncard_coe_finset, OMA.A124254Proof.count n hn]
  rw [Nat.mul_div_cancel_left _ (by norm_num), ← Set.ncard_coe_finset, OMA.A124254Proof.S_eq,
    Set.ncard_image_of_injective]
  intro u v h
  simp only [Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext h.1 h.2

-- The statement statements/oeis-a124254.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
