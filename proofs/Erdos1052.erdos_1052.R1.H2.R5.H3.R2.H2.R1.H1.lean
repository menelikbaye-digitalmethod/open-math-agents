import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1

lemma step (a k : ℕ) (ha : 5 ≤ a) (hk : 2 ≤ k) :
    (1 + 1 / (a : ℚ) ^ k) * (5 * ((a : ℚ) - 1) / (4 * a)) ≤ 5 * a / (4 * (a + 1)) := by
  have ha' : (5 : ℚ) ≤ a := by exact_mod_cast ha
  have h2 : (a : ℚ) ^ 2 ≤ (a : ℚ) ^ k := pow_le_pow_right₀ (by linarith) hk
  have hp : (0 : ℚ) < (a : ℚ) ^ 2 := by positivity
  have h3 : 1 / (a : ℚ) ^ k ≤ 1 / (a : ℚ) ^ 2 := one_div_le_one_div_of_le hp h2
  have h4 : (0 : ℚ) ≤ 5 * ((a : ℚ) - 1) / (4 * a) := by
    apply div_nonneg <;> nlinarith
  calc (1 + 1 / (a : ℚ) ^ k) * (5 * ((a : ℚ) - 1) / (4 * a))
      ≤ (1 + 1 / (a : ℚ) ^ 2) * (5 * ((a : ℚ) - 1) / (4 * a)) := by gcongr
    _ ≤ 5 * a / (4 * (a + 1)) := by
      have ha0 : (a : ℚ) ≠ 0 := by positivity
      rw [show (1 + 1 / (a : ℚ) ^ 2) * (5 * ((a : ℚ) - 1) / (4 * a))
          = 5 * ((a : ℚ) ^ 2 + 1) * (a - 1) / (4 * a ^ 3) by field_simp,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (a : ℚ)]

lemma bound (S : Finset ℕ) (e : ℕ → ℕ) (h : ∀ p ∈ S, 5 ≤ p ∧ 2 ≤ e p) :
    ∀ m : ℕ, 4 ≤ m → (∀ p ∈ S, p ≤ m) →
      (∏ p ∈ S, (1 + 1 / (p : ℚ) ^ e p)) ≤ 5 * m / (4 * (m + 1)) := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro m hm _
    have : (4 : ℚ) ≤ m := by exact_mod_cast hm
    rw [Finset.prod_empty, le_div_iff₀ (by positivity)]
    linarith
  | insert a s hlt ih =>
    intro m hm hle
    have ha := h a (Finset.mem_insert_self a s)
    have ham : a ≤ m := hle a (Finset.mem_insert_self a s)
    have hs : ∀ p ∈ s, 5 ≤ p ∧ 2 ≤ e p := fun p hp => h p (Finset.mem_insert_of_mem hp)
    have ih' := ih hs (a - 1) (by omega) (fun p hp => by have := hlt p hp; omega)
    have hcast : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hcast, sub_add_cancel] at ih'
    rw [Finset.prod_insert (fun hm => lt_irrefl a (hlt a hm))]
    have hpos : (0 : ℚ) ≤ 1 + 1 / (a : ℚ) ^ e a := by positivity
    calc (1 + 1 / (a : ℚ) ^ e a) * ∏ p ∈ s, (1 + 1 / (p : ℚ) ^ e p)
        ≤ (1 + 1 / (a : ℚ) ^ e a) * (5 * ((a : ℚ) - 1) / (4 * a)) :=
          mul_le_mul_of_nonneg_left ih' hpos
      _ ≤ 5 * a / (4 * (a + 1)) := step a (e a) ha.1 ha.2
      _ ≤ 5 * m / (4 * (m + 1)) := by
        have ham' : (a : ℚ) ≤ m := by exact_mod_cast ham
        have : (5 : ℚ) ≤ a := by exact_mod_cast ha.1
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1.H1 := by
  intro S e h
  classical
  let m := max 4 (S.sup id)
  have := bound S e h m (le_max_left _ _) (fun p hp => le_trans (Finset.le_sup (f := id) hp) (le_max_right _ _))
  refine this.trans ?_
  have : (0 : ℚ) ≤ m := by positivity
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith
