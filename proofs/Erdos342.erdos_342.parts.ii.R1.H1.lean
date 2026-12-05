import OMAReductions.R_Erdos342_erdos_342_parts_ii_R1

-- Step Erdos342.erdos_342.parts.ii.R1.H1
-- Credit: @xor2k

open Filter

private lemma ulam_unique {a b : ℕ → ℕ}
    (ha : Erdos342.IsUlamSequence a) (hb : Erdos342.IsUlamSequence b) :
    ∀ n : ℕ, a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · rw [ha.1, hb.1]
    · rcases n with _ | n
      · rw [ha.2.1, hb.2.1]
      · have hge2 : 2 ≤ n + 2 := by omega
        have hprev : a (n + 1) = b (n + 1) := ih (n + 1) (by omega)
        have ha_spec := ha.2.2 (n + 2) hge2
        have hb_spec := hb.2.2 (n + 2) hge2
        have huniq_iff : ∀ m : ℕ,
            Erdos342.UniqueUlamSum a (n + 2) m ↔ Erdos342.UniqueUlamSum b (n + 2) m := by
          intro m
          unfold Erdos342.UniqueUlamSum
          refine existsUnique_congr fun p => ?_
          constructor
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h1, h2, by rw [← ih p.1 (by omega), ← ih p.2 h2]; exact h3⟩
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h1, h2, by rw [ih p.1 (by omega), ih p.2 h2]; exact h3⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hb_spec.2.2 (a (n + 2)) (hprev ▸ ha_spec.1) hlt ((huniq_iff _).mp ha_spec.2.1)
        · exact ha_spec.2.2 (b (n + 2)) (hprev.symm ▸ hb_spec.1) hgt ((huniq_iff _).mpr hb_spec.2.1)

theorem OMA.solution : OMA.R_Erdos342_erdos_342_parts_ii_R1.H1 := by
  rintro ⟨a₀, ha₀, p, M, D, hp, _, hql⟩ a ha
  have heq : ∀ n : ℕ, a n = a₀ n := ulam_unique ha ha₀
  refine ⟨p, hp, ?_⟩
  filter_upwards [eventually_ge_atTop M] with m hm
  set r : ℕ := m - M
  have hm_eq : m = M + r := by omega
  have h1 : a (m + p) = a₀ (M + r) + D := by
    rw [heq, show m + p = M + 1 * p + r by omega, hql 1 r, one_mul]
  have h2 : a (m + p + 1) = a₀ (M + (r + 1)) + D := by
    rw [heq, show m + p + 1 = M + 1 * p + (r + 1) by omega, hql 1 (r + 1), one_mul]
  have h3 : a m = a₀ (M + r) := by
    rw [heq, hm_eq]
  have h4 : a (m + 1) = a₀ (M + (r + 1)) := by
    rw [heq, show m + 1 = M + (r + 1) by omega]
  rw [h2, h1, h4, h3]
  push_cast
  ring
