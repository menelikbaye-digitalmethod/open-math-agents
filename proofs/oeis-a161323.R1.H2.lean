import OMAReductions.R_oeis_a161323_R1

-- Credit: @manolosake

private theorem complementary_residues {a b n : ℕ} (hab : a * b = n) (hn : n % 4 = 3) :
    a % 4 = 1 ∧ b % 4 = 3 ∨ a % 4 = 3 ∧ b % 4 = 1 := by
  have hp : (a % 4 * (b % 4)) % 4 = 3 := by
    rw [← Nat.mul_mod, hab, hn]
  have ha := Nat.mod_lt a (by decide : 0 < 4)
  have hb := Nat.mod_lt b (by decide : 0 < 4)
  interval_cases a % 4 <;> interval_cases b % 4 <;> simp_all

theorem OMA.solution : OMA.R_oeis_a161323_R1.H2 := by
  intro n hp hn
  have hn0 := hp.2.ne'
  have hm (d : ℕ) (hd : d ∈ n.divisors) : d * (n / d) = n :=
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  have hr (d : ℕ) (hd : d ∈ n.divisors) :
      d % 4 = 1 ∧ (n / d) % 4 = 3 ∨ d % 4 = 3 ∧ (n / d) % 4 = 1 :=
    complementary_residues (hm d hd) hn
  have hsum : (∑ d ∈ n.divisors, (d : ZMod 4)) = 0 := by
    refine Finset.sum_involution (fun d _ => n / d) ?_ ?_ ?_ ?_
    · intro d hd
      rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod]
      rcases hr d hd with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [h₁, h₂]
    · intro d hd _
      rcases hr d hd with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨⟨d, (hm d hd).symm.trans (Nat.mul_comm ..)⟩, hn0⟩
    · intro d hd
      calc
        n / (n / d) = (d * (n / d)) / (n / d) :=
          congrArg (fun k => k / (n / d)) (hm d hd).symm
        _ = d := Nat.mul_div_cancel _ (Nat.pos_of_ne_zero fun hz =>
          hn0 (by simpa [hz] using (hm d hd).symm))
  rw [← Nat.cast_sum, (Nat.perfect_iff_sum_divisors_eq_two_mul hp.2).mp hp,
    ZMod.natCast_eq_zero_iff] at hsum
  apply Nat.mod_eq_zero_of_dvd at hsum
  omega
