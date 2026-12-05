import OMAStatements.S_oeis_a385175

/-! A cube exceeding the claimed maximum has six genuine final decimal digits.
Their alphabet depends only on the million-class residue of the cube root.
Once three different digits occur in the suffix, it fixes the entire alphabet. -/
namespace OMA.R_oeis_a385175_R1

/- The digit-position lemmas generalize those of the merged A238936 reduction. -/
private lemma digit_mem (d i : ℕ) : ∀ x : ℕ, 10 ^ (i + 1) ≤ x → x / 10 ^ i % 10 = d → d ∈ Nat.digits 10 x := by
  induction i with
  | zero =>
    intro x hx h
    have hx0 : 0 < x := by simp at hx; omega
    rw [Nat.digits_def' (by norm_num) hx0]
    simp only [pow_zero, Nat.div_one] at h
    rw [h]; exact List.mem_cons_self
  | succ i ih =>
    intro x hx h
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    rw [Nat.digits_def' (by norm_num) hx0]
    apply List.mem_cons_of_mem
    apply ih (x / 10)
    · rw [Nat.le_div_iff_mul_le (by norm_num)]
      calc 10 ^ (i + 1) * 10 = 10 ^ (i + 1 + 1) := by ring
        _ ≤ x := hx
    · rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact h

private lemma digit_mod (x i : ℕ) (hi : i < 6) : x / 10 ^ i % 10 = x % 10 ^ 6 / 10 ^ i % 10 := by
  have hd : 10 ^ i * 10 ∣ 10 ^ 6 := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow 10 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 10 ^ 6),
    Nat.mod_mod_of_dvd x hd]


/-- Three distinct suffix digits prescribe every digit of the cube. -/
def H1 : Prop := ∀ x : ℕ,
  let A := (Finset.univ : Finset (Fin 6)).image (fun i => ((x % 1000000)^3 % 1000000) / 10^i.val % 10)
  0 ∉ A → A.card = 3 → (Nat.digits 10 (x^3)).toFinset ⊆ A → x^3 ≤ 3163316636166336

/-- Suffixes with at most two digits can be extended only by the unused alphabet slots. -/
def H2 : Prop := ∀ x : ℕ,
  let A := (Finset.univ : Finset (Fin 6)).image (fun i => ((x % 1000000)^3 % 1000000) / 10^i.val % 10)
  0 ∉ A → A.card ≤ 2 → ∀ B : Finset ℕ, Disjoint A B → 0 ∉ B → A.card + B.card ≤ 3 →
    (Nat.digits 10 (x^3)).toFinset ⊆ A ∪ B → x^3 ≤ 3163316636166336

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a385175.main := by
  intro fixed extend x nz hcard
  by_cases bound : x^3 ≤ 3163316636166336
  · exact bound
  let A := (Finset.univ : Finset (Fin 6)).image (fun i => ((x % 1000000)^3 % 1000000) / 10^i.val % 10)
  let D := (Nat.digits 10 (x^3)).toFinset
  have sub : A ⊆ D := by
    intro d hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    apply List.mem_toFinset.mpr
    apply digit_mem _ i _
    · calc
        10 ^ (i.val+1) ≤ 10^(6:ℕ) := Nat.pow_le_pow_right (by decide) (by have := i.isLt; omega)
        _ ≤ x^3 := by omega
    · rw [digit_mod _ _ i.isLt]
      exact congrArg (fun z : ℕ => z / 10^i.val % 10) (Nat.pow_mod x 3 1000000)
  have zeroD : 0 ∉ D := by simpa [D] using nz
  have zeroA : 0 ∉ A := fun h => zeroD (sub h)
  have size : A.card ≤ 3 := (Finset.card_le_card sub).trans hcard
  change D.card ≤ 3 at hcard
  by_cases full : A.card = 3
  · apply fixed x zeroA full
    exact (Finset.eq_of_subset_of_card_le sub (by change D.card ≤ A.card; omega)).ge
  · let B := D \ A
    apply extend x zeroA (show A.card ≤ 2 by omega) B
    · exact Finset.disjoint_sdiff
    · exact fun h => zeroD (Finset.mem_sdiff.mp h).1
    · have h := Finset.card_sdiff_add_card_eq_card sub
      change A.card + (D \ A).card ≤ 3
      change D.card ≤ 3 at hcard
      omega
    · intro d hd
      by_cases ha : d ∈ A
      · exact Finset.mem_union_left _ ha
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hd,ha⟩)

end OMA.R_oeis_a385175_R1
