import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1

/-!
# Lower bound for the imbalance of Latin squares of order `n ≡ 1 (mod 3)`

For rows `r₁ < r₂` put `x = 3 d(r₁, r₂) - n (n + 1)`, so that `I(L) = (1/3) ∑ |x|`.

* Writing `pos r s` for the column of symbol `s` in row `r`, `d(r₁, r₂) = ∑_s |pos r₁ s - pos r₂ s|`.
  Since `|a - b| = a + b - 2 min(a, b)` and `s ↦ pos r s` is a bijection, `d` is even.
  With `n ≡ 1 (mod 3)` we get `n (n + 1) ≡ 2 (mod 6)`, hence `x ≡ 4 (mod 6)`.
* For each symbol `s`, `r ↦ pos r s` is a bijection (columns are Latin), so
  `∑_{r₁, r₂} d(r₁, r₂) = n ∑_{i, j < n} |i - j| = n (n^3 - n) / 3`. As `d` is symmetric with zero
  diagonal, the sum over `r₁ < r₂` is half of this, and there are `n (n - 1) / 2` such pairs.
  This gives `∑_{r₁ < r₂} x = 0`.
* Every integer `x ≡ 4 (mod 6)` satisfies `8 + x ≤ 3 |x|` (check `x ≥ 4` and `x ≤ -2`).
  Summing over the `n (n - 1) / 2` pairs: `3 ∑ |x| ≥ 4 n (n - 1)`, i.e.
  `I(L) ≥ 4 n (n - 1) / 9`.
-/

namespace OMAProof.LatinImbalance

open Finset OMA.S_aist_latin_square_imbalance_1_mod_3

theorem row_sum (k : ℕ) : 2 * ∑ i ∈ range k, |(i : ℤ) - k| = (k : ℤ) * (k + 1) := by
  have h1 : ∀ i ∈ range k, |(i : ℤ) - k| = (k : ℤ) - i := by
    intro i hi
    have : (i : ℤ) < k := by exact_mod_cast mem_range.mp hi
    rw [abs_of_neg (by linarith)]; ring
  rw [sum_congr rfl h1, sum_sub_distrib, sum_const, card_range]
  have h2 := sum_range_id_mul_two k
  have h3 : (∑ i ∈ range k, (i : ℤ)) * 2 = (k : ℤ) * (k - 1) := by
    have : ((∑ i ∈ range k, i : ℕ) : ℤ) * 2 = ((k * (k - 1) : ℕ) : ℤ) := by exact_mod_cast h2
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · push_cast [Nat.cast_sub hk] at this; linarith
  simp only [nsmul_eq_mul]
  nlinarith [h3]

/-- `3 ∑_{i,j<n} |i - j| = n^3 - n`. -/
theorem double_sum (n : ℕ) :
    3 * ∑ i ∈ range n, ∑ j ∈ range n, |(i : ℤ) - j| = (n : ℤ) ^ 3 - n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    simp only [sum_range_succ (fun j => |((_ : ℕ) : ℤ) - (j : ℤ)|)]
    rw [sum_add_distrib]
    have hr := row_sum k
    have hr' : 2 * ∑ j ∈ range k, |(k : ℤ) - j| = (k : ℤ) * (k + 1) := by
      rw [← hr]; congr 1; apply sum_congr rfl; intro j _; rw [abs_sub_comm]
    push_cast
    simp only [sub_self, abs_zero, add_zero]
    nlinarith [ih, hr, hr']

theorem symm_split {n : ℕ} (f : Fin n → Fin n → ℤ) (hf : ∀ a b, f a b = f b a) :
    ∑ a, ∑ b, f a b = 2 * (∑ a, ∑ b, if a < b then f a b else 0) + ∑ a, f a a := by
  have hpt : ∀ a b, f a b = (if a < b then f a b else 0) + (if b < a then f b a else 0) +
      (if a = b then f a b else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.mpr h.le, hf a b]
  have hsw : (∑ a, ∑ b, if b < a then f b a else 0) = ∑ a, ∑ b, if a < b then f a b else 0 :=
    Finset.sum_comm
  have hd : (∑ a : Fin n, ∑ b : Fin n, if a = b then f a b else 0) = ∑ a, f a a := by
    apply sum_congr rfl; intro a _; simp
  calc ∑ a, ∑ b, f a b
      = ∑ a, ∑ b, ((if a < b then f a b else 0) + (if b < a then f b a else 0) +
          (if a = b then f a b else 0)) := by
        apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; exact hpt a b
    _ = _ := by simp only [sum_add_distrib]; rw [hsw, hd]; ring

variable {n : ℕ} {L : Fin n → Fin n → Fin n}

/-- Position of symbol `s` in row `r`. -/
noncomputable def pos (h : IsLatin L) (r s : Fin n) : Fin n := (Equiv.ofBijective _ (h.1 r)).symm s

theorem L_pos (h : IsLatin L) (r s : Fin n) : L r (pos h r s) = s :=
  Equiv.ofBijective_apply_symm_apply _ (h.1 r) s

theorem rowDist_eq (h : IsLatin L) (r₁ r₂ : Fin n) :
    rowDist L r₁ r₂ = ∑ s, |((pos h r₁ s : ℕ) : ℤ) - (pos h r₂ s : ℕ)| := by
  unfold rowDist
  have hin : ∀ c₁ : Fin n, (∑ c₂ : Fin n, if L r₁ c₁ = L r₂ c₂ then |(c₁ : ℤ) - (c₂ : ℤ)| else 0)
      = |(c₁ : ℤ) - (pos h r₂ (L r₁ c₁) : ℕ)| := by
    intro c₁
    have hc : ∀ c₂ : Fin n, (L r₁ c₁ = L r₂ c₂) ↔ (pos h r₂ (L r₁ c₁) = c₂) := by
      intro c₂
      unfold pos
      rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply]
    simp_rw [hc]
    simp
  simp_rw [hin]
  exact (Equiv.sum_comp (Equiv.ofBijective _ (h.1 r₁)).symm
    (fun c₁ => |(c₁ : ℤ) - (pos h r₂ (L r₁ c₁) : ℕ)|)).symm.trans (by
      apply sum_congr rfl; intro s _
      have : L r₁ ((Equiv.ofBijective _ (h.1 r₁)).symm s) = s := L_pos h r₁ s
      simp only [this]; rfl)

theorem pos_bij (h : IsLatin L) (s : Fin n) : Function.Bijective (fun r => pos h r s) := by
  rw [← Finite.injective_iff_bijective]
  intro r r' hr
  have h1 := L_pos h r s
  have h2 := L_pos h r' s
  simp only at hr
  rw [hr] at h1
  exact (h.2 (pos h r' s)).1 (h1.trans h2.symm)

theorem rowDist_even (h : IsLatin L) (r₁ r₂ : Fin n) : 2 ∣ rowDist L r₁ r₂ := by
  rw [rowDist_eq h]
  have hab : ∀ a b : ℤ, |a - b| = a + b - 2 * min a b := by
    intro a b
    rcases le_total a b with hh | hh
    · rw [abs_of_nonpos (by linarith), min_eq_left hh]; ring
    · rw [abs_of_nonneg (by linarith), min_eq_right hh]; ring
  simp_rw [hab, sum_sub_distrib, sum_add_distrib]
  have e1 : ∑ s, ((pos h r₁ s : ℕ) : ℤ) = ∑ c : Fin n, ((c : ℕ) : ℤ) :=
    Equiv.sum_comp (Equiv.ofBijective _ (h.1 r₁)).symm (fun c : Fin n => ((c : ℕ) : ℤ))
  have e2 : ∑ s, ((pos h r₂ s : ℕ) : ℤ) = ∑ c : Fin n, ((c : ℕ) : ℤ) :=
    Equiv.sum_comp (Equiv.ofBijective _ (h.1 r₂)).symm (fun c : Fin n => ((c : ℕ) : ℤ))
  rw [e1, e2, ← mul_sum]
  exact ⟨(∑ c : Fin n, ((c : ℕ) : ℤ)) - ∑ s, min ((pos h r₁ s : ℕ) : ℤ) (pos h r₂ s : ℕ),
    by ring⟩

theorem total (h : IsLatin L) :
    3 * ∑ r₁, ∑ r₂, rowDist L r₁ r₂ = n * ((n : ℤ) ^ 3 - n) := by
  simp_rw [rowDist_eq h]
  have hs : ∀ s : Fin n, ∑ r₁, ∑ r₂, |((pos h r₁ s : ℕ) : ℤ) - (pos h r₂ s : ℕ)| =
      ∑ i : Fin n, ∑ j : Fin n, |((i : ℕ) : ℤ) - (j : ℕ)| := by
    intro s
    let e := Equiv.ofBijective _ (pos_bij h s)
    rw [← Equiv.sum_comp e (fun i => ∑ j : Fin n, |((i : ℕ) : ℤ) - (j : ℕ)|)]
    apply sum_congr rfl; intro r₁ _
    exact (Equiv.sum_comp e (fun j => |((e r₁ : ℕ) : ℤ) - (j : ℕ)|)).symm.trans rfl |>.symm
  have hre : ∑ r₁ : Fin n, ∑ r₂ : Fin n, ∑ s : Fin n,
      |((pos h r₁ s : ℕ) : ℤ) - (pos h r₂ s : ℕ)| =
      ∑ s : Fin n, ∑ r₁ : Fin n, ∑ r₂ : Fin n, |((pos h r₁ s : ℕ) : ℤ) - (pos h r₂ s : ℕ)| := by
    rw [sum_congr rfl (fun r₁ _ => Finset.sum_comm)]
    exact Finset.sum_comm
  rw [hre, sum_congr rfl (fun s _ => hs s), sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hd := double_sum n
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, |(i : ℤ) - j|)] at hd
  simp_rw [← Fin.sum_univ_eq_sum_range (fun j => |((_ : ℕ) : ℤ) - (j : ℤ)|)] at hd
  rw [← hd]; ring

theorem main_ineq (h : IsLatin L) (hn : n % 3 = 1) :
    (4 * n * (n - 1) / 9 : ℚ) ≤ imbalance L := by
  set x : Fin n → Fin n → ℤ := fun r₁ r₂ => 3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1) with hx
  have hN : ((n : ℤ) * (n + 1)) % 6 = 2 := by
    have hn6 : (n : ℤ) % 6 = 1 ∨ (n : ℤ) % 6 = 4 := by omega
    rcases hn6 with h1 | h1 <;> rw [Int.mul_emod, Int.add_emod, h1] <;> norm_num
  have hpt : ∀ r₁ r₂, 8 + x r₁ r₂ ≤ 3 * |x r₁ r₂| := by
    intro r₁ r₂
    obtain ⟨t, ht⟩ := rowDist_even h r₁ r₂
    have hx6 : x r₁ r₂ = 6 * t - (n : ℤ) * (n + 1) := by simp only [hx, ht]; ring
    rcases abs_cases (x r₁ r₂) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> omega
  -- sums over r₁ < r₂
  set P : (Fin n → Fin n → ℤ) → ℤ := fun f => ∑ a, ∑ b, if a < b then f a b else 0 with hP
  have hsymD : ∀ a b, rowDist L a b = rowDist L b a := by
    intro a b; rw [rowDist_eq h, rowDist_eq h]; apply sum_congr rfl; intro s _; rw [abs_sub_comm]
  have hdiag : ∀ a, rowDist L a a = 0 := by intro a; rw [rowDist_eq h]; simp
  have hD := symm_split (fun a b => rowDist L a b) hsymD
  simp only [hdiag, sum_const_zero, add_zero] at hD
  have hT := total h
  have hM := symm_split (n := n) (fun (_ : Fin n) (_ : Fin n) => (1 : ℤ)) (fun _ _ => rfl)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hM
  -- hM : n * n = 2 * P 1 + n
  have hsumx : P x = 3 * P (fun a b => rowDist L a b) - (n : ℤ) * (n + 1) * P (fun _ _ => 1) := by
    simp only [hP, hx, mul_sum]
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro a _
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro b _
    split_ifs <;> ring
  have hx0 : P x = 0 := by
    rw [hsumx]
    have e1 : (2 : ℤ) * P (fun a b => rowDist L a b) = ∑ a, ∑ b, rowDist L a b := hD.symm
    have e2 : (2 : ℤ) * P (fun _ _ => 1) = n * n - n := by simp only [hP]; push_cast at hM ⊢; linarith
    have : (2 : ℤ) * (3 * P (fun a b => rowDist L a b) - (n : ℤ) * (n + 1) * P (fun _ _ => 1)) = 0 := by
      have := hT
      nlinarith [e1, e2, hT]
    linarith
  have hineq : 8 * P (fun _ _ => 1) + P x ≤ 3 * P (fun a b => |x a b|) := by
    simp only [hP, mul_sum, ← sum_add_distrib]
    apply sum_le_sum; intro a _; apply sum_le_sum; intro b _
    split_ifs
    · linarith [hpt a b]
    · simp
  have hM2 : (2 : ℤ) * P (fun _ _ => 1) = n * n - n := by simp only [hP]; push_cast at hM ⊢; linarith
  have hfin : (8 : ℤ) * (n * n - n) ≤ 6 * P (fun a b => |x a b|) := by nlinarith [hineq, hx0, hM2]
  have himb : imbalance L = (1 / 3 : ℚ) * (P (fun a b => |x a b|) : ℚ) := by
    simp only [imbalance, hP, hx]
    push_cast
    rfl
  rw [himb]
  have hq : (8 : ℚ) * (n * n - n) ≤ 6 * (P (fun a b => |x a b|) : ℚ) := by exact_mod_cast hfin
  nlinarith [hq]

end OMAProof.LatinImbalance

theorem OMA.solution : OMA.R_aist_latin_square_imbalance_1_mod_3_R1.H1 := by
  intro n hn L hL
  exact OMAProof.LatinImbalance.main_ineq hL hn
