import OMAStatements.S_arxiv_2109_14852
import Mathlib

namespace OMA.S_arxiv_2109_14852

private lemma gcdA_2_5 : (Nat.gcdA 2 5 : ℤ) % (5 : ℕ) = 3 := by
  have h := Nat.gcd_eq_gcd_ab 2 5
  have hg : Nat.gcd 2 5 = 1 := by norm_num
  rw [hg] at h
  omega

private lemma y_vals (k : ℕ) :
    y (5 * k + 3) 5 2 0 0 0 = 0 ∧
    y (5 * k + 3) 5 2 0 0 1 = 2 ∧
    y (5 * k + 3) 5 2 0 0 2 = 4 ∧
    y (5 * k + 3) 5 2 0 1 0 = 4 ∧
    y (5 * k + 3) 5 2 0 1 1 = 1 ∧
    y (5 * k + 3) 5 2 0 1 2 = 3 ∧
    y (5 * k + 3) 5 2 0 2 0 = 3 ∧
    y (5 * k + 3) 5 2 0 2 1 = 0 ∧
    y (5 * k + 3) 5 2 0 2 2 = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold y; rw [gcdA_2_5]; push_cast; omega)

private lemma x_vals (k : ℕ) :
    x (5 * k + 3) 5 2 0 0 0 = 0 ∧
    x (5 * k + 3) 5 2 0 1 1 = k ∧
    x (5 * k + 3) 5 2 0 2 2 = 2 * k ∧
    x (5 * k + 3) 5 2 0 1 2 = (k : ℤ) - 1 ∧
    x (5 * k + 3) 5 2 0 2 1 = 2 * k + 1 := by
  obtain ⟨h00, -, -, -, h11, h12, -, h21, h22⟩ := y_vals k
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold x; rw [h00]; push_cast; omega
  · unfold x; rw [h11]; push_cast; omega
  · unfold x; rw [h22]; push_cast; omega
  · unfold x; rw [h12]; push_cast; omega
  · unfold x; rw [h21]; push_cast; omega

private lemma cost_cases (k : ℕ) (τ : Equiv.Perm (Fin 3)) :
    (τ = 1 ∧ cost (5 * k + 3) 5 2 0 τ = 3) ∨
    (τ = Equiv.swap (1 : Fin 3) 2 ∧ cost (5 * k + 3) 5 2 0 τ = 3) ∨
    cost (5 * k + 3) 5 2 0 τ = 8 := by
  obtain ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩ := y_vals k
  have hcost : cost (5 * k + 3) 5 2 0 τ =
      y (5 * k + 3) 5 2 0 0 (τ 0) +
      y (5 * k + 3) 5 2 0 1 (τ 1) +
      y (5 * k + 3) 5 2 0 2 (τ 2) := by
    simp [cost, Fin.sum_univ_three, add_assoc]
  have h01' : τ 0 ≠ τ 1 := fun h => by have := τ.injective h; omega
  have h02' : τ 0 ≠ τ 2 := fun h => by have := τ.injective h; omega
  have h12' : τ 1 ≠ τ 2 := fun h => by have := τ.injective h; omega
  rcases Fin.eq_zero_or_eq_succ (τ 0) with h0 | ⟨a, h0⟩
  · rcases Fin.eq_zero_or_eq_succ (τ 1) with h1 | ⟨b, h1⟩
    · exact absurd (h0.trans h1.symm) h01'
    · fin_cases b
      · rcases Fin.eq_zero_or_eq_succ (τ 2) with h2 | ⟨c, h2⟩
        · exact absurd (h0.trans h2.symm) h02'
        · fin_cases c
          · exact absurd (h1.trans h2.symm) h12'
          · left
            refine ⟨?_, ?_⟩
            · ext i; fin_cases i <;> simp [h0, h1, h2]
            · rw [hcost, h0, h1, h2]; simp [h00, h11, h22]
      · rcases Fin.eq_zero_or_eq_succ (τ 2) with h2 | ⟨c, h2⟩
        · exact absurd (h0.trans h2.symm) h02'
        · fin_cases c
          · right; left
            refine ⟨?_, ?_⟩
            · ext i; fin_cases i <;> simp [h0, h1, h2, Equiv.swap_apply_def]
            · rw [hcost, h0, h1, h2]; simp [h00, h12, h21]
          · exact absurd (h1.trans h2.symm) h12'
  · fin_cases a
    · rcases Fin.eq_zero_or_eq_succ (τ 1) with h1 | ⟨b, h1⟩
      · rcases Fin.eq_zero_or_eq_succ (τ 2) with h2 | ⟨c, h2⟩
        · exact absurd (h1.trans h2.symm) h12'
        · fin_cases c
          · exact absurd (h0.trans h2.symm) h02'
          · right; right; rw [hcost, h0, h1, h2]; simp [h01, h10, h22]
      · fin_cases b
        · exact absurd (h0.trans h1.symm) h01'
        · rcases Fin.eq_zero_or_eq_succ (τ 2) with h2 | ⟨c, h2⟩
          · right; right; rw [hcost, h0, h1, h2]; simp [h01, h12, h20]
          · fin_cases c
            · exact absurd (h0.trans h2.symm) h02'
            · exact absurd (h1.trans h2.symm) h12'
    · rcases Fin.eq_zero_or_eq_succ (τ 1) with h1 | ⟨b, h1⟩
      · rcases Fin.eq_zero_or_eq_succ (τ 2) with h2 | ⟨c, h2⟩
        · exact absurd (h1.trans h2.symm) h12'
        · fin_cases c
          · right; right; rw [hcost, h0, h1, h2]; simp [h02, h10, h21]
          · exact absurd (h0.trans h2.symm) h02'
      · fin_cases b
        · rcases Fin.eq_zero_or_eq_succ (τ 2) with h2 | ⟨c, h2⟩
          · right; right; rw [hcost, h0, h1, h2]; simp [h02, h11, h20]
          · fin_cases c
            · exact absurd (h1.trans h2.symm) h12'
            · exact absurd (h0.trans h2.symm) h02'
        · exact absurd (h0.trans h1.symm) h01'

private lemma hasse_zero_of_mod3 (k : ℕ) (hk : 1 ≤ k) :
    hasse (5 * k + 3) 5 2 0 3 = 0 := by
  classical
  set τ₀ : Equiv.Perm (Fin 3) := 1
  set τ₁ : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2
  have hne : τ₀ ≠ τ₁ := by
    intro h
    have h1 : τ₀ 1 = τ₁ 1 := congrArg (fun f => f 1) h
    simp [τ₀, τ₁, Equiv.swap_apply_left] at h1
  have hmin : ∀ σ : Equiv.Perm (Fin 3), 3 ≤ cost (5 * k + 3) 5 2 0 σ := by
    intro σ
    rcases cost_cases k σ with ⟨-, hc⟩ | ⟨-, hc⟩ | hc <;> omega
  obtain ⟨hx00, hx11, hx22, hx12, hx21⟩ := x_vals k
  obtain ⟨hy00, -, -, -, hy11, hy12, -, hy21, hy22⟩ := y_vals k
  have hc0 : cost (5 * k + 3) 5 2 0 τ₀ = 3 := by
    simp [cost, τ₀, Fin.sum_univ_three, hy00, hy11, hy22]
  have hc1 : cost (5 * k + 3) 5 2 0 τ₁ = 3 := by
    simp [cost, τ₁, Fin.sum_univ_three, hy00, hy12, hy21, Equiv.swap_apply_def]
  have hadm0 : admissible (5 * k + 3) 5 2 0 τ₀ := by
    refine ⟨fun σ => by rw [hc0]; exact hmin σ, fun i => ?_⟩
    fin_cases i <;> simp [τ₀, hx00, hx11, hx22]
  have hadm1 : admissible (5 * k + 3) 5 2 0 τ₁ := by
    refine ⟨fun σ => by rw [hc1]; exact hmin σ, fun i => ?_⟩
    fin_cases i <;> simp [τ₁, Equiv.swap_apply_def, hx00, hx12, hx21] <;> omega
  have hfilt : (Finset.univ.filter (admissible (5 * k + 3) 5 2 0) :
      Finset (Equiv.Perm (Fin 3))) = {τ₀, τ₁} := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hτ
      have hle := hτ.1 τ₀
      rw [hc0] at hle
      rcases cost_cases k τ with ⟨rfl, -⟩ | ⟨rfl, -⟩ | hc
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    · rintro (rfl | rfl)
      · exact hadm0
      · exact hadm1
  have hhasse : hasse (5 * k + 3) 5 2 0 3 =
      summand (5 * k + 3) 5 2 0 τ₀ + summand (5 * k + 3) 5 2 0 τ₁ := by
    unfold hasse
    have hfeq : @Finset.filter (Equiv.Perm (Fin 3)) (admissible (5 * k + 3) 5 2 0)
        (Classical.decPred _) Finset.univ = {τ₀, τ₁} := by
      convert hfilt
    rw [hfeq, Finset.sum_pair hne]
  rw [hhasse]
  unfold summand
  have hs0 : Equiv.Perm.sign τ₀ = 1 := map_one _
  have hs1 : Equiv.Perm.sign τ₁ = -1 := Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)
  rw [hs0, hs1]
  have hp0 : (∏ i : Fin 3, (x (5 * k + 3) 5 2 0 i (τ₀ i)).toNat.factorial *
      (y (5 * k + 3) 5 2 0 i (τ₀ i)).toNat.factorial) =
      2 * k * (k - 1).factorial * (2 * k).factorial := by
    simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, τ₀,
      Equiv.Perm.coe_one, id_eq, hx00, hx11, hx22, hy00, hy11, hy22]
    have h1 : (k : ℤ).toNat = k := by omega
    have h2 : (2 * (k : ℤ)).toNat = 2 * k := by omega
    rw [h1, h2]
    have hfac : k.factorial = k * (k - 1).factorial := by
      cases k with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    rw [hfac]
    have hf2 : (2 : ℤ).toNat.factorial = 2 := by decide
    rw [hf2]
    norm_num
    ring
  have hp1 : (∏ i : Fin 3, (x (5 * k + 3) 5 2 0 i (τ₁ i)).toNat.factorial *
      (y (5 * k + 3) 5 2 0 i (τ₁ i)).toNat.factorial) =
      6 * (2 * k + 1) * (k - 1).factorial * (2 * k).factorial := by
    simp only [Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, τ₁,
      Equiv.swap_apply_def, Fin.isValue, show (0 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 1 by decide, ite_true, ite_false,
      hx00, hx12, hx21, hy00, hy12, hy21]
    have h1 : ((k : ℤ) - 1).toNat = k - 1 := by omega
    have h2 : (2 * (k : ℤ) + 1).toNat = 2 * k + 1 := by omega
    have hf3 : (3 : ℤ).toNat.factorial = 6 := by decide
    rw [h1, h2, Nat.factorial_succ (2 * k), hf3]
    norm_num
    ring
  rw [hp0, hp1]
  have hmod : ((6 * (2 * k + 1) * (k - 1).factorial * (2 * k).factorial : ℕ) :
      ZMod (5 * k + 3)) =
      ((2 * k * (k - 1).factorial * (2 * k).factorial : ℕ) : ZMod (5 * k + 3)) := by
    have hnat : 6 * (2 * k + 1) * (k - 1).factorial * (2 * k).factorial =
        2 * k * (k - 1).factorial * (2 * k).factorial +
        (5 * k + 3) * (2 * (k - 1).factorial * (2 * k).factorial) := by ring
    have hz : ((5 * k + 3 : ℕ) : ZMod (5 * k + 3)) = 0 := ZMod.natCast_self _
    rw [hnat, Nat.cast_add, Nat.cast_mul (5 * k + 3), hz, zero_mul, add_zero]
  rw [hmod]
  push_cast
  ring

end OMA.S_arxiv_2109_14852

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2109_14852.main) := by
  intro H
  obtain ⟨B, hB⟩ := H 1 5 (by norm_num) (by norm_num)
  obtain ⟨p, hpgt, hpprime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max B 30) (by norm_num : (5 : ℕ) ≠ 0)
      (by norm_num : Nat.Coprime 3 5)
  have hgtB : p > B := lt_of_le_of_lt (le_max_left B 30) hpgt
  have hgt30 : p > 30 := lt_of_le_of_lt (le_max_right B 30) hpgt
  have hrem : p % 5 = 3 := by
    change p % 5 = 3 % 5 at hmod
    omega
  have hcop : p.Coprime (1 * 5) := by
    rw [one_mul]
    exact hpprime.coprime_iff_not_dvd.mpr fun hdvd => by
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega
  have hne := hB p hgtB hpprime hcop 2 (by norm_num) (by norm_num)
    (by norm_num) (by omega) 0 (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num)
  have ht : p * 0 / 1 = 0 := by simp
  rw [ht] at hne
  have hk : p = 5 * (p / 5) + 3 := by omega
  have hk1 : 1 ≤ p / 5 := by omega
  have hz := OMA.S_arxiv_2109_14852.hasse_zero_of_mod3 (p / 5) hk1
  rw [← hk] at hz
  exact hne hz
