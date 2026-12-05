import OMAStatements.S_mo_175836
import Mathlib

theorem rat_sep_222 (r x : ℚ) (h : r ≠ x) :
    1 / ((r.den : ℚ) * x.den) ≤ |r - x| := by
  have hr : (r.den : ℚ) ≠ 0 := by positivity
  have hx : (x.den : ℚ) ≠ 0 := by positivity
  have key : (r - x) * (r.den * x.den) = ((r.num * x.den - x.num * r.den : ℤ) : ℚ) := by
    push_cast
    have e1 : r * r.den = r.num := Rat.mul_den_eq_num r
    have e2 : x * x.den = x.num := Rat.mul_den_eq_num x
    linear_combination (x.den : ℚ) * e1 - (r.den : ℚ) * e2
  have hne : (r.num * x.den - x.num * r.den : ℤ) ≠ 0 := by
    intro h0
    apply h
    have : (r - x) * (r.den * x.den) = 0 := by rw [key, h0]; simp
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · exact absurd h1 (mul_ne_zero hr hx)
  have h1 : (1 : ℚ) ≤ |((r.num * x.den - x.num * r.den : ℤ) : ℚ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hne
  have hpos : (0 : ℚ) < r.den * x.den := by positivity
  rw [div_le_iff₀ hpos]
  calc (1 : ℚ) ≤ |((r.num * x.den - x.num * r.den : ℤ) : ℚ)| := h1
    _ = |r - x| * (r.den * x.den) := by rw [← key, abs_mul, abs_of_pos hpos]

theorem OMA.solution : type_of% @OMA.S_mo_175836.main := by
  intro n q K m x hq hK hx hN a ha
  obtain ⟨N0, hN0, hN0K, hN0d⟩ := hN
  have hqm : (0 : ℚ) < (q : ℚ) ^ m := by
    have : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
    positivity
  have hKq : (2 * (K : ℚ) ^ 2) < (q : ℚ) ^ m := by exact_mod_cast hK
  have hdenK : ∀ i, (x i).den ≤ K := fun i =>
    (Nat.le_of_dvd hN0 (hN0d i)).trans hN0K
  have hbx : ∀ i, (a i : ℚ) / (q : ℚ) ^ m ≤ x i ∧ x i < (a i : ℚ) / (q : ℚ) ^ m + 1 / (q : ℚ) ^ m := by
    intro i
    rw [ha i]
    constructor
    · rw [div_le_iff₀ hqm, mul_comm]; exact Int.floor_le _
    · rw [← add_div, lt_div_iff₀ hqm, mul_comm]; exact Int.lt_floor_add_one _
  have hsmall : ∀ i, 1 / (q : ℚ) ^ m < 1 / (2 * ((x i).den : ℚ) ^ 2) := by
    intro i
    have hd : (1 : ℚ) ≤ (x i).den := by exact_mod_cast (x i).pos
    have hdK : ((x i).den : ℚ) ≤ K := by exact_mod_cast hdenK i
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨n0, hn0⟩ := Real.exists_rat_eq_convergent (ξ := (((a i : ℚ) / (q : ℚ) ^ m : ℚ) : ℝ))
      (q := x i) (by
        have h1 := hbx i
        have h2 := hsmall i
        have : |((a i : ℚ) / (q : ℚ) ^ m) - x i| < 1 / (2 * ((x i).den : ℚ) ^ 2) := by
          rw [abs_sub_lt_iff]; constructor <;> linarith
        have := (Rat.cast_lt (K := ℝ)).mpr this
        push_cast at this ⊢
        exact this)
    exact ⟨n0, hn0.symm⟩
  · intro r hr h1 h2
    by_contra hne
    have hs := rat_sep_222 r (x i) hne
    have hbxi := hbx i
    have hlt : |r - x i| < 1 / (q : ℚ) ^ m := by
      rw [abs_sub_lt_iff]; constructor <;> linarith
    have hK1 : (1 : ℚ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
    have hdK : ((x i).den : ℚ) ≤ K := by exact_mod_cast hdenK i
    have hrK : (r.den : ℚ) ≤ K := by exact_mod_cast hr
    have hrd : (1 : ℚ) ≤ r.den := by exact_mod_cast r.pos
    have hxd : (1 : ℚ) ≤ (x i).den := by exact_mod_cast (x i).pos
    have h3 : 1 / (q : ℚ) ^ m < 1 / ((r.den : ℚ) * (x i).den) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      nlinarith [mul_le_mul hrK hdK (by linarith) (by linarith)]
    linarith
  · intro N
    have hdvd : N ∣ N0 := Finset.lcm_dvd (fun i _ => hN0d i)
    have hNpos : 0 < N := Nat.pos_of_ne_zero (fun h0 => by
      rw [h0] at hdvd; exact absurd (Nat.eq_zero_of_zero_dvd hdvd) (by omega))
    exact ⟨hNpos, (Nat.le_of_dvd hN0 hdvd).trans hN0K,
      fun i => Finset.dvd_lcm (Finset.mem_univ i), fun M hM => Finset.lcm_dvd (fun i _ => hM i)⟩
