import OMAStatements.S_arxiv_2207_08507
import Mathlib

private theorem iter {F : Type} [Field F] (a b : F) (n : ℕ) (x : F) :
    (fun y => a * y + b)^[n] x = a ^ n * x + b * ∑ i ∈ Finset.range n, a ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Finset.sum_range_succ']
    have e : ∑ i ∈ Finset.range n, a ^ (i + 1) = a * ∑ i ∈ Finset.range n, a ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [e]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08507.main := by
  intro F _ _ _ hF a b ha hsq hne S hS hfix
  let h : F → F := fun y => a * y + b
  have hmem : ∀ x ∈ S, h x ∈ S := by
    intro x hx
    rw [← hfix]
    exact Finset.mem_image_of_mem _ hx
  let g : Function.End S := fun x => ⟨h x.val, hmem x.val x.2⟩
  have hpow : ∀ n (x : S), (((g ^ n) x : S) : F) = h^[n] x.val := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ]
      exact ih (g x)
  have hcard : Fintype.card S = 17 := by simpa using hS
  have h27 : ((27 : ℕ) : F) = 0 := by
    rw [← hF]; exact FiniteField.cast_card_eq_zero F
  have h3 : (3 : F) = 0 := by
    have : (3 : F) ^ 3 = 0 := by
      have e : ((27 : ℕ) : F) = (3 : F) ^ 3 := by norm_num
      rw [← e]; exact h27
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  by_cases ha1 : a = 1
  · have hb : b ≠ 0 := by
      rcases hne with h' | h'
      · exact absurd ha1 h'
      · exact h'
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have hg3 : g ^ 3 ^ 1 = 1 := by
      funext x
      apply Subtype.ext
      rw [pow_one, hpow, iter]
      simp only [ha1, one_pow, one_mul, Finset.sum_range_succ, Finset.sum_range_zero]
      show x.val + b * (0 + 1 + 1 + 1) = x.val
      have : (0 : F) + 1 + 1 + 1 = 3 := by norm_num
      rw [this, h3, mul_zero, add_zero]
    have hmod := Equiv.Perm.card_fixedPoints_modEq hg3
    have hempty : Fintype.card (Function.fixedPoints g) = 0 := by
      rw [Fintype.card_eq_zero_iff]
      constructor
      rintro ⟨x, hx⟩
      have hx' : h x.val = x.val := congrArg Subtype.val hx
      apply hb
      have : a * x.val + b = x.val := hx'
      rw [ha1, one_mul] at this
      linear_combination this
    rw [hcard, hempty] at hmod
    exact absurd hmod (by decide)
  · obtain ⟨c, hc⟩ := hsq
    have hc0 : c ≠ 0 := by rintro rfl; apply ha; rw [hc, mul_zero]
    have hc26 : c ^ 26 = 1 := by
      have := FiniteField.pow_card_sub_one_eq_one c hc0
      rwa [hF] at this
    have ha13 : a ^ 13 = 1 := by rw [hc, ← pow_two, ← pow_mul]; exact hc26
    have hgeom : ∑ i ∈ Finset.range 13, a ^ i = 0 := by
      have e := geom_sum_mul a 13
      rw [ha13, sub_self] at e
      exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr ha1)
    have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
    have hg13 : g ^ 13 ^ 1 = 1 := by
      funext x
      apply Subtype.ext
      rw [pow_one, hpow, iter, ha13, hgeom, one_mul, mul_zero, add_zero]
      rfl
    have hmod := Equiv.Perm.card_fixedPoints_modEq hg13
    have hle : Fintype.card (Function.fixedPoints g) ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      have hx' : a * x.val + b = x.val := congrArg Subtype.val hx
      have hy' : a * y.val + b = y.val := congrArg Subtype.val hy
      have hxy : (a - 1) * (x.val - y.val) = 0 := by linear_combination hx' - hy'
      have : x.val - y.val = 0 := (mul_eq_zero.mp hxy).resolve_left (sub_ne_zero.mpr ha1)
      apply Subtype.ext
      exact Subtype.ext (sub_eq_zero.mp this)
    rw [hcard] at hmod
    unfold Nat.ModEq at hmod
    omega
