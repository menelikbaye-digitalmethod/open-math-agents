import OMAStatements.S_mo_382730
import Mathlib

private def encode (p : ℕ × ℕ) : Bool × ℕ × ℕ :=
  if p.1 ≤ p.2 then (true, p.1, p.2 % 256) else (false, p.2, p.1 % 256)

theorem OMA.solution : type_of% @OMA.S_mo_382730.main := by
  intro N a b α hN _ hα hab hsum S good
  have npos : (0:ℝ) < N := by exact_mod_cast hN
  have hr : (N:ℝ)^α ≤ (N:ℝ)^2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ N by exact_mod_cast hN) hα.le
  have hab' : (a:ℝ)+b < 2*N := by exact_mod_cast hsum
  have sumsq : (a:ℝ)^2 + (b:ℝ)^2 ≤ ((a:ℝ)+b)^2 := by nlinarith [show 0 ≤ (a:ℝ)*b by positivity]
  have small (p : ℕ × ℕ) (hp : p ∈ S) : p.1 < 3*N ∧ p.2 < 3*N := by
    have hs := ((abs_lt.mp (good p hp).2.2.1).2).trans_le hr
    have ht := pow_le_pow_left₀ (by positivity : 0 ≤ (a:ℝ)+b) hab'.le 2
    constructor <;> by_contra! h
    · have hh : 3*(N:ℝ) ≤ p.1 := by exact_mod_cast h
      nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 3*(N:ℝ)) hh 2, sq_nonneg (p.2:ℝ)]
    · have hh : 3*(N:ℝ) ≤ p.2 := by exact_mod_cast h
      nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ 3*(N:ℝ)) hh 2, sq_nonneg (p.1:ℝ)]
  by_cases low : N ≤ 256
  · have sub : S ⊆ Finset.range (3*N) ×ˢ Finset.range (3*N) :=
      fun p hp => Finset.mem_product.mpr ⟨Finset.mem_range.mpr (small p hp).1, Finset.mem_range.mpr (small p hp).2⟩
    calc
      S.card ≤ _ := Finset.card_le_card sub
      _ = (3*N)*(3*N) := by simp
      _ ≤ 2304*N := by nlinarith [Nat.mul_le_mul_right N low]
  have large : (256:ℝ) ≤ N := by exact_mod_cast (show 256 ≤ N by omega)
  let V := (a:ℝ)^3 + (b:ℝ)^3
  have half (u : ℕ) (hu : (a:ℝ) ≤ u) (hv : (b:ℝ) ≤ u) : (N:ℝ) ≤ 4*u := by linarith
  have baseline : (N:ℝ)^3 ≤ 64*V := by
    by_cases h : a ≤ b
    · have hh := half b (by exact_mod_cast h) le_rfl
      have ht := pow_le_pow_left₀ npos.le hh 3
      dsimp [V]; nlinarith [show (0:ℝ) ≤ (a:ℝ)^3 by positivity]
    · have hh := half a le_rfl (by exact_mod_cast (show b ≤ a by omega))
      have ht := pow_le_pow_left₀ npos.le hh 3
      dsimp [V]; nlinarith [show (0:ℝ) ≤ (b:ℝ)^3 by positivity]
  have big (i j : ℕ) (hij : i ≤ j) (h : |(i:ℝ)^3 + (j:ℝ)^3 - V| < (N:ℝ)^α) :
      (N:ℝ) ≤ 8*j := by
    have hh := (abs_lt.mp h).1
    have hc := pow_le_pow_left₀ (by positivity : 0 ≤ (i:ℝ)) (show (i:ℝ) ≤ j by exact_mod_cast hij) 3
    by_contra! hn
    have hg := pow_le_pow_left₀ (by positivity : 0 ≤ 8*(j:ℝ)) hn.le 3
    nlinarith [mul_nonneg (sq_nonneg (N:ℝ)) (sub_nonneg.mpr large)]
  have gap (i j k : ℕ) (hij : i ≤ j) (gap : j+256 ≤ k)
      (hj : |(i:ℝ)^3 + (j:ℝ)^3 - V| < (N:ℝ)^α)
      (hk : |(i:ℝ)^3 + (k:ℝ)^3 - V| < (N:ℝ)^α) : False := by
    have hh := pow_le_pow_left₀ npos.le (big i j hij hj) 2
    have ht := pow_le_pow_left₀ (by positivity : 0 ≤ (j:ℝ)+256)
      (show (j:ℝ)+256 ≤ k by exact_mod_cast gap) 3
    have h₁ := (abs_lt.mp hk).2
    have h₂ := (abs_lt.mp hj).1
    nlinarith [sq_nonneg (j:ℝ), show (0:ℝ) ≤ j by positivity]
  have unique (i j k : ℕ) (hj : i ≤ j) (hk : i ≤ k) (hm : j%256 = k%256)
      (x : |(i:ℝ)^3 + (j:ℝ)^3 - V| < (N:ℝ)^α)
      (y : |(i:ℝ)^3 + (k:ℝ)^3 - V| < (N:ℝ)^α) : j = k := by
    by_contra hn
    rcases (show j+256 ≤ k ∨ k+256 ≤ j by omega) with h|h
    · exact gap i j k hj h x y
    · exact gap i k j hk h y x
  let T := (Finset.univ : Finset Bool) ×ˢ (Finset.range (3*N) ×ˢ Finset.range 256)
  have mapTo : Set.MapsTo encode (S : Set _) (T : Set _) := by
    intro p hp
    have hh := small p hp
    by_cases h : p.1 ≤ p.2 <;> simp [encode, T, h, hh.1, hh.2, Nat.mod_lt _ (by decide : 0 < 256)]
  have inj : (S : Set _).InjOn encode := by
    rintro ⟨i,j⟩ hp ⟨k,l⟩ hq eq
    have x := (good _ hp).2.2.2
    have y := (good _ hq).2.2.2
    change |(i:ℝ)^3 + (j:ℝ)^3 - V| < (N:ℝ)^α at x
    change |(k:ℝ)^3 + (l:ℝ)^3 - V| < (N:ℝ)^α at y
    by_cases h : i ≤ j <;> by_cases t : k ≤ l <;> simp [encode, h, t] at eq
    · obtain ⟨rfl,hm⟩ := eq
      exact Prod.ext rfl (unique i j l h t hm x y)
    · obtain ⟨rfl,hm⟩ := eq
      exact Prod.ext (unique j i k (by omega) (by omega) hm
        (by rwa [add_comm] at x) (by rwa [add_comm] at y)) rfl
  calc
    S.card ≤ T.card := Finset.card_le_card_of_injOn encode mapTo inj
    _ ≤ 2304*N := by simp [T]; omega
