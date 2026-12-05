
import OMAStatements.S_oeis_a069202
import Mathlib.Tactic

/-!
Reduction of A069202 to the two same-parity cases.

`main` proves the mixed-parity case: a seed with one odd and one even term reaches
an odd-odd pair within two terms, so its growth limit equals that of that odd-odd seed
(by `s_tail` and a shift of the index).  The two remaining parity classes are H1 and H2.
-/

namespace OMA.R_oeis_a069202_R1

open Filter Topology Real OMA.S_oeis_a069202

/-- The growth conjecture for two odd seed terms. -/
def H1 : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → x ≠ y → Odd x → Odd y →
    Tendsto (fun n : ℕ => Real.log (s x y n) / n) atTop (𝓝 (1 / 4))

/-- The growth conjecture for two even seed terms. -/
def H2 : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → x ≠ y → Even x → Even y →
    Tendsto (fun n : ℕ => Real.log (s x y n) / n) atTop (𝓝 (1 / 4))

lemma s_pos {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : ∀ n, 0 < s x y n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | k
    · simpa [s] using hx
    · simpa [s] using hy
    · have hk1 : 0 < s x y (k + 1) := ih (k + 1) (by omega)
      have hk : 0 < s x y k := ih k (by omega)
      simp only [s]
      split_ifs with hp
      · exact Nat.div_pos (by omega) (by norm_num)
      · omega

lemma s_ne {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    ∀ n, s x y n ≠ s x y (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | k
    · simpa [s] using hxy
    · have hk : s x y k ≠ s x y (k + 1) := ih k (by omega)
      have hp0 : 0 < s x y k := s_pos hx hy k
      have hp1 : 0 < s x y (k + 1) := s_pos hx hy (k + 1)
      simp only [s]
      split_ifs with hp
      · intro heq
        have heven : Even (s x y (k + 1) + s x y k) := by
          rcases Nat.even_or_odd (s x y (k + 1)) with hb | hb
          · have ha : Even (s x y k) := by
              rw [Nat.even_iff] at hb ⊢
              omega
            exact hb.add ha
          · have ha : Odd (s x y k) := by
              rw [Nat.odd_iff] at hb ⊢
              omega
            exact hb.add_odd ha
        have hmul : 2 * ((s x y (k + 1) + s x y k) / 2) = s x y (k + 1) + s x y k := by
          have hd := Nat.div_mul_cancel (even_iff_two_dvd.mp heven)
          omega
        omega
      · intro heq
        omega

lemma s_unique {a b : ℕ} {v : ℕ → ℕ} (h0 : v 0 = a) (h1 : v 1 = b)
    (hrec : ∀ n, v (n + 2) = if v (n + 1) % 2 = v n % 2 then (v (n + 1) + v n) / 2
      else v (n + 1) + v n) :
    ∀ n, v n = s a b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | k
    · rw [h0]; rfl
    · rw [h1]; rfl
    · rw [hrec k, ih (k + 1) (by omega), ih k (by omega)]
      rfl

lemma s_tail (x y N : ℕ) :
    ∀ m, s (s x y N) (s x y (N + 1)) m = s x y (N + m) := by
  have h := s_unique (a := s x y N) (b := s x y (N + 1)) (v := fun m => s x y (N + m))
    rfl rfl (by intro m; rfl)
  intro m
  exact (h m).symm

lemma tendsto_shift {u : ℕ → ℝ} {L : ℝ} (N : ℕ)
    (h : Tendsto (fun m : ℕ => u (N + m) / (m : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => u n / (n : ℝ)) atTop (𝓝 L) := by
  have hm : Tendsto (fun m : ℕ => ((m : ℝ)) / ((m : ℝ) + (N : ℝ))) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (N : ℝ)
  have h2 : Tendsto (fun m : ℕ =>
      (u (N + m) / (m : ℝ)) * ((m : ℝ) / ((m : ℝ) + (N : ℝ)))) atTop (𝓝 (L * 1)) :=
    h.mul hm
  rw [mul_one] at h2
  have h3 : Tendsto (fun m : ℕ => u (N + m) / ((m : ℝ) + (N : ℝ))) atTop (𝓝 L) := by
    refine h2.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with m hm0
    have hm0' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
    have hmN : (m : ℝ) + (N : ℝ) ≠ 0 := by positivity
    field_simp
  have h4 : Tendsto (fun m : ℕ => u (m + N) / ((m + N : ℕ) : ℝ)) atTop (𝓝 L) := by
    simpa [Nat.add_comm, Nat.cast_add, add_comm] using h3
  exact (tendsto_add_atTop_iff_nat (k := N)).mp h4

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069202.main := by
  intro h1 h2 x y hx hy hxy
  rcases Nat.even_or_odd x with hxe | hxo <;> rcases Nat.even_or_odd y with hye | hyo
  · exact h2 x y hx hy hxy hxe hye
  · -- x even, y odd
    have h1s : s x y 1 = y := rfl
    have h2s : s x y 2 = y + x := by
      have hcond : ¬ (y % 2 = x % 2) := by
        rw [Nat.even_iff] at hxe
        rw [Nat.odd_iff] at hyo
        omega
      have h : s x y 2 = (if y % 2 = x % 2 then (y + x) / 2 else y + x) := rfl
      rw [h, if_neg hcond]
    have hoa : Odd (s x y 1) := by rw [h1s]; exact hyo
    have hob : Odd (s x y 2) := by
      rw [h2s]
      exact Odd.add_even hyo hxe
    have hpa : 0 < s x y 1 := s_pos hx hy 1
    have hpb : 0 < s x y 2 := s_pos hx hy 2
    have hne : s x y 1 ≠ s x y 2 := s_ne hx hy hxy 1
    have hlim := h1 (s x y 1) (s x y 2) hpa hpb hne hoa hob
    have hlim' : Tendsto (fun n : ℕ => Real.log (s x y (1 + n)) / n) atTop (𝓝 (1 / 4)) := by
      simpa [s_tail] using hlim
    exact tendsto_shift 1 hlim'
  · -- x odd, y even
    have h1s : s x y 1 = y := rfl
    have h2s : s x y 2 = y + x := by
      have hcond : ¬ (y % 2 = x % 2) := by
        rw [Nat.odd_iff] at hxo
        rw [Nat.even_iff] at hye
        omega
      have h : s x y 2 = (if y % 2 = x % 2 then (y + x) / 2 else y + x) := rfl
      rw [h, if_neg hcond]
    have h3s : s x y 3 = s x y 2 + s x y 1 := by
      have hcond : ¬ (s x y 2 % 2 = s x y 1 % 2) := by
        rw [h1s, h2s]
        rw [Nat.odd_iff] at hxo
        rw [Nat.even_iff] at hye
        omega
      have h : s x y 3 = (if s x y 2 % 2 = s x y 1 % 2 then
          (s x y 2 + s x y 1) / 2 else s x y 2 + s x y 1) := rfl
      rw [h, if_neg hcond]
    have hoa : Odd (s x y 2) := by
      rw [h2s]; exact Even.add_odd hye hxo
    have h1e : Even (s x y 1) := by rw [h1s]; exact hye
    have hob : Odd (s x y 3) := by
      rw [h3s]
      exact Odd.add_even hoa h1e
    have hpa : 0 < s x y 2 := s_pos hx hy 2
    have hpb : 0 < s x y 3 := s_pos hx hy 3
    have hne : s x y 2 ≠ s x y 3 := s_ne hx hy hxy 2
    have hlim := h1 (s x y 2) (s x y 3) hpa hpb hne hoa hob
    have hlim' : Tendsto (fun n : ℕ => Real.log (s x y (2 + n)) / n) atTop (𝓝 (1 / 4)) := by
      simpa [s_tail] using hlim
    exact tendsto_shift 2 hlim'
  · exact h1 x y hx hy hxy hxo hyo

end OMA.R_oeis_a069202_R1
