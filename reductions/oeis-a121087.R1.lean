import OMAStatements.S_oeis_a121087

-- Credit: @JohannesDav
namespace OMA.R_oeis_a121087_R1
open Finset Filter Topology

/-- Exact conversion between the primitive ordered count and the orbit under the three
integral reflections of the triangle with walls y=0, x=y, and z=x+y. The orbit consists
of the points in every reflection-closed set containing (2,0,3). -/
def H1 : Prop := by
  classical
  let orbit (a b c : ℤ) := ∀ S : ℤ → ℤ → ℤ → Prop, S 2 0 3 →
    (∀ x y z, S x y z → S x (-y) z ∧ S y x z ∧
      S (x+2*(z-x-y)) (y+2*(z-x-y)) (z+2*(z-x-y))) → S a b c
  let count (T : ℕ) := (((Icc (-(T:ℤ)) T ×ˢ Icc (-(T:ℤ)) T) ×ˢ Icc (1:ℤ) T).filter
    fun p => orbit p.1.1 p.1.2 p.2).card
  exact ∀ n : ℕ, 1 ≤ n → count (10^n) = 8 * OMA.S_oeis_a121087.a n + 4

/-- The height asymptotic for the same orbit of the hyperbolic triangle group. -/
def H2 : Prop := by
  classical
  let orbit (a b c : ℤ) := ∀ S : ℤ → ℤ → ℤ → Prop, S 2 0 3 →
    (∀ x y z, S x y z → S x (-y) z ∧ S y x z ∧
      S (x+2*(z-x-y)) (y+2*(z-x-y)) (z+2*(z-x-y))) → S a b c
  let count (T : ℕ) := (((Icc (-(T:ℤ)) T ×ˢ Icc (-(T:ℤ)) T) ×ˢ Icc (1:ℤ) T).filter
    fun p => orbit p.1.1 p.1.2 p.2).card
  exact Tendsto (fun T : ℕ => (count T : ℝ) / T) atTop (𝓝 (4 / Real.sqrt 5))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a121087.main := by
  intro h1 h2
  have hn : Tendsto (fun n : ℕ => 10^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (10:ℕ))
  have hz := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hn
  have H := ((h2.comp hn).sub (tendsto_const_nhds (x := (4:ℝ)) |>.div_atTop hz)).div_const 8
  convert! H.congr' ?_ using 1
  · congr 1
    ring
  filter_upwards [eventually_ge_atTop 1] with n nh
  simp only [Function.comp_apply]
  have he := h1 n nh
  dsimp only at he
  rw [he]
  push_cast
  field_simp
  ring

end OMA.R_oeis_a121087_R1
