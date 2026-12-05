import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
import Mathlib
/-! The periodized scalar charts are real and nonnegative. Two applications of Cauchy–Schwarz give many shifts with correlated quadruples. -/
open Finset
open scoped BigOperators

namespace Parallelogram

variable {G : Type*} [Fintype G] [AddCommGroup G]

private lemma mean_sq {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (𝔼 i, f i)^2 ≤ 𝔼 i, (f i)^2 := by
  simpa using expect_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1 : ℝ)) f

/-- Reversing the order of three averages preserves the result. -/
private lemma reverse_three {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → ℝ) :
    (𝔼 a, 𝔼 b, 𝔼 c, f a b c) = 𝔼 c, 𝔼 b, 𝔼 a, f a b c := by
  calc
    _ = 𝔼 a, 𝔼 c, 𝔼 b, f a b c :=
      expect_congr rfl fun a _ => expect_comm _ _ _
    _ = 𝔼 c, 𝔼 a, 𝔼 b, f a b c := expect_comm _ _ _
    _ = _ := expect_congr rfl fun c _ => expect_comm _ _ _

/-- The four-factor average associated with the translation
`(a,x) ↦ (a-s,x+s)` dominates the fourth power of the mean. -/
theorem fourth_power_le (W : G → G → ℝ) :
    (𝔼 a, 𝔼 x, W a x)^4 ≤
      𝔼 s, 𝔼 a, 𝔼 b, 𝔼 x, W a x * W (a-s) (x+s) * (W b x * W (b-s) (x+s)) := by
  let F (u x : G) := W (u-x) x
  let D (s x : G) := 𝔼 a, W a x * W (a-s) (x+s)
  have hmean : (𝔼 u, 𝔼 x, F u x) = 𝔼 a, 𝔼 x, W a x := by
    calc
      _ = 𝔼 x, 𝔼 u, F u x := expect_comm _ _ _
      _ = 𝔼 x, 𝔼 a, W a x := expect_congr rfl fun x _ =>
        Fintype.expect_equiv (Equiv.subRight x) _ _ fun _ => rfl
      _ = _ := expect_comm _ _ _
  have hD (s x : G) : D s x = 𝔼 u, F u x * F u (x+s) := by
    symm
    apply Fintype.expect_equiv (Equiv.subRight x)
    intro u
    simp only [F, Equiv.subRight_apply, sub_sub]
  have henergy : (𝔼 s, 𝔼 x, D s x) = 𝔼 u, (𝔼 x, F u x)^2 := by
    simp_rw [hD]
    rw [reverse_three]
    apply expect_congr rfl
    intro u _
    rw [sq, Fintype.expect_mul_expect]
    refine expect_congr rfl fun x _ => ?_
    exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ => rfl
  have first : (𝔼 a, 𝔼 x, W a x)^2 ≤ 𝔼 s, 𝔼 x, D s x := by
    rw [← hmean, henergy]
    exact mean_sq _
  have second : (𝔼 s, 𝔼 x, D s x)^2 ≤ 𝔼 s, 𝔼 x, (D s x)^2 :=
    (mean_sq _).trans (expect_le_expect fun s _ => mean_sq _)
  calc
    _ = ((𝔼 a, 𝔼 x, W a x)^2)^2 := by ring
    _ ≤ (𝔼 s, 𝔼 x, D s x)^2 := pow_le_pow_left₀ (sq_nonneg _) first 2
    _ ≤ _ := second
    _ = 𝔼 s, 𝔼 a, 𝔼 b, 𝔼 x, W a x * W (a-s) (x+s) * (W b x * W (b-s) (x+s)) := by
      refine expect_congr rfl fun s _ => ?_
      simp only [D, sq, Fintype.expect_mul_expect]
      calc
        _ = 𝔼 a, 𝔼 x, 𝔼 b, W a x * W (a-s) (x+s) * (W b x * W (b-s) (x+s)) :=
          expect_comm _ _ _
        _ = _ := expect_congr rfl fun a _ => expect_comm _ _ _


private lemma many_large {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ)
    (hu : ∀ i, f i ≤ 1) {t : ℝ} (ht : 0 ≤ t) (h : 2*t ≤ 𝔼 i, f i) :
    ∃ T : Finset I, t * Fintype.card I ≤ T.card ∧ ∀ i ∈ T, t ≤ f i := by
  classical
  let T := univ.filter fun i => t ≤ f i
  have hbound : (𝔼 i, f i) ≤ 𝔼 i, (t + if i ∈ T then (1 : ℝ) else 0) := by
    apply expect_le_expect
    intro i _
    by_cases hi : i ∈ T
    · simp only [hi, if_true]
      linarith [hu i]
    · simp only [hi, if_false, add_zero]
      exact le_of_not_ge (by simpa [T] using hi)
  have hind : (𝔼 i : I, if i ∈ T then (1 : ℝ) else 0) =
      (T.card : ℝ) / Fintype.card I := by
    rw [Fintype.expect_eq_sum_div_card]
    simp
  rw [expect_add_distrib, Fintype.expect_const, hind] at hbound
  refine ⟨T, (le_div_iff₀ (by exact_mod_cast Fintype.card_pos : 0 < (Fintype.card I : ℝ))).mp
    (by linarith), ?_⟩
  intro i hi
  simpa [T] using hi

private lemma mean_pair {I J : Type*} [Fintype I] [Fintype J] (f : I × J → ℝ) :
    (𝔼 z, f z) = 𝔼 i, 𝔼 j, f (i,j) := by
  simpa only [univ_product_univ] using expect_product (univ : Finset I) (univ : Finset J) f

/-- A function supported above a set of shifts, with values in [0,1] and mean at least
δ, has at least δ⁴ |G|³ / 2 supported triples with correlation at least δ⁴ / 2. -/
theorem popular_triples (H : Finset G) (W : G → G → ℝ)
    (hw : ∀ h x, W h x ∈ Set.Icc 0 1)
    (hz : ∀ h ∉ H, ∀ x, W h x = 0) {δ : ℝ} (hδ : 0 < δ) (hm : δ ≤ 𝔼 h, 𝔼 x, W h x) :
    ∃ T : Finset (G × G × G), δ^4/2 * (Fintype.card G : ℝ)^3 ≤ T.card ∧
      ∀ z ∈ T, z.2.1 ∈ H ∧ z.2.1-z.1 ∈ H ∧ z.2.2 ∈ H ∧ z.2.2-z.1 ∈ H ∧
        δ^4/2 ≤ 𝔼 x, W z.2.1 x * W (z.2.1-z.1) (x+z.1) *
          (W z.2.2 x * W (z.2.2-z.1) (x+z.1)) := by
  classical
  let C (z : G × G × G) := 𝔼 x, W z.2.1 x * W (z.2.1-z.1) (x+z.1) *
      (W z.2.2 x * W (z.2.2-z.1) (x+z.1))
  have hf : δ^4 ≤ 𝔼 z, C z := by
    rw [mean_pair]
    simp_rw [mean_pair (fun z : G × G => C (_,z))]
    exact (pow_le_pow_left₀ hδ.le hm _).trans (fourth_power_le W)
  have hu (z) : C z ≤ 1 := by
    apply expect_le univ_nonempty
    intro x _
    have hp (a b y z : G) : W a y * W b z ≤ 1 :=
      mul_le_one₀ (hw _ _).2 (hw _ _).1 (hw _ _).2
    exact mul_le_one₀ (hp ..) (mul_nonneg (hw _ _).1 (hw _ _).1) (hp ..)
  obtain ⟨T, hT, hgood⟩ := many_large C hu (t := δ^4/2) (by positivity) (by linarith)
  refine ⟨T, ?_, ?_⟩
  · simpa [Fintype.card_prod, pow_succ, mul_assoc] using hT
  · intro z hzT
    have hg := hgood z hzT
    have hc : 0 < C z := lt_of_lt_of_le (by positivity : 0 < δ^4/2) hg
    refine ⟨?_, ?_, ?_, ?_, hg⟩ <;> by_contra h <;> simp [C, hz _ h] at hc


/-- Bounded complex derivatives correlated with nonnegative tests on a dense set
of shifts give many triples of correlated tests. -/
theorem derivative_tests {G : Type*} [Fintype G] [AddCommGroup G]
    (f : G → ℂ) (H : Finset G) (g : G → G → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ h ∈ H, ∀ x, g h x ∈ Set.Icc 0 1)
    (hH : ε * Fintype.card G ≤ H.card)
    (hc : ∀ h ∈ H, ε ≤ ‖𝔼 x, f x * star (f (x+h)) * (g h x : ℂ)‖) :
    ∃ T : Finset (G × G × G), ε^8/2 * (Fintype.card G : ℝ)^3 ≤ T.card ∧
      ∀ z ∈ T, z.2.1 ∈ H ∧ z.2.1-z.1 ∈ H ∧ z.2.2 ∈ H ∧ z.2.2-z.1 ∈ H ∧
        ε^8/2 ≤ ‖𝔼 x, star (g z.2.1 x : ℂ) * (g (z.2.1-z.1) (x+z.1) : ℂ) *
          (g z.2.2 x : ℂ) * star (g (z.2.2-z.1) (x+z.1) : ℂ)‖ := by
  classical
  let W (h x : G) : ℝ := if h ∈ H then g h x else 0
  have hw : ∀ h x, W h x ∈ Set.Icc 0 1 := by
    intro h x
    by_cases hh : h ∈ H
    · simpa only [W, if_pos hh] using hg h hh x
    · simp [W, hh]
  have hm (h) (hh : h ∈ H) : ε ≤ 𝔼 x, W h x := by
    apply (hc h hh).trans
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    refine expect_le_expect fun x _ => ?_
    simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg h hh x).1,
      W, if_pos hh]
    calc
      _ ≤ 1 * g h x := mul_le_mul_of_nonneg_right
        (mul_le_one₀ (hf _) (norm_nonneg _) (hf _)) (hg h hh x).1
      _ = _ := one_mul _
  have hcard : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hmean : ε^2 ≤ 𝔼 h, 𝔼 x, W h x := by
    have h₁ : ε ≤ (H.card : ℝ) / Fintype.card G := (le_div_iff₀ hcard).mpr hH
    calc
      _ ≤ ε * ((H.card : ℝ) / Fintype.card G) := by rw [sq]; gcongr
      _ = 𝔼 h : G, if h ∈ H then ε else 0 := by
        have hind : (𝔼 h : G, if h ∈ H then (1 : ℝ) else 0) =
            (H.card : ℝ) / Fintype.card G := by rw [Fintype.expect_eq_sum_div_card]; simp
        rw [← hind, Finset.mul_expect]
        refine expect_congr rfl fun h _ => ?_
        split_ifs <;> simp
      _ ≤ _ := by
        refine expect_le_expect fun h _ => ?_
        by_cases hh : h ∈ H
        · simpa only [if_pos hh] using hm h hh
        · simp [W, hh]
  obtain ⟨T, ht, hgood⟩ := popular_triples H W hw (fun h hh x => by simp [W, hh]) (sq_pos_of_pos hε) hmean
  have he : (ε^2)^4 = ε^8 := by ring
  rw [he] at ht hgood
  refine ⟨T, ht, ?_⟩
  intro z hz
  obtain ⟨ha, hb, hc, hd, hz'⟩ := hgood z hz
  refine ⟨ha, hb, hc, hd, ?_⟩
  simp only [W, if_pos ha, if_pos hb, if_pos hc, if_pos hd] at hz'
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_expect,
    Complex.norm_real, Real.norm_eq_abs]
  apply le_trans ?_ (le_abs_self _)
  simpa only [mul_assoc] using hz'

end Parallelogram

namespace Parallelogram

/-- A triangular periodization of a bump supported in the quarter-cube has at most one
nonzero summand. The center in coordinate i may depend on all preceding lifts. -/
theorem periodized_bump_mem {d : ℕ}
    (center : (i : Fin d) → (Fin i.val → ℤ) → ℝ)
    (φ : (Fin d → ℝ) → ℝ)
    (hφ : ∀ y, φ y ∈ Set.Icc 0 1)
    (hs : ∀ y, φ y ≠ 0 → ∀ i, |y i| ≤ 1/4) :
    (∑' z : Fin d → ℤ, φ (fun i => (z i : ℝ) -
      center i (fun j => z (j.castLE i.isLt.le)))) ∈ Set.Icc 0 1 := by
  classical
  let arg (z : Fin d → ℤ) (i : Fin d) :=
    (z i : ℝ) - center i (fun j => z (j.castLE i.isLt.le))
  change (∑' z, φ (arg z)) ∈ Set.Icc 0 1
  by_cases hall : ∀ z, φ (arg z) = 0
  · simp [hall]
  push Not at hall
  obtain ⟨z, hz⟩ := hall
  have unique (w : Fin d → ℤ) (hw : φ (arg w) ≠ 0) : z = w := by
    have step : ∀ n : ℕ, ∀ i : Fin d, i.val = n → z i = w i := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro i hi
        have prev : (fun j : Fin i.val => z (j.castLE i.isLt.le)) =
            fun j : Fin i.val => w (j.castLE i.isLt.le) := by
          funext j
          exact ih j.val (hi ▸ j.isLt) _ rfl
        have hu := abs_le.mp (hs _ hz i)
        have hv := abs_le.mp (hs _ hw i)
        dsimp only [arg] at hu hv
        rw [prev] at hu
        have h₁ : (z i : ℝ) < w i + 1 := by linarith
        have h₂ : (w i : ℝ) < z i + 1 := by linarith
        have hi₁ : z i < w i + 1 := by exact_mod_cast h₁
        have hi₂ : w i < z i + 1 := by exact_mod_cast h₂
        omega
    exact funext fun i => step i i rfl
  rw [tsum_eq_single z (fun w hw => by
    by_contra h
    exact hw (unique w h).symm)]
  exact hφ _

end Parallelogram

open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

private theorem enlarged_budget (p : ℝ) (k : ℕ) (hp : 2 ≤ p) :
    (p+k)^k ≤ (p + (k+4 : ℕ))^(k+4) ∧
    Real.exp (-(p + (k+4 : ℕ))^(k+4)) ≤ (Real.exp (-(p+k)^k))^8 / 2 := by
  let b : ℝ := p + (k+4 : ℕ)
  have hb : 2 ≤ b := by dsimp [b]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpk : 1 ≤ p + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hY : 1 ≤ (p+k)^k := one_le_pow₀ hpk
  have hmb : (p+k)^k ≤ b^k := by
    apply pow_le_pow_left₀ (by positivity)
    dsimp [b]
    push_cast
    linarith
  have h16 : (16:ℝ) ≤ b^4 := by
    calc (16:ℝ) = (2:ℝ)^4 := by norm_num
         _ ≤ b^4 := pow_le_pow_left₀ (by norm_num) hb _
  have hscale : 16*(p+k)^k ≤ b^(k+4) := by
    rw [pow_add]
    calc
      _ = (p+k)^k * 16 := mul_comm _ _
      _ ≤ b^k * b^4 := mul_le_mul hmb h16 (by norm_num) (by positivity)
  change (p+k)^k ≤ b^(k+4) ∧ Real.exp (-(b^(k+4))) ≤ (Real.exp (-((p+k)^k)))^8 / 2
  refine ⟨by linarith, (le_div_iff₀ (by norm_num)).mpr ?_⟩
  calc
    _ ≤ Real.exp (-(b^(k+4))) * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (1:ℝ)]) (Real.exp_pos _).le
    _ = Real.exp (-(b^(k+4))+1) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((8:ℕ) * (-((p+k)^k))) := by apply Real.exp_le_exp.mpr; norm_num; linarith
    _ = _ := Real.exp_nat_mul _ _

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  classical
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1
  intro A M U Q Q' d hQ
  obtain ⟨k,hk,hyp⟩ := hQ
  refine ⟨k+4, by omega, ?_⟩
  intro n p hp f hf hM
  let y : ℝ := (p+k)^k
  let Y : ℝ := (p+(k+4 : ℕ))^(k+4)
  obtain ⟨hy, hcut⟩ := enlarged_budget p k hp
  change y ≤ Y at hy
  change exp (-Y) ≤ (exp (-y))^8 / 2 at hcut
  have hmono : exp (-Y) ≤ exp (-y) := Real.exp_le_exp.mpr (by linarith)
  obtain ⟨H,hH,he⟩ := hyp n p hp f hf hM
  have existsTest (h : ZMod n) : ∃ g : ZMod n → ℂ,
      h ∈ H → A n (d+2) y g ∧ exp (-y) ≤ ‖𝔼 x, f x * star (f (x+h)) * star (g x)‖ := by
    by_cases hh : h ∈ H
    · obtain ⟨g,hg,hc⟩ := he h hh
      exact ⟨g,fun _ => ⟨hg,hc⟩⟩
    · exact ⟨0,fun hm => (hh hm).elim⟩
  choose g hg using existsTest
  let v (h x : ZMod n) : ℝ := (g h x).re
  have real_test (h) (hh : h ∈ H) (x) :
      g h x = (v h x : ℂ) ∧ v h x ∈ Set.Icc 0 1 := by
    obtain ⟨dim,w,P,b,L,_,_,_,hb,hs,_,_,hrep⟩ := (hg h hh).1
    dsimp only [v]
    rw [hrep]
    simp only [Complex.ofReal_re, true_and]
    exact Parallelogram.periodized_bump_mem
      (fun i z => aeval (Sum.elim (fun _ : Unit => (x.val : ℝ)) (fun j => (z j : ℝ))) (P i)) b hb hs
  have hv (h) (hh : h ∈ H) :
      exp (-y) ≤ ‖𝔼 x, f x * star (f (x+h)) * (v h x : ℂ)‖ := by
    simpa only [fun x => (real_test h hh x).1, Complex.star_def, Complex.conj_ofReal] using (hg h hh).2
  obtain ⟨T, hT, hquad⟩ := Parallelogram.derivative_tests f H v (Real.exp_pos (-y)) hf
    (fun h hh x => (real_test h hh x).2) (by simpa [ZMod.card] using hH) hv
  refine ⟨H,g,T, ?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hmono (by positivity)).trans hH
  · intro h hh
    refine ⟨?_,hmono.trans (hg h hh).2⟩
    obtain ⟨dim,w,P,b,L,hw,ht,hP,hb,hs,hL,hy',hrep⟩ := (hg h hh).1
    exact ⟨dim,w,P,b,L,hw,ht,hP,hb,hs,hL,hy'.trans hy,hrep⟩
  · simp only [ZMod.card] at hT
    exact (mul_le_mul_of_nonneg_right hcut (by positivity)).trans hT
  · intro z hz
    obtain ⟨ha,hb,hc,hd,hbound⟩ := hquad z hz
    refine ⟨ha,hb,hc,hd,?_⟩
    simpa only [fun x => (real_test _ ha x).1, fun x => (real_test _ hb x).1,
      fun x => (real_test _ hc x).1, fun x => (real_test _ hd x).1] using hcut.trans hbound
