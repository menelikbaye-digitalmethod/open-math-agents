import OMAStatements.S_mo_62543
import Mathlib
open OMA.S_mo_62543
noncomputable section
private theorem geom (x y : ℝ) :
    (∃ a b : ℝ, a^2+b^2=1 ∧ x=2*a+2*a^2-1 ∧ y=2*b-2*a*b) ↔
    (y^2+x^2+12*x+9)^2=4*(2*x+3)^3 := by
  constructor
  · rintro ⟨a,b,h,rfl,rfl⟩
    have hy : (2*b-2*a*b)^2 = 4*(1-a)^2*(1-a^2) := by
      calc
        _ = 4*(1-a)^2*b^2 := by ring
        _ = _ := by rw [show b^2=1-a^2 by linarith]
    rw [hy, show 2*(2*a+2*a^2-1)+3 = (2*a+1)^2 by ring,
      show 4*(1-a)^2*(1-a^2)+(2*a+2*a^2-1)^2+12*(2*a+2*a^2-1)+9 = 2*(2*a+1)^3 by ring]
    ring
  · intro h
    let d := 2*x+3
    let s := y^2+x^2+12*x+9
    change s^2 = 4*d^3 at h
    have ht : ∃ t : ℝ, t^2=d ∧ s=2*t^3 := by
      by_cases hd : d=0
      · have hs : s^2=0 := by simpa [hd] using h
        refine ⟨0, by simp [hd], ?_⟩
        nlinarith
      · have hn : 2*d ≠ 0 := mul_ne_zero (by norm_num) hd
        have ht' : (s/(2*d))^2=d := by
          apply (div_pow s (2*d) 2 ▸ (div_eq_iff (pow_ne_zero 2 hn))).2
          calc
            s^2 = 4*d^3 := h
            _ = d*(2*d)^2 := by ring
        refine ⟨s/(2*d), ht', ?_⟩
        rw [pow_succ, ht']
        field_simp
    obtain ⟨t, ht, hs⟩ := ht
    let a := (t-1)/2
    have hta : t=2*a+1 := by dsimp [a]; ring
    have hx : x=2*a+2*a^2-1 := by dsimp [d] at ht; rw [hta] at ht; nlinarith
    have hy : y^2 = 4*(1-a)^2*(1-a^2) := by
      dsimp [s] at hs
      rw [hta, hx] at hs
      linear_combination hs
    by_cases ha : a=1
    · have hyy : y^2=0 := by simpa [ha] using hy
      refine ⟨a,0,by simp [ha],hx,?_⟩
      nlinarith
    · have hn : 2*(1-a) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr (Ne.symm ha))
      let b := y/(2*(1-a))
      have hb : b^2 = 1-a^2 := by
        dsimp [b]
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hn), hy]
        ring
      refine ⟨a,b,by linarith,hx,?_⟩
      calc
        y = b*(2*(1-a)) := by dsimp [b]; rw [div_mul_cancel₀ _ hn]
        _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_mo_62543.main := by
  have mem : ∀ f : R, f ∈ vanishingIdeal ↔ ∀ p ∈ deltoid, MvPolynomial.eval p f = 0 := by
    intro f
    simp only [vanishingIdeal, Ideal.mem_iInf, RingHom.mem_ker]
    exact Subtype.forall
  have zeros : ∀ p, p ∈ deltoid ↔ MvPolynomial.eval p quartic = 0 := by
    intro p
    change (∃ a b : ℝ, a^2+b^2=1 ∧ p 0=2*a+2*a^2-1 ∧ p 1=2*b-2*a*b) ↔ _
    rw [geom]
    simp [quartic]
    constructor <;> intro h <;> linear_combination h
  refine ⟨mem, zeros, (mem _).mpr fun p hp => (zeros p).mp hp, ?_, ?_⟩
  · intro h
    have he := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℝ))) h
    simp only [quartic, map_sub, map_add, map_mul, map_pow, MvPolynomial.eval_X, map_ofNat, map_zero] at he
    norm_num at he
  · intro h
    have hone : (1 : R) ∈ vanishingIdeal := by rw [h]; trivial
    have hh := (mem 1).mp hone (fun i => if i = 0 then 3 else 0)
    have hp : (fun i : Fin 2 => if i = 0 then (3 : ℝ) else 0) ∈ deltoid := by
      refine ⟨1,0,?_,?_,?_⟩ <;> norm_num
    simpa using hh hp
end
