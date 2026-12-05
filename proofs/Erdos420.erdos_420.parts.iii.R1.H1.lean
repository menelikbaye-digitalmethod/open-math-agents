import OMAReductions.R_Erdos420_erdos_420_parts_iii_R1

namespace Racer420
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem sigmaProd (n : ℕ) : (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (n.factorial.factorization p+1))
    = σ 0 n.factorial := by
  have e : (Finset.Icc 1 n).filter Nat.Prime = n.factorial.primeFactors := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Icc,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_,hle⟩,hp⟩
      exact ⟨hp,hp.dvd_factorial.mpr hle,Nat.factorial_ne_zero n⟩
    · rintro ⟨hp,hd,_⟩
      exact ⟨⟨hp.one_le,hp.dvd_factorial.mp hd⟩,hp⟩
  rw [e,ArithmeticFunction.sigma_zero_apply,Nat.card_divisors (Nat.factorial_ne_zero _)]

theorem between {x y : ℝ} (hx : 0  ≤  x) (hxy : x < y) :
    ∃ a b : ℕ, 0 < b ∧ x < (a:ℝ)/b ∧ (a:ℝ)/b < y := by
  obtain ⟨q,hl,hr⟩ := exists_rat_btwn hxy
  have hq : (0:ℚ) ≤ q := by exact_mod_cast (hx.trans hl.le)
  have hn : 0  ≤  q.num := Rat.num_nonneg.mpr hq
  have e : ((q.num.toNat:ℕ):ℝ)/(q.den:ℝ) = (q:ℝ) := by
    rw [Rat.cast_def, ←Int.cast_natCast,Int.toNat_of_nonneg hn]
  exact ⟨q.num.toNat,q.den,q.den_pos,by rwa [e],by rwa [e]⟩
end Racer420

open Filter ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_iii_R1.H1 := by
  intro hypo f mono cap grow x hx
  change 1 < x at hx
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨a,b,hb,la,ax⟩ := Racer420.between (le_trans zero_le_one (le_max_left 1 (x-ε)))
    (max_lt hx (by linarith : x-ε<x))
  obtain ⟨c,d,hd,xc,cr⟩ := Racer420.between (by linarith : 0 ≤ x) (by linarith : x<x+ε)
  let g : ℕ → ℕ := fun n => ⌊f n⌋₊
  have g0 : g 0 = 0 := Nat.floor_eq_zero.mpr (by have := cap 0; simp at this; linarith)
  have gm : Monotone g := fun i j hij => Nat.floor_mono (mono hij)
  have gh (n : ℕ) (hn : 1 ≤ n) : Real.exp (g n:ℝ)  ≤  (n:ℝ) := by
    have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    by_cases hf : 0 ≤ f n
    · exact (Real.exp_le_exp.mpr ((Nat.floor_le hf).trans (cap n))).trans_eq (Real.exp_log nn)
    · have z : g n = 0 := Nat.floor_eq_zero.mpr (by linarith)
      simpa [z] using (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have gg (M : ℕ) : ∃ N : ℕ, ∀ n≥N, M ≤ g n := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_atTop.1 grow) (M:ℝ))
    exact ⟨N,fun n hn => Nat.le_floor (hN n hn)⟩
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have ba : b ≤ a := by
    have h := (lt_div_iff₀ hb').mp ((le_max_left 1 (x-ε)).trans_lt la)
    exact_mod_cast (by simpa using h.le : (b:ℝ) ≤ a)
  have ac : a*d < c*b := by exact_mod_cast (div_lt_div_iff₀ hb' hd').mp (ax.trans xc)
  obtain ⟨n,lo,hi⟩ := hypo g g0 gm gh gg a b c d hb hd ba ac
  simp only [Racer420.sigmaProd] at lo hi
  have vd : 0 < σ 0 n.factorial := by
    rw [ArithmeticFunction.sigma_zero_apply]
    exact Finset.card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr (Nat.factorial_ne_zero n)⟩
  have vd' : (0:ℝ)<(σ 0 n.factorial:ℕ) := by exact_mod_cast vd
  have L : (a:ℝ)/b < Erdos420.F f n := by
    apply (div_lt_div_iff₀ hb' vd').mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using lo :
      a*(σ 0 n.factorial)<(σ 0 (n+g n).factorial)*b)
  have R : Erdos420.F f n < (c:ℝ)/d := by
    apply (div_lt_div_iff₀ vd' hd').mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using hi :
      (σ 0 (n+g n).factorial)*d < c*(σ 0 n.factorial))
  refine ⟨Erdos420.F f n,⟨n,rfl⟩,?_⟩
  have left := (le_max_right 1 (x-ε)).trans_lt (la.trans L)
  have right := R.trans cr
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith
