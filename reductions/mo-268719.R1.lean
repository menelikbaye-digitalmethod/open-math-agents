import OMAStatements.S_mo_268719
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Tactic

/-!
# The rational-square obstruction from two split finite places

The first hypothesis is a split-prime input. It follows by choosing an odd
prime which splits completely in a normal closure of K(sqrt(a)) and avoids
the support of the fractional ideal of a; see Serre, Topics in Galois Theory,
Lemma 2.1.4. The second hypothesis is simultaneous approximation at two
distinct p-adic embeddings with positivity at the real embeddings.

Source: https://mathoverflow.net/questions/268719
Credit: @YouXiangyu
-/

namespace OMA.R_mo_268719_R1

open scoped Padic

/-- Two different embeddings at the same odd prime, with a square at the
first place and a unit at the second. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (a : K), a ≠ 0 → 1 < Module.finrank ℚ K →
    ∃ p : ℕ, ∃ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
      2 < p ∧ ∃ σ τ : K →ₐ[ℚ] ℚ_[p], σ ≠ τ ∧
        (∃ z : ℚ_[p], z^2 = σ a) ∧ (τ a).valuation = 0

/-- Every nonempty local open set can be reached together with the stated
simultaneous archimedean lower bounds. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K]
    (σ τ : K →ₐ[ℚ] ℚ_[p]), σ ≠ τ → ∀ (a : K) (U : Set (ℚ_[p] × ℚ_[p])),
    IsOpen U → U.Nonempty → ∃ x : K, (σ x,τ x) ∈ U ∧ ∀ e : K →+* ℝ, e a < (e x)^2

section

private theorem near_valuation {p : ℕ} [hp : Fact p.Prime] {x y : ℚ_[p]}
    (hy : y ≠ 0) (h : ‖x-y‖ < ‖y‖) : x ≠ 0 ∧ x.valuation = y.valuation := by
  have he : ‖x‖ = ‖y‖ := by
    have ht := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
    simpa only [sub_add_cancel,max_eq_right h.le] using ht
  have hx : x ≠ 0 := by
    intro hx
    rw [hx,norm_zero] at he
    exact hy (norm_eq_zero.mp he.symm)
  refine ⟨hx,?_⟩
  rw [Padic.norm_eq_zpow_neg_valuation hx,Padic.norm_eq_zpow_neg_valuation hy] at he
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hp1 : (p:ℝ) ≠ 1 := by exact_mod_cast hp.out.ne_one
  have hz := (zpow_right_inj₀ hp0 hp1).mp he
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_268719.main := by
  intro hsplit happ K _ _ _ a ha hall
  by_contra hdeg
  have hbig : 1 < Module.finrank ℚ K := by have := Module.finrank_pos (R:=ℚ) (M:=K); omega
  obtain ⟨p,hp,hloc⟩ := hsplit K a ha hbig
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hp2,σ,τ,hστ,⟨z,hz⟩,hunit⟩ := hloc
  have hza : σ a ≠ 0 := (map_ne_zero σ).mpr ha
  have hta : τ a ≠ 0 := (map_ne_zero τ).mpr ha
  have hnz : z ≠ 0 := by intro h; simp [h] at hz; exact hza hz.symm
  let t := z*(1+(p:ℚ_[p]))
  let L := t^2-σ a
  let R := -τ a
  have hpz : (p:ℚ_[p]) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpu : ((p+2:ℕ):ℚ_[p]) ≠ 0 := by exact_mod_cast (show p+2 ≠0 by omega)
  have hL : L = z^2*(p:ℚ_[p])*((p+2:ℕ):ℚ_[p]) := by
    dsimp [L,t];rw [←hz]; push_cast; ring
  have hLn : L ≠ 0 := by rw [hL]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hnz) hpz) hpu
  have hRn : R ≠ 0 := neg_ne_zero.mpr hta
  have hmod : ¬p ∣ p+2 := by
    intro hd
    have h2 : p ∣ 2 := (Nat.dvd_add_iff_right (dvd_refl p)).mpr hd
    exact (Nat.le_of_dvd (by decide : 0<2) h2).not_gt hp2
  have hLval : L.valuation = 2*z.valuation+1 := by
    rw [hL,Padic.valuation_mul (mul_ne_zero (pow_ne_zero _ hnz) hpz) hpu,
      Padic.valuation_mul (pow_ne_zero _ hnz) hpz,Padic.valuation_pow,
      Padic.valuation_p,Padic.valuation_natCast,padicValNat.eq_zero_of_not_dvd hmod]
    simp
  have hRval : R.valuation = 0 := by
    have he := Padic.valuation_pow (-1 : ℚ_[p]) 2
    norm_num at he
    dsimp [R]
    rw [show -τ a = (-1)*(τ a) by ring,Padic.valuation_mul (by norm_num) hta,hunit]
    omega
  let U : Set (ℚ_[p] × ℚ_[p]) :=
    {u | ‖(u.1^2-σ a)-L‖ < ‖L‖ ∧ ‖(u.2^2-τ a)-R‖ < ‖R‖}
  have hopen : IsOpen U := by
    have h₁ := isOpen_lt (f := fun u : ℚ_[p] × ℚ_[p] => ‖(u.1^2-σ a)-L‖)
      (g := fun _ => ‖L‖) (by fun_prop) continuous_const
    have h₂ := isOpen_lt (f := fun u : ℚ_[p] × ℚ_[p] => ‖(u.2^2-τ a)-R‖)
      (g := fun _ => ‖R‖) (by fun_prop) continuous_const
    exact h₁.inter h₂
  have hnon : U.Nonempty := by
    refine ⟨(t,0),?_⟩
    change ‖(t^2-σ a)-L‖ < ‖L‖ ∧ ‖((0:ℚ_[p])^2-τ a)-R‖ < ‖R‖
    simp [L,R,hLn,hta,t]
  obtain ⟨x,hx,hpos⟩ := happ p K σ τ hστ a U hopen hnon
  obtain ⟨hx1,hx2⟩ := hx
  obtain ⟨hA,hvA⟩ := near_valuation hLn hx1
  obtain ⟨hB,hvB⟩ := near_valuation hRn hx2
  obtain ⟨r,k,hrep⟩ := hall x 1 (Or.inl (by
    intro e
    simpa only [one_pow,mul_one,map_sub,map_pow,sub_pos] using hpos e))
  rw [one_pow,mul_one] at hrep
  have hs := congrArg σ hrep
  have ht' := congrArg τ hrep
  simp only [map_sub,map_pow,map_mul,map_ratCast] at hs ht'
  have hr : (r:ℚ_[p]) ≠ 0 := by intro e;rw [e,zero_mul] at hs; exact hA hs
  have hks : σ k ≠ 0 := by intro e;rw [e,zero_pow (by decide),mul_zero] at hs; exact hA hs
  have hkt : τ k ≠ 0 := by intro e;rw [e,zero_pow (by decide),mul_zero] at ht'; exact hB ht'
  rw [hs,Padic.valuation_mul hr (pow_ne_zero _ hks),Padic.valuation_pow,hLval] at hvA
  rw [ht',Padic.valuation_mul hr (pow_ne_zero _ hkt),Padic.valuation_pow,hRval] at hvB
  omega

end

end OMA.R_mo_268719_R1
