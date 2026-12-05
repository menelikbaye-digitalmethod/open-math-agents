import OMAReductions.R_oeis_a263979_R1
import Mathlib

/-!
For the Gaussian annular sector of Sondow's conjecture, the sign of
(-1/2-t)(3/4-t)^2 at a weighted lattice pair detects the required angle,
where t is the cosine of four times its angle. The cosine coefficients give
the threshold 124/175 for the total mass and 31/200 for the signed sum of the
first three angular moments. Only squares above the original finite cutoff
are used in the angular test.
-/

open Finset
open scoped BigOperators Classical

namespace OMA.R_oeis_a263979_R1_H2_R1

/-- The zero-free rectangle needed at these scales. -/
def H1 : Prop :=
  ∀ z : ℂ, 17/20 < z.re → z.re < 1 → 0 ≤ z.im → z.im ≤ 35 →
    riemannZeta z * DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) z ≠ 0

/-- The upper-right zero-free rectangle supplies a positive constant mode. -/
def H2 : Prop :=
  (∀ z : ℂ, 17/20 < z.re → z.re < 1 → 0 ≤ z.im → z.im ≤ 35 →
    riemannZeta z * DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) z ≠ 0) →
  ∀ Y : ℝ, 10^35 ≤ Y →
  let cap := ⌊Real.sqrt (2*Y)⌋₊
  let S := ((Finset.Icc 1 cap) ×ˢ (Finset.Icc 1 cap)).filter
    (fun v : ℕ × ℕ => (v.1^2+v.2^2).Prime ∧
      Y < ((v.1^2+v.2^2:ℕ):ℝ) ∧ ((v.1^2+v.2^2:ℕ):ℝ) < 2*Y)
  let w := fun v : ℕ × ℕ =>
    let p : ℝ := ((v.1^2+v.2^2:ℕ):ℝ)
    let h := Real.log 2 / 2
    let b : ℝ := 13/2
    let ρ := max 0 (1-(Real.log (p/(Real.sqrt 2*Y))/h)^2)
    let D := (b*Real.cosh b-Real.sinh b)/b^3
    max 0 ((Real.log p/p) * (ρ*(∑' k : ℕ,
      ((b^2/4)*ρ)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))))/(4*h*D))
  (124/175:ℝ) < ∑ v ∈ S, w v

/-- The signed coefficients of the cubic sector test at the required radii. -/
def H3 : Prop :=
  ∀ n : ℕ, 1000000000000000000 < n →
  let Y : ℝ := 4*(n:ℝ)^2
  let cap := ⌊Real.sqrt (2*Y)⌋₊
  let S := ((Finset.Icc 1 cap) ×ˢ (Finset.Icc 1 cap)).filter
    (fun v : ℕ × ℕ => (v.1^2+v.2^2).Prime ∧
      Y < ((v.1^2+v.2^2:ℕ):ℝ) ∧ ((v.1^2+v.2^2:ℕ):ℝ) < 2*Y)
  let w := fun v : ℕ × ℕ =>
    let p : ℝ := ((v.1^2+v.2^2:ℕ):ℝ)
    let h := Real.log 2 / 2
    let b : ℝ := 13/2
    let ρ := max 0 (1-(Real.log (p/(Real.sqrt 2*Y))/h)^2)
    let D := (b*Real.cosh b-Real.sinh b)/b^3
    max 0 ((Real.log p/p) * (ρ*(∑' k : ℕ,
      ((b^2/4)*ρ)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))))/(4*h*D))
  let t := fun v : ℕ × ℕ =>
    ((v.1:ℝ)^4-6*(v.1:ℝ)^2*(v.2:ℝ)^2+(v.2:ℝ)^4) /
      ((v.1:ℝ)^2+(v.2:ℝ)^2)^2
  (9/16:ℝ)*(∑ v ∈ S, w v*t v) - (1/2:ℝ)*(∑ v ∈ S, w v*(2*(t v)^2-1)) +
    (1/4:ℝ)*(∑ v ∈ S, w v*(4*(t v)^3-3*t v)) ≤ 31/200

section

private theorem gaussian_prime_of_prime_norm (z : GaussianInt) (hp : z.norm.natAbs.Prime) : Prime z := by
  apply irreducible_iff_prime.mp
  constructor
  · exact fun h => hp.ne_one (Zsqrtd.norm_eq_one_iff.mpr h)
  · intro a b hab
    rw [hab,Zsqrtd.norm_mul,Int.natAbs_mul] at hp
    rcases Nat.prime_mul_iff.mp hp with h | h
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp h.2)
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h.2)

private theorem sorted_witness (a b n : ℕ) (hab : a ≤ b)
    (hangle : b^2 ≤ 3*a^2) (hp : Nat.Prime (a^2+b^2))
    (hl : 4*n^2 < a^2+b^2) (hu : a^2+b^2 ≤ 8*n^2) :
    ∃ z : GaussianInt, Prime z ∧ z.re.natAbs ≤ z.im.natAbs ∧
      z.im.natAbs^2 ≤ 3*z.re.natAbs^2 ∧ 4*n^2 < z.norm.natAbs ∧ z.norm.natAbs ≤ 8*n^2 := by
  let z : GaussianInt := ⟨a,b⟩
  have hz : z.norm.natAbs = a^2+b^2 := by simp [GaussianInt.natAbs_norm_eq,z,sq]
  exact ⟨z,gaussian_prime_of_prime_norm z (hz ▸ hp), by simpa [z] using hab,
    by simpa [z] using hangle,hz ▸ hl,hz ▸ hu⟩

private theorem moment_witness {S : Finset (ℕ × ℕ)} {w t : ℕ × ℕ → ℝ}
    (hw : ∀ v, 0 ≤ w v)
    (h0 : (124/175:ℝ) < ∑ v ∈ S, w v)
    (hAngular : (9/16:ℝ)*(∑ v ∈ S, w v*t v) - (1/2:ℝ)*(∑ v ∈ S, w v*(2*(t v)^2-1)) +
    (1/4:ℝ)*(∑ v ∈ S, w v*(4*(t v)^3-3*t v)) ≤ 31/200) :
    ∃ v ∈ S, t v < -(1/2:ℝ) := by
  let p (v : ℕ × ℕ) := w v * (-(1/2:ℝ)-t v)*(3/4-t v)^2
  have heq : (∑ v ∈ S, p v) =
      (7/32:ℝ)*(∑ v ∈ S, w v) - (9/16:ℝ)*(∑ v ∈ S, w v*t v) +
        (1/2:ℝ)*(∑ v ∈ S, w v*(2*(t v)^2-1)) -
        (1/4:ℝ)*(∑ v ∈ S, w v*(4*(t v)^3-3*t v)) := by
    simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    dsimp only [p]
    ring
  have hp : 0 < ∑ v ∈ S, p v := by
    rw [heq]
    linarith only [h0,hAngular]
  by_contra! h
  exact hp.not_ge (Finset.sum_nonpos fun v hv => by
    dsimp [p]
    apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    exact mul_nonpos_of_nonneg_of_nonpos (hw v) (by linarith [h v hv]))

private theorem slope_bound (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (ht : ((a:ℝ)^4 - 6*(a:ℝ)^2*(b:ℝ)^2 + (b:ℝ)^4) /
      ((a:ℝ)^2+(b:ℝ)^2)^2 < -(1/2:ℝ)) :
    b^2 ≤ 3*a^2 ∧ a^2 ≤ 3*b^2 := by
  have hap : 0 < (a:ℝ) := by exact_mod_cast ha
  have hbp : 0 < (b:ℝ) := by exact_mod_cast hb
  have hden : 0 < ((a:ℝ)^2+(b:ℝ)^2)^2 := by positivity
  have hx := (div_lt_iff₀ hden).mp ht
  have hp : 0 < (3*(a:ℝ)^2-(b:ℝ)^2)*(3*(b:ℝ)^2-(a:ℝ)^2) := by
    nlinarith only [hx]
  have hsum : 0 < (3*(a:ℝ)^2-(b:ℝ)^2)+(3*(b:ℝ)^2-(a:ℝ)^2) := by
    nlinarith only [sq_pos_of_pos hap,sq_pos_of_pos hbp]
  have hsign : 0 < 3*(a:ℝ)^2-(b:ℝ)^2 ∧ 0 < 3*(b:ℝ)^2-(a:ℝ)^2 := by
    rcases mul_pos_iff.mp hp with h | h
    · exact h
    · linarith [h.1,h.2]
  constructor
  · exact_mod_cast (le_of_lt (sub_pos.mp hsign.1))
  · exact_mod_cast (le_of_lt (sub_pos.mp hsign.2))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a263979_R1.H2 := by
  classical
  intro rect mass angular n hn
  let Y : ℝ := 4*(n:ℝ)^2
  have hN : (1000000000000000000:ℝ)^2 ≤ (n:ℝ)^2 := by
    exact_mod_cast (Nat.pow_le_pow_left (show 1000000000000000000 ≤ n by omega) 2)
  have hBig : (10:ℝ)^35 ≤ Y := by dsimp [Y]; nlinarith only [hN]
  let cap := ⌊Real.sqrt (2*Y)⌋₊
  let S := ((Finset.Icc 1 cap) ×ˢ (Finset.Icc 1 cap)).filter
    (fun v : ℕ × ℕ => (v.1^2+v.2^2).Prime ∧
      Y < ((v.1^2+v.2^2:ℕ):ℝ) ∧ ((v.1^2+v.2^2:ℕ):ℝ) < 2*Y)
  let w := fun v : ℕ × ℕ =>
    let p : ℝ := ((v.1^2+v.2^2:ℕ):ℝ)
    let h := Real.log 2 / 2
    let b : ℝ := 13/2
    let ρ := max 0 (1-(Real.log (p/(Real.sqrt 2*Y))/h)^2)
    let D := (b*Real.cosh b-Real.sinh b)/b^3
    max 0 ((Real.log p/p) * (ρ*(∑' k : ℕ,
      ((b^2/4)*ρ)^k / ((k.factorial:ℝ)*((k+1).factorial:ℝ))))/(4*h*D))
  let t := fun v : ℕ × ℕ =>
    ((v.1:ℝ)^4-6*(v.1:ℝ)^2*(v.2:ℝ)^2+(v.2:ℝ)^4) /
      ((v.1:ℝ)^2+(v.2:ℝ)^2)^2
  have h0 : (124/175:ℝ) < ∑ v ∈ S, w v := mass rect Y hBig
  obtain ⟨v,hv,ht⟩ := moment_witness (S:=S) (w:=w) (t:=t)
    (fun _ => le_max_left _ _) h0 (angular n hn)
  have hprod := Finset.mem_product.mp (Finset.mem_filter.mp hv).1
  obtain ⟨hp,hl,hu⟩ : (v.1^2+v.2^2).Prime ∧
      Y < ((v.1^2+v.2^2:ℕ):ℝ) ∧ ((v.1^2+v.2^2:ℕ):ℝ) < 2*Y :=
    (Finset.mem_filter.mp hv).2
  have hsl := slope_bound _ _ (Finset.mem_Icc.mp hprod.1).1 (Finset.mem_Icc.mp hprod.2).1 ht
  have hl' : 4*n^2 < v.1^2+v.2^2 := by exact_mod_cast (show 4*(n:ℝ)^2 < ↑(v.1^2+v.2^2) from hl)
  have hu' : v.1^2+v.2^2 ≤ 8*n^2 := by
    exact_mod_cast (show ((v.1^2+v.2^2:ℕ):ℝ) ≤ 8*(n:ℝ)^2 by
      calc
        _ ≤ 2*Y := hu.le
        _ = _ := by dsimp [Y]; ring)
  rcases le_total v.1 v.2 with hs | hs
  · exact sorted_witness _ _ n hs hsl.1 hp hl' hu'
  · exact sorted_witness _ _ n hs hsl.2 (by simpa [add_comm] using hp)
      (by simpa [add_comm] using hl') (by simpa [add_comm] using hu')

end

end OMA.R_oeis_a263979_R1_H2_R1
