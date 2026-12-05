import OMAStatements.S_mo_427859

namespace MatrixContraction

open Matrix Complex
open scoped ComplexOrder

def Q (x y : Fin 2 → ℂ) : ℂ := star x ⬝ᵥ y

theorem conjQ (x y : Fin 2 → ℂ) : star (Q x y) = Q y x :=
  (Matrix.star_dotProduct y x).symm

theorem normQ (x : Fin 2 → ℂ) : (Q x x).re = ∑ i, ‖x i‖^2 := by
  simp [Q,dotProduct,Fin.sum_univ_two,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re]

theorem Qsub1 (x y u : Fin 2 → ℂ) (z : ℂ) :
    Q (x-z • y) u = Q x u - star z * Q y u := by
  simp [Q,star_smul,sub_dotProduct,smul_dotProduct]

theorem Qsub2 (x y u : Fin 2 → ℂ) (z : ℂ) :
    Q x (y-z • u) = Q x y - z * Q x u := by
  simp [Q,dotProduct_sub,dotProduct_smul]

theorem test {B : Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ} (hz : ‖z‖ = 1)
    (hp : ((1 : Matrix (Fin 2) (Fin 2) ℂ) + z • B + star z • B.conjTranspose).PosSemidef)
    (x : Fin 2 → ℂ) :
    let y := B *ᵥ x
    (Q y y).re - (Q x x).re ≤ 2*(z * Q y (B *ᵥ y)).re - 2*(z^2*Q x (B *ᵥ y)).re := by
  let y := B *ᵥ x
  let w := x - z • y
  have h := (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg w)).1
  have adj : Q w (B.conjTranspose *ᵥ w) = star (Q w (B *ᵥ w)) := by
    rw [conjQ]
    simp only [Q,Matrix.star_mulVec,Matrix.dotProduct_mulVec]
  have expr : 0 ≤ (Q w w + z*Q w (B *ᵥ w) + star z*star (Q w (B *ᵥ w))).re := by
    rw [← adj]
    simpa only [Q,add_mulVec,one_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul] using h
  have bw : B *ᵥ w = y-z • (B *ᵥ y) := by simp only [w,y,mulVec_sub,mulVec_smul]
  have unit : z*star z = 1 := by simpa [hz] using Complex.mul_conj' z
  have nz : z ≠ 0 := by intro he; simp [he] at hz
  have inv : star z = z⁻¹ := by apply mul_left_cancel₀ nz; rw [unit,mul_inv_cancel₀ nz]
  let a := Q y (B *ᵥ y)
  let b := Q x (B *ᵥ y)
  have alg : Q w w + z*Q w (B *ᵥ w) + star z*star (Q w (B *ᵥ w)) =
      Q x x - Q y y + (z*a + star (z*a)) - (z^2*b + star (z^2*b)) := by
    rw [bw]
    simp only [w,Qsub1,Qsub2,star_sub,star_mul,star_pow,star_star,a,b,conjQ]
    simp only [inv]
    field_simp
    <;> ring
  rw [alg] at expr
  change (Q y y).re - (Q x x).re ≤ 2*(z*a).re - 2*(z^2*b).re
  simp only [Complex.sub_re,Complex.add_re,Complex.star_def,Complex.conj_re] at expr
  linarith

theorem superlevel (a c : ℂ) (d : ℝ) :
    Convex ℝ {z : ℂ | d ≤ 2*(z*a).re + 2*‖c‖^2 - 4*(z*c).re^2} := by
  intro u hu v hv p q hp hq hpq
  change d ≤ 2*((p • u + q • v)*a).re + 2*‖c‖^2 - 4*((p • u + q • v)*c).re^2
  have scale (r : ℝ) (w t : ℂ) : ((r • w)*t).re = r*(w*t).re := by
    simp [Complex.real_smul,mul_assoc,Complex.mul_re]
  simp only [add_mul,Complex.add_re,scale]
  change d ≤ 2*(u*a).re + 2*‖c‖^2 - 4*(u*c).re^2 at hu
  change d ≤ 2*(v*a).re + 2*‖c‖^2 - 4*(v*c).re^2 at hv
  obtain rfl : q = 1-p := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left hu hp,mul_le_mul_of_nonneg_left hv hq,
    mul_nonneg (mul_nonneg hp hq) (sq_nonneg ((u*c).re-(v*c).re))]

theorem direction (c : ℂ) : ∃ v : ℂ, ‖v‖ ≤ 1/Real.sqrt 2 ∧ (v*c).re^2 = ‖c‖^2/2 := by
  by_cases h : c = 0
  · exact ⟨0,by simp,by simp [h]⟩
  let s := ‖c‖/Real.sqrt 2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  refine ⟨(s:ℂ)/c,?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs]
    dsimp [s]; field_simp; rfl
  · rw [div_mul_cancel₀ _ h,Complex.ofReal_re]
    dsimp [s]
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end MatrixContraction

open MatrixContraction Matrix Complex
open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_427859.main := by
  intro S B _ hcircle hdisk hpos x
  let y := B *ᵥ x
  let d := (Q y y).re - (Q x x).re
  let a := Q y (B *ᵥ y)
  let b := Q x (B *ᵥ y)
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq b (by decide : 0 < 2)
  let P := {z : ℂ | d ≤ 2*(z*a).re + 2*‖c‖^2 - 4*(z*c).re^2}
  have incl : S ⊆ P := by
    intro z hz
    have unit : ‖z‖ = 1 := hcircle hz
    have h : d ≤ 2*(z*a).re - 2*(z^2*b).re := test unit (hpos z hz) x
    have normsq : ‖c‖^2 = (z*c).re^2 + (z*c).im^2 := by
      calc
        _ = ‖z*c‖^2 := by rw [norm_mul,unit,one_mul]
        _ = _ := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
    have sqe (w : ℂ) : (w^2).re = w.re^2-w.im^2 := by rw [pow_two,Complex.mul_re]; ring
    rw [← hc,← mul_pow,sqe] at h
    change d ≤ 2*(z*a).re + 2*‖c‖^2 - 4*(z*c).re^2
    nlinarith only [normsq,h]
  have disk := hdisk.trans (convexHull_min incl (superlevel a c d))
  obtain ⟨v,hv,he⟩ := direction c
  have pos := disk (a := v) hv
  have neg := disk (a := -v) (by simpa using hv)
  change d ≤ 2*(v*a).re + 2*‖c‖^2 - 4*(v*c).re^2 at pos
  change d ≤ 2*((-v)*a).re + 2*‖c‖^2 - 4*((-v)*c).re^2 at neg
  simp only [neg_mul,Complex.neg_re,neg_sq] at neg
  have nonpos : d ≤ 0 := by linarith
  change (Q y y).re - (Q x x).re ≤ 0 at nonpos
  simpa only [normQ] using sub_nonpos.mp nonpos
