import OMAStatements.S_mo_156871

open OMA.S_mo_156871
open scoped Matrix Kronecker
open Matrix

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private def rMat (F : Type*) [Ring F] : Matrix (Fin 2) (Fin 2) F :=
  !![0, -1; 1, -1]

private def sMat (F : Type*) [Ring F] : Matrix (Fin 2) (Fin 2) F :=
  !![0, 1; 1, 0]

private def matrixZ (g : DihedralGroup 3) : Matrix (Fin 2) (Fin 2) ℤ :=
  match g with
  | .r i => rMat ℤ ^ i.val
  | .sr i => sMat ℤ * rMat ℤ ^ i.val

private def standardZ : DihedralGroup 3 →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun := matrixZ
  map_one' := by decide
  map_mul' := by decide

private def standard (F : Type*) [Ring F] : DihedralGroup 3 →* Matrix (Fin 2) (Fin 2) F :=
  ((Int.castRingHom F).mapMatrix).toMonoidHom.comp standardZ

private theorem standard_r {F : Type*} [Ring F] :
    standard F (DihedralGroup.r 1) = rMat F := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [standard, standardZ, matrixZ, rMat, ZMod.val_one]

private theorem standard_s {F : Type*} [Ring F] :
    standard F (DihedralGroup.sr 0) = sMat F := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [standard, standardZ, matrixZ, sMat]

private theorem change_standard {F L : Type*} [Ring F] [Ring L] (f : F →+* L)
    (g : DihedralGroup 3) : (standard F g).map f = standard L g := by
  ext i j
  change f ((matrixZ g i j : ℤ) : F) = ((matrixZ g i j : ℤ) : L)
  simp

private theorem r_relation {F : Type*} [Ring F] :
    rMat F * rMat F + rMat F + 1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rMat]

private theorem r_coords {F : Type*} [Ring F] (v : Fin 2 → F) :
    (rMat F *ᵥ v) 0 = -v 1 ∧ (rMat F *ᵥ v) 1 = v 0 - v 1 := by
  simp [rMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

private theorem s_coords {F : Type*} [Ring F] (v : Fin 2 → F) :
    (sMat F *ᵥ v) 0 = v 1 ∧ (sMat F *ᵥ v) 1 = v 0 := by
  simp [sMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem invariant_proper {F : Type*} [Field F] (W : Submodule F (Fin 2 → F))
    (hW : preservesSpace (standard F) W) (hproper : W ≠ ⊤) :
    ∀ x ∈ W, x 0 + x 1 = 0 := by
  intro x hx
  by_contra hn
  have hs : sMat F *ᵥ x ∈ W := by simpa [standard_s] using hW (.sr 0) x hx
  let v : Fin 2 → F := ![1, 1]
  have hv : v ∈ W := by
    have hh := W.smul_mem (x 0 + x 1)⁻¹ (W.add_mem hx hs)
    convert hh using 1
    funext j
    fin_cases j
    · change 1 = (x 0 + x 1)⁻¹ * (x 0 + (sMat F *ᵥ x) 0)
      rw [(s_coords x).1, inv_mul_cancel₀ hn]
    · change 1 = (x 0 + x 1)⁻¹ * (x 1 + (sMat F *ᵥ x) 1)
      rw [(s_coords x).2, add_comm (x 1) (x 0), inv_mul_cancel₀ hn]
  have hrv : rMat F *ᵥ v ∈ W := by simpa [standard_r] using hW (.r 1) v hv
  apply hproper
  apply Submodule.eq_top_iff'.2
  intro y
  have hy := W.add_mem (W.smul_mem (y 1) hv) (W.smul_mem (y 1-y 0) hrv)
  convert hy using 1
  funext j
  fin_cases j
  · change y 0 = y 1 * v 0 + (y 1-y 0) * (rMat F *ᵥ v) 0
    rw [(r_coords v).1]
    simp [v]
  · change y 1 = y 1 * v 1 + (y 1-y 0) * (rMat F *ᵥ v) 1
    rw [(r_coords v).2]
    simp [v]

private theorem standard_abs_irred {F : Type*} [Field F] [CharZero F]
    (W : Submodule F (Fin 2 → F)) (hW : preservesSpace (standard F) W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases h : W = ⊤
  · exact Or.inr h
  left
  apply (Submodule.eq_bot_iff W).2
  intro x hx
  have hsum := invariant_proper W hW h x hx
  have hr : rMat F *ᵥ x ∈ W := by simpa [standard_r] using hW (.r 1) x hx
  have hsumr := invariant_proper W hW h _ hr
  rw [(r_coords x).1, (r_coords x).2] at hsumr
  have hmul : (3 : F) * x 1 = 0 := by linear_combination hsum - hsumr
  have hx1 : x 1 = 0 := (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have hx0 : x 0 = 0 := by simpa [hx1] using hsum
  funext j
  fin_cases j <;> assumption

private def minusLine (F : Type*) [Field F] : Submodule F (Fin 2 → F) where
  carrier := {x | x 0 + x 1 = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change x 0 + x 1 = 0 at hx
    change y 0 + y 1 = 0 at hy
    change (x 0 + y 0) + (x 1 + y 1) = 0
    linear_combination hx + hy
  smul_mem' := by
    intro r x hx
    change x 0 + x 1 = 0 at hx
    change r*x 0 + r*x 1 = 0
    rw [← mul_add, hx, mul_zero]

private theorem mem_minus {F : Type*} [Field F] (v : Fin 2 → F) :
    v ∈ minusLine F ↔ v 0 + v 1 = 0 := by
  rfl

private theorem inv_minus : preservesSpace (standard (ZMod 3)) (minusLine (ZMod 3)) := by
  intro g v hv
  rw [mem_minus] at hv ⊢
  have h : ∀ (g : DihedralGroup 3) (v : Fin 2 → ZMod 3), v 0 + v 1 = 0 →
      (standard (ZMod 3) g *ᵥ v) 0 + (standard (ZMod 3) g *ᵥ v) 1 = 0 := by decide
  exact h g v hv

private theorem unique_proper : ∃! W : Submodule (ZMod 3) (Fin 2 → ZMod 3),
    preservesSpace (standard (ZMod 3)) W ∧ W ≠ ⊥ ∧ W ≠ ⊤ := by
  refine ⟨minusLine _, ⟨inv_minus, ?_, ?_⟩, ?_⟩
  · rcases (show ∃ x : Fin 2 → ZMod 3, x ∈ minusLine (ZMod 3) ∧ x ≠ 0 from
        ⟨![1, -1], (mem_minus _).2 (by decide), by decide⟩) with ⟨x, hx, hn⟩
    rw [Submodule.ne_bot_iff]
    exact ⟨x, hx, hn⟩
  · intro h
    have hv : (![1, 0] : Fin 2 → ZMod 3) ∈ minusLine (ZMod 3) := by rw [h]; trivial
    exact (by decide : ¬ (![1, 0] : Fin 2 → ZMod 3) 0 + ![1, 0] 1 = 0) ((mem_minus _).1 hv)
  · intro W ⟨hW, hn, hp⟩
    apply le_antisymm (fun x hx => (mem_minus _).2 (invariant_proper W hW hp x hx))
    rw [Submodule.ne_bot_iff] at hn
    obtain ⟨v, hv, hv₀⟩ := hn
    have hsum := invariant_proper W hW hp v hv
    have hv₁ : v 0 ≠ 0 := by
      intro h
      apply hv₀
      have hh : v 1 = 0 := by simpa [h] using hsum
      funext j
      fin_cases j <;> assumption
    intro x hx
    have hxsum := (mem_minus x).1 hx
    have hmem := W.smul_mem (x 0 / v 0) hv
    convert hmem using 1
    funext j
    have hdiv : x 0 / v 0 * v 0 = x 0 := div_mul_cancel₀ _ hv₁
    have hx₁ : x 1 = -x 0 := by linear_combination hxsum
    have hv₂ : v 1 = -v 0 := by linear_combination hsum
    fin_cases j <;> simp [hdiv, hx₁, hv₂, mul_neg]

private theorem conjugate_relation {n : ℕ}
    (σ : DihedralGroup 3 →* Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℤ_[3])
    (P : (Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℚ_[3])ˣ)
    (h : ∀ g : DihedralGroup 3, (P : Matrix _ _ ℚ_[3]) *
        (1 : Matrix (Fin n) (Fin n) ℚ_[3]) ⊗ₖ
          ((standard ℤ_[3] g).map (algebraMap ℤ_[3] ℚ_[3])) =
        (σ g).map (algebraMap ℤ_[3] ℚ_[3]) * (P : Matrix _ _ ℚ_[3])) :
    σ (.r 1) * σ (.r 1) + σ (.r 1) + 1 = 0 := by
  let a := algebraMap ℤ_[3] ℚ_[3]
  let R := (σ (.r 1)).map a
  let A := (1 : Matrix (Fin n) (Fin n) ℚ_[3]) ⊗ₖ rMat ℚ_[3]
  have hm := change_standard a (DihedralGroup.r 1)
  rw [standard_r, standard_r] at hm
  have hP : (P : Matrix _ _ ℚ_[3]) * A = R * (P : Matrix _ _ ℚ_[3]) := by
    simpa only [A, R, ← show a = algebraMap ℤ_[3] ℚ_[3] from rfl, standard_r, hm] using h (.r 1)
  have hA : A*A+A+1=0 := by
    have hs := r_relation (F := ℚ_[3])
    dsimp [A]
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.one_kronecker_one]
    rw [← Matrix.kronecker_add, ← Matrix.kronecker_add, hs, Matrix.kronecker_zero]
  have h2 : (P : Matrix _ _ ℚ_[3]) * (A*A) = (R*R) * (P : Matrix _ _ ℚ_[3]) := by
    rw [← mul_assoc, hP, mul_assoc, hP, mul_assoc]
  have hz : (R*R+R+1) * (P : Matrix _ _ ℚ_[3]) = 0 := by
    calc
      _ = (P : Matrix _ _ ℚ_[3]) * (A*A+A+1) := by
        simp only [add_mul, mul_add, one_mul, mul_one, h2, hP]
      _ = 0 := by rw [hA, mul_zero]
  have hR : R*R+R+1=0 := by
    have hh := congrArg (fun X => X * (↑P⁻¹ : Matrix _ _ ℚ_[3])) hz
    simpa [mul_assoc] using hh
  apply Matrix.map_injective (f := a) (FaithfulSMul.algebraMap_injective ℤ_[3] ℚ_[3])
  change (a.mapMatrix) (_ + _ + 1) = (a.mapMatrix) 0
  rw [map_add, map_add, map_mul, map_one, map_zero]
  exact hR

private theorem red_mem (x : ℤ_[3]) (h : PadicInt.toZMod x = 0) :
    ∃ y : ℤ_[3], x = (3 : ℤ_[3])*y := by
  have hh : x ∈ RingHom.ker (PadicInt.toZMod (p := 3)) := h
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hh
  exact hh

private theorem fixed_preserved {I : Type*} [Fintype I] [DecidableEq I]
    (τ : DihedralGroup 3 →* Matrix I I (ZMod 3)) (g : DihedralGroup 3)
    (x : I → ZMod 3) (hx : τ (.r 1) *ᵥ x = x) :
    τ (.r 1) *ᵥ (τ g *ᵥ x) = τ g *ᵥ x := by
  have hi : τ (DihedralGroup.r (1 : ZMod 3))⁻¹ *ᵥ x = x := by
    calc
      _ = τ (DihedralGroup.r (1 : ZMod 3))⁻¹ *ᵥ (τ (.r 1) *ᵥ x) := congrArg _ hx.symm
      _ = x := by rw [mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]
  have hcomm (i : ZMod 3) : (DihedralGroup.r 1 : DihedralGroup 3) * .r i = .r i * .r 1 := by
    simp [add_comm]
  have hanti (i : ZMod 3) : (DihedralGroup.r 1 : DihedralGroup 3) * .sr i =
      .sr i * (DihedralGroup.r 1)⁻¹ := by simp [sub_eq_add_neg]
  cases g with
  | r i => rw [mulVec_mulVec, ← map_mul, hcomm, map_mul, ← mulVec_mulVec, hx]
  | sr i => rw [mulVec_mulVec, ← map_mul, hanti, map_mul, ← mulVec_mulVec, hi]

private theorem rank_bound {n : ℕ}
    (σ : DihedralGroup 3 →* Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℤ_[3])
    (hR : σ (.r 1) * σ (.r 1) + σ (.r 1) + 1 = 0)
    (W : Fin (n+1) → Submodule (ZMod 3) ((Fin n × Fin 2) → ZMod 3))
    (hs : ∀ i, simpleSpace (fun g => (σ g).map (PadicInt.toZMod (p := 3))) (W i))
    (hind : iSupIndep W) : False := by
  classical
  let I := Fin n × Fin 2
  let f := PadicInt.toZMod (p := 3)
  let R : Matrix I I ℤ_[3] := σ (.r 1)
  let D := R-1
  let τ : DihedralGroup 3 →* Matrix I I (ZMod 3) := f.mapMatrix.toMonoidHom.comp σ
  let d : Matrix I I (ZMod 3) := D.map f
  let ℓ : (I → ZMod 3) →ₗ[ZMod 3] (I → ZMod 3) := Matrix.mulVecLin d
  let K := LinearMap.ker ℓ
  have hd : d = τ (.r 1)-1 := by
    change f.mapMatrix (R-1) = f.mapMatrix R - 1
    rw [map_sub, map_one]
  have hDsq : D*D = -(3 : ℤ_[3]) • R := by
    change (R-1)*(R-1) = -(3 : ℤ_[3]) • R
    calc
      _ = (R*R+R+1) - (3 : ℤ_[3]) • R := by
        rw [show (3 : ℤ_[3]) • R = (3 : ℕ) • R by
          exact Nat.cast_smul_eq_nsmul _ _ _]
        have hthree : (3 : ℕ) • R = R+R+R := by
          change (2+1 : ℕ) • R = R+R+R
          rw [add_nsmul, two_nsmul, one_nsmul]
        rw [mul_sub, sub_mul, mul_one, one_mul, hthree]
        abel
      _ = _ := by
        change R*R+R+1=0 at hR
        rw [hR, zero_sub, neg_smul]
  have hdsq : d*d = 0 := by
    change f.mapMatrix D * f.mapMatrix D = 0
    rw [← map_mul, hDsq]
    ext i j
    change f (-(3 : ℤ_[3]) * R i j) = 0
    rw [map_mul, map_neg, map_ofNat]
    simp [show (3 : ZMod 3) = 0 by decide]
  have hker (x : I → ZMod 3) : x ∈ K ↔ d *ᵥ x = 0 := by rfl
  have hrange (x : I → ZMod 3) : x ∈ LinearMap.range ℓ ↔ ∃ z, d *ᵥ z = x := by rfl
  have heq : LinearMap.range ℓ = K := by
    ext x
    rw [hrange, hker]
    constructor
    · rintro ⟨z, rfl⟩
      rw [mulVec_mulVec, hdsq, zero_mulVec]
    · intro hx
      choose X hX using fun i : I => ZMod.ringHom_surjective f (x i)
      have hX' : f ∘ X = x := funext hX
      have hy (i : I) : f ((D *ᵥ X) i) = 0 := by
        rw [f.map_mulVec, hX', ← show d = D.map f from rfl, hx]
        rfl
      choose Y hY using fun i : I => red_mem ((D *ᵥ X) i) (hy i)
      have hY' : D *ᵥ X = (3 : ℤ_[3]) • Y := funext hY
      have hXX : (3 : ℤ_[3]) • (D *ᵥ Y) = (3 : ℤ_[3]) • (-(R *ᵥ X)) := by
        rw [← mulVec_smul, ← hY', mulVec_mulVec, hDsq, smul_mulVec, neg_smul, smul_neg]
      have hcancel : D *ᵥ Y = -(R *ᵥ X) := by
        funext i
        have hi := congrFun hXX i
        change (3 : ℤ_[3]) * (D *ᵥ Y) i = 3 * (-(R *ᵥ X) i) at hi
        exact mul_left_cancel₀ (by norm_num : (3 : ℤ_[3]) ≠ 0) hi
      have hpre : D *ᵥ (-Y-X) = X := by
        rw [mulVec_sub, mulVec_neg, hcancel, neg_neg]
        change R *ᵥ X - ((R-1) *ᵥ X) = X
        rw [sub_mulVec, one_mulVec, sub_sub_cancel]
      refine ⟨f ∘ (-Y-X), ?_⟩
      funext i
      rw [show d = D.map f from rfl, ← f.map_mulVec, hpre, hX]
  have hstable : preservesSpace τ K := by
    intro g x hx
    rw [hker, hd, sub_mulVec, one_mulVec, sub_eq_zero] at hx ⊢
    exact fixed_preserved τ g x hx
  have hsub (i : Fin (n+1)) : W i ≤ K := by
    rcases hs i with ⟨hn, hw, hmin⟩
    change preservesSpace τ (W i) at hw
    have hh : preservesSpace τ (W i ⊓ K) := by
      intro g x hx
      exact ⟨hw g x hx.1, hstable g x hx.2⟩
    have hne : W i ⊓ K ≠ ⊥ := by
      rw [Submodule.ne_bot_iff] at hn ⊢
      obtain ⟨x, hx, hx₀⟩ := hn
      by_cases hk : x ∈ K
      · exact ⟨x, ⟨hx, hk⟩, hx₀⟩
      refine ⟨d *ᵥ x, ⟨?_, ?_⟩, ?_⟩
      · rw [hd, sub_mulVec, one_mulVec]
        exact (W i).sub_mem (hw (.r 1) x hx) hx
      · exact (hker _).2 (by rw [mulVec_mulVec, hdsq, zero_mulVec])
      · exact fun hz => hk ((hker _).2 hz)
    change ∀ U : Submodule (ZMod 3) (I → ZMod 3), U ≤ W i →
      preservesSpace τ U → U = ⊥ ∨ U = W i at hmin
    have he := (hmin (W i ⊓ K) inf_le_left hh).resolve_left hne
    exact (inf_eq_left.mp he)
  have hdim := LinearMap.finrank_range_add_finrank_ker ℓ
  rw [heq] at hdim
  have hfull : Module.finrank (ZMod 3) (I → ZMod 3) = 2*n := by
    simp [I, Nat.mul_comm]
  rw [hfull] at hdim
  have hx (i : Fin (n+1)) : ∃ v, v ∈ W i ∧ v ≠ 0 := by
    have hh := (hs i).1
    rwa [Submodule.ne_bot_iff] at hh
  choose v hv hv₀ using hx
  have hli := iSupIndep.linearIndependent W hind hv hv₀
  let u (i : Fin (n+1)) : K := ⟨v i, hsub i (hv i)⟩
  have hui : LinearIndependent (ZMod 3) u := LinearIndependent.of_comp K.subtype hli
  have hcard := hui.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  change Module.finrank (ZMod 3) K + Module.finrank (ZMod 3) K = 2*n at hdim
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156871.main) := by
  intro h
  have hex := @h 3 inferInstance (DihedralGroup 3) inferInstance inferInstance 2 (standard ℤ_[3])
    ⟨by decide, fun W hW => standard_abs_irred W (by simpa only [change_standard] using hW)⟩
    (by simpa only [change_standard] using unique_proper)
  obtain ⟨n, σ, P, _, hP, W, hs, hind⟩ := hex
  exact rank_bound σ (conjugate_relation σ P hP) W hs hind
