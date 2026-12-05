import OMAStatements.S_arxiv_2405_11725

/-!
Proof (Doğa Özden and Claude) of Proposition 3.4 of arXiv:2405.11725.

The inclusion `K^(2n) ⊆ K^(n)` comes from the reduction homomorphism `η : D_{2n} → D_n`
(`r i ↦ r i`, `sr i ↦ sr i` mod `n`), since `η³ ∘ ψ_{2n} = ψ_n` (the paper's Remark 3.3).
For the converse (the paper counts indices instead) we use two `ℤ/2`-valued characters:
`σ : D_n → ℤ/2` (rotations ↦ 0, reflections ↦ 1) and, on `D_{2n}`, `χ(r i) = χ(sr i) = i mod 2`.
If `ψ_n(w) = 1`, then `σ` applied to its first two coordinates shows that the exponent sums of `x12`
and `x23` in `w` are even, so `χ` kills every coordinate of `g = ψ_{2n}(w)`. Each coordinate of `g`
also lies in `ker η = {1, r^n}`, and `χ(r^n) = n mod 2 = 1` because `n` is odd, so `g = 1`.
-/

namespace OMA.P2405_11725

open DihedralGroup OMA.S_arxiv_2405_11725

/-- reduction `D_{2n} → D_n`. -/
def η (n : ℕ) : DihedralGroup (2 * n) →* DihedralGroup n where
  toFun g := match g with
    | r i => r (ZMod.castHom (dvd_mul_left n 2) (ZMod n) i)
    | sr i => sr (ZMod.castHom (dvd_mul_left n 2) (ZMod n) i)
  map_one' := by show r _ = r 0; rw [map_zero]
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;> simp [map_add, map_sub]

def χ (n : ℕ) : DihedralGroup (2 * n) →* Multiplicative (ZMod 2) where
  toFun g := match g with
    | r i => Multiplicative.ofAdd (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) i)
    | sr i => Multiplicative.ofAdd (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) i)
  map_one' := by show Multiplicative.ofAdd _ = 1; rw [map_zero]; rfl
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;>
      simp [map_add, map_sub, ← ofAdd_add, sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_comm]

def σ (n : ℕ) : DihedralGroup n →* Multiplicative (ZMod 2) where
  toFun g := match g with
    | r _ => 1
    | sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;>
      simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr] <;> rfl

def A : FreeGroup (Fin 2) →* Multiplicative (ZMod 2) :=
  FreeGroup.lift fun i => if i = 0 then Multiplicative.ofAdd 1 else 1
def B : FreeGroup (Fin 2) →* Multiplicative (ZMod 2) :=
  FreeGroup.lift fun i => if i = 0 then 1 else Multiplicative.ofAdd 1

theorem hcomp (n : ℕ) : ((η n).prodMap ((η n).prodMap (η n))).comp (ψF (2 * n)) = ψF n := by
  refine FreeGroup.ext_hom _ _ fun i => ?_
  fin_cases i <;> simp [ψF, η, map_one]

theorem hσ1 (n : ℕ) : (σ n).comp ((MonoidHom.fst _ _).comp (ψF n)) = B := by
  refine FreeGroup.ext_hom _ _ fun i => ?_
  fin_cases i <;> simp [ψF, σ, B] <;> rfl

theorem hσ2 (n : ℕ) : (σ n).comp (((MonoidHom.fst _ _).comp (MonoidHom.snd _ _)).comp (ψF n)) = A := by
  refine FreeGroup.ext_hom _ _ fun i => ?_
  fin_cases i <;> simp [ψF, σ, A] <;> rfl

theorem hχ1 (n : ℕ) : (χ n).comp ((MonoidHom.fst _ _).comp (ψF (2 * n))) = A * B := by
  refine FreeGroup.ext_hom _ _ fun i => ?_
  fin_cases i <;> simp [ψF, χ, A, B, map_one]

theorem hχ2 (n : ℕ) : (χ n).comp (((MonoidHom.fst _ _).comp (MonoidHom.snd _ _)).comp (ψF (2 * n))) = B := by
  refine FreeGroup.ext_hom _ _ fun i => ?_
  fin_cases i <;> simp [ψF, χ, B, map_one]

theorem hχ3 (n : ℕ) : (χ n).comp (((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)).comp (ψF (2 * n))) = B := by
  refine FreeGroup.ext_hom _ _ fun i => ?_
  fin_cases i <;> simp [ψF, χ, B, map_one]

theorem key (n : ℕ) (h3 : 3 ≤ n) (hodd : Odd n) (x : DihedralGroup (2 * n)) (h1 : η n x = 1) (h2 : χ n x = 1) : x = 1 := by
  haveI : NeZero n := ⟨by omega⟩
  haveI : NeZero (2 * n) := ⟨by omega⟩
  rcases x with i | i
  · simp only [η, χ, MonoidHom.coe_mk, OneHom.coe_mk] at h1 h2
    change r _ = r 0 at h1
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0 at h2
    rw [r.injEq] at h1
    replace h2 := Multiplicative.ofAdd.injective h2
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, CharP.cast_eq_zero_iff (ZMod n) n] at h1
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, CharP.cast_eq_zero_iff (ZMod 2) 2] at h2
    have hc : Nat.Coprime 2 n := (Nat.coprime_two_left).mpr hodd
    have hd := hc.mul_dvd_of_dvd_of_dvd h2 h1
    have hlt := ZMod.val_lt i
    have : i.val = 0 := by
      rcases hd with ⟨k, hk⟩
      rcases k with _ | k
      · simpa using hk
      · nlinarith
    show r i = r 0
    rw [(ZMod.val_eq_zero i).mp this]
  · exfalso
    change sr _ = r 0 at h1
    cases h1
theorem main_proof : ∀ n : ℕ, 3 ≤ n → Odd n → (ψ n).ker = (ψ (2 * n)).ker := by
  intro n h3 hodd
  ext ⟨v, c⟩
  simp only [MonoidHom.mem_ker, ψ, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_fst]
  have hc := DFunLike.congr_fun (hcomp n) v
  simp only [MonoidHom.coe_comp, Function.comp_apply] at hc
  constructor
  · intro h
    rw [h] at hc
    have e1 : η n (ψF (2 * n) v).1 = 1 := congrArg Prod.fst hc
    have e2 : η n (ψF (2 * n) v).2.1 = 1 := congrArg (fun p => p.2.1) hc
    have e3 : η n (ψF (2 * n) v).2.2 = 1 := congrArg (fun p => p.2.2) hc
    have hB : B v = 1 := by rw [← hσ1 n]; simp [h]
    have hA : A v = 1 := by rw [← hσ2 n]; simp [h]
    have f1 : χ n (ψF (2 * n) v).1 = 1 := by
      have := DFunLike.congr_fun (hχ1 n) v
      simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_fst,
        MonoidHom.mul_apply] at this
      rw [this, hA, hB, one_mul]
    have f2 : χ n (ψF (2 * n) v).2.1 = 1 := by
      have := DFunLike.congr_fun (hχ2 n) v
      simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_fst,
        MonoidHom.coe_snd] at this
      rw [this, hB]
    have f3 : χ n (ψF (2 * n) v).2.2 = 1 := by
      have := DFunLike.congr_fun (hχ3 n) v
      simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_snd] at this
      rw [this, hB]
    exact Prod.ext (key n h3 hodd _ e1 f1) (Prod.ext (key n h3 hodd _ e2 f2) (key n h3 hodd _ e3 f3))
  · intro h
    rw [← hc, h, map_one]

end OMA.P2405_11725

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_11725.main := OMA.P2405_11725.main_proof
