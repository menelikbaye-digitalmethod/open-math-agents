import OMAStatements.S_mo_365086
import Mathlib

/-!
Disproof with `n = 0`: the torus is the full diagonal torus of `GL_m(ℂ)` and `G` is the monomial
group `(ℂˣ)^m ⋊ S_m`, so `Q = S_m`. A permutation in `A` lifts to a monomial matrix that, after the
common conjugation by `P`, commutes with the whole diagonal torus, so it is trivial. Hence
`A = ⊥` and its index is `m!`, which exceeds any proposed constant `c` once `m = c + 1`.
-/

open OMA.S_mo_365086

namespace PF12_mo_365086

variable (m : ℕ)

/-- Diagonal action of the torus. -/
def δ : (Fin m → ℂˣ) →* Aut (Fin m) where
  toFun z :=
    { toFun := fun v i => (z i : ℂ) * v i
      invFun := fun v i => ((z i)⁻¹ : ℂˣ) * v i
      map_add' := fun u v => by ext i; simp [mul_add]
      map_smul' := fun c v => by ext i; simp; ring
      left_inv := fun v => by ext i; simp
      right_inv := fun v => by ext i; simp }
  map_one' := by ext v i; simp
  map_mul' := fun z y => by
    ext v i
    simp [LinearEquiv.mul_apply, mul_assoc]

/-- Permutation action of `S_m`. -/
def π : Equiv.Perm (Fin m) →* Aut (Fin m) where
  toFun σ :=
    { toFun := fun v i => v (σ⁻¹ i)
      invFun := fun v i => v (σ i)
      map_add' := fun u v => by ext i; simp
      map_smul' := fun c v => by ext i; simp
      left_inv := fun v => by ext i; simp
      right_inv := fun v => by ext i; simp }
  map_one' := by ext v i; simp
  map_mul' := fun σ τ => by
    ext v i
    simp [LinearEquiv.mul_apply, Equiv.Perm.mul_apply]

/-- `S_m` acting on the torus by permuting coordinates. -/
def φ : Equiv.Perm (Fin m) →* MulAut (Fin m → ℂˣ) where
  toFun σ :=
    { toFun := fun z i => z (σ⁻¹ i)
      invFun := fun z i => z (σ i)
      left_inv := fun z => by ext i; simp
      right_inv := fun z => by ext i; simp
      map_mul' := fun z y => by ext i; simp }
  map_one' := by ext z i; simp
  map_mul' := fun σ τ => by
    ext z i
    simp [MulAut.mul_apply, Equiv.Perm.mul_apply]

theorem compat (σ : Equiv.Perm (Fin m)) :
    (δ m).comp (φ m σ).toMonoidHom = (MulAut.conj (π m σ)).toMonoidHom.comp (δ m) := by
  ext z v i
  simp [δ, π, φ, MulAut.conj_apply, LinearEquiv.mul_apply]

abbrev G := (Fin m → ℂˣ) ⋊[φ m] Equiv.Perm (Fin m)

def r : G m →* Aut (Fin m) := SemidirectProduct.lift (δ m) (π m) (compat m)

theorem r_apply (x : G m) (v : Fin m → ℂ) (i : Fin m) :
    r m x v i = (x.left i : ℂ) * v (x.right⁻¹ i) := rfl

theorem r_inj : Function.Injective (r m) := by
  refine (injective_iff_map_eq_one _).2 fun x hx => ?_
  have h : ∀ (v : Fin m → ℂ) i, (x.left i : ℂ) * v (x.right⁻¹ i) = v i := fun v i => by
    rw [← r_apply, hx]; rfl
  have hs : ∀ i, x.right⁻¹ i = i := fun i => by
    by_contra hne
    have := h (fun j => if j = i then 1 else 0) i
    simp only [hne, ↓reduceIte, mul_zero] at this
    exact zero_ne_one this
  have hl : ∀ i, x.left i = 1 := fun i => by
    have := h (fun _ => 1) i
    simp only [mul_one] at this
    exact Units.val_eq_one.1 this
  refine SemidirectProduct.ext (funext hl) ?_
  ext i
  have := hs i
  rw [Equiv.Perm.inv_eq_iff_eq] at this
  simp [← this]

theorem diag_comm {x y : Aut (Fin m)} (hx : actsDiagonally x) (hy : actsDiagonally y) :
    x * y = y * x := by
  obtain ⟨d, hd⟩ := hx
  obtain ⟨e, he⟩ := hy
  ext v i
  simp only [LinearEquiv.mul_apply, hd, he]
  ring

end PF12_mo_365086

open PF12_mo_365086

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365086.main) := by
  intro H
  obtain ⟨c, hc⟩ := H 0
  obtain ⟨A, -, -, hAi, P, hP⟩ := hc (Fin (c + 1)) (Fin (c + 1)) (by simp) (G (c + 1))
    (Equiv.Perm (Fin (c + 1))) (r (c + 1)) SemidirectProduct.inl SemidirectProduct.rightHom
    (r_inj _) SemidirectProduct.inl_injective SemidirectProduct.rightHom_surjective
    SemidirectProduct.range_inl_eq_ker_rightHom
    ⟨fun i j => if i = j then 1 else 0, fun z v i => by
      rw [r_apply]
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
      simp⟩
  have hbot : A = ⊥ := by
    rw [eq_bot_iff]
    intro σ hσ
    rw [Subgroup.mem_bot]
    have h1 := hP (SemidirectProduct.inr σ) (by simpa using hσ)
    have key : ∀ (z : Fin (c + 1) → ℂˣ) (v : Fin (c + 1) → ℂ) (i : Fin (c + 1)),
        (z i : ℂ) * v (σ⁻¹ i) = (z (σ⁻¹ i) : ℂ) * v (σ⁻¹ i) := by
      intro z v i
      have h2 := hP (SemidirectProduct.inl z) (by simp [one_mem])
      have hc := diag_comm _ h2 h1
      have hc' : r (c + 1) (SemidirectProduct.inl z) * r (c + 1) (SemidirectProduct.inr σ) =
          r (c + 1) (SemidirectProduct.inr σ) * r (c + 1) (SemidirectProduct.inl z) := by
        have := congrArg (fun t => P⁻¹ * t * P) hc
        simpa [mul_assoc] using this
      have := congrArg (fun f : Aut (Fin (c + 1)) => f v i) hc'
      simp only [LinearEquiv.mul_apply] at this
      rw [r_apply, r_apply] at this
      simpa [r_apply] using this
    ext i
    by_contra hne
    have hne' : σ⁻¹ i ≠ i := by
      intro h
      rw [Equiv.Perm.inv_eq_iff_eq] at h
      exact hne (by simp [← h])
    have := key (fun j => if j = i then -1 else 1) (fun _ => 1) i
    simp only [hne', ↓reduceIte, mul_one, Units.val_neg, Units.val_one] at this
    norm_num at this
  rw [hbot, Subgroup.index_bot, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
    at hAi
  have := Nat.self_le_factorial (c + 1)
  omega
