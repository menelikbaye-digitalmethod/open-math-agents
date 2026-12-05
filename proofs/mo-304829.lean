import OMAStatements.S_mo_304829
import Mathlib

/-!
Disproof, following the counterexample suggested in a comment by Ehud Meir.

1. Take `G = S_3`, realised as Mathlib's `DihedralGroup 3` (order 6, not cyclic).
2. Let `chi : G → ZMod 6` be the sign character (rotations to `1`, reflections to `-1`), and
   `psi0 : ℤ[G] → ZMod 6` the ring homomorphism extending it. Its kernel `R` is a left ideal,
   and `ℤ[G]/R` is the cyclic module `ℤ/6` on which reflections act by `-1`. The map `psi`
   induced by `psi0` on `A = ℤ[G]/R` is additive, injective, and satisfies
   `psi (g • x) = chi g * psi x`.
3. An explicit 2-cocycle `f` with values in `A` is written down (it is the factor set of the
   extension with `s^2 = 3`, `t^3 = 2`, `s t s^-1 = t^-1`). The cocycle identity is checked
   after applying `psi`, by `decide` over the 216 triples of group elements.
4. Every element of `A` is killed by 6, hence so is every 2-cocycle, hence every class in
   `H^2(G, A)`: the exponent divides 6.
5. If `m • [f] = 0` then `m • f = d c` for some 1-cochain `c`. Applying `psi` and summing the
   coboundary formula at `(t, 1), (t, t), (t, t^2)` gives `2 m = 3 psi (c t)` in `ZMod 6`, and at
   `(s, s), (1, 1)` gives `3 m = 0` in `ZMod 6`. Together these force `6 ∣ m`. So `[f]` has
   additive order 6 and the exponent of `H^2(G, A)` is exactly `6 = |G|`.
6. Since `G` is not cyclic, the claimed implication fails.
-/

open groupCohomology DihedralGroup

namespace MO304829

abbrev Gp := DihedralGroup 3
abbrev kG := MonoidAlgebra ℤ Gp

def chiF : Gp → ZMod 6
  | .r _ => 1
  | .sr _ => -1

def chi : Gp →* ZMod 6 where
  toFun := chiF
  map_one' := rfl
  map_mul' := by decide

noncomputable def psi0 : kG →+* ZMod 6 := (MonoidAlgebra.lift ℤ (ZMod 6) Gp chi).toRingHom

noncomputable def R : Ideal kG := RingHom.ker psi0

abbrev Q := kG ⧸ R

noncomputable abbrev A : Rep ℤ Gp :=
  Rep.ofModuleMonoidAlgebra.obj (ModuleCat.of kG Q)

noncomputable def psiQ : Q →+ ZMod 6 where
  toFun x := Quotient.liftOn' x psi0 (fun a b h => by
    rw [Submodule.quotientRel_def] at h
    have : psi0 (a - b) = 0 := h
    rw [map_sub, sub_eq_zero] at this
    exact this)
  map_zero' := by
    show psi0 0 = 0
    exact map_zero _
  map_add' x y := by
    induction x using Submodule.Quotient.induction_on with
    | H a =>
    induction y using Submodule.Quotient.induction_on with
    | H b =>
    show psi0 (a + b) = psi0 a + psi0 b
    exact map_add _ _ _

lemma psiQ_mk (a : kG) : psiQ (Submodule.Quotient.mk a) = psi0 a := rfl

noncomputable def toQ (x : A) : Q := x
noncomputable def ofQ (x : Q) : A := x

noncomputable def psi : A →+ ZMod 6 where
  toFun x := psiQ (toQ x)
  map_zero' := map_zero psiQ
  map_add' x y := map_add psiQ (toQ x) (toQ y)

lemma psi_ofQ (a : kG) : psi (ofQ (Submodule.Quotient.mk a)) = psi0 a := rfl

lemma psi_inj (x : A) (hx : psi x = 0) : x = 0 := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective R (toQ x)
  have h1 : psi0 a = 0 := by
    rw [← psiQ_mk, ha]; exact hx
  have h2 : (Submodule.Quotient.mk a : Q) = 0 := (Submodule.Quotient.mk_eq_zero R).2 h1
  have : toQ x = 0 := by rw [← ha, h2]
  exact this

lemma rho_toQ (g : Gp) (x : A) : toQ (A.ρ g x) = MonoidAlgebra.single g (1 : ℤ) • toQ x := by
  have := Representation.ofModule_asAlgebraHom_apply_apply (k := ℤ) (G := Gp) (M := Q)
    (MonoidAlgebra.single g 1) x
  rw [Representation.asAlgebraHom_single_one] at this
  exact this

lemma psi_rho (g : Gp) (x : A) : psi (A.ρ g x) = chi g * psi x := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective R (toQ x)
  show psiQ (toQ (A.ρ g x)) = chi g * psiQ (toQ x)
  rw [rho_toQ, ← ha, ← Submodule.Quotient.mk_smul, psiQ_mk, psiQ_mk, smul_eq_mul, map_mul]
  congr 1
  simp [psi0, MonoidAlgebra.lift_single]

noncomputable def elt (n : ZMod 6) : A := ofQ (Submodule.Quotient.mk (MonoidAlgebra.single 1 (n.val : ℤ)))

lemma psi_elt (n : ZMod 6) : psi (elt n) = n := by
  rw [elt, psi_ofQ]
  simp [psi0, MonoidAlgebra.lift_single]

def cz : Gp → Gp → ZMod 6
  | .r b, .r b' => if 3 ≤ b.val + b'.val then 2 else 0
  | .r b, .sr b' => if b'.val < b.val then 2 else 0
  | .sr b, .r b' => if 3 ≤ b.val + b'.val then 4 else 0
  | .sr b, .sr b' => if b'.val < b.val then 1 else 3

lemma cz_cocycle : ∀ g h j : Gp, chiF g * cz h j - cz (g * h) j + cz g (h * j) - cz g h = 0 := by
  decide

noncomputable def f : Gp × Gp → A := fun p => elt (cz p.1 p.2)

lemma f_mem : f ∈ cocycles₂ A := by
  rw [mem_cocycles₂_def]
  intro g h j
  apply psi_inj
  simp only [map_sub, map_add, psi_rho, f, psi_elt]
  exact cz_cocycle g h j

noncomputable def fc : cocycles₂ A := ⟨f, f_mem⟩

lemma six_smul (x : A) : (6 : ℕ) • x = 0 := by
  apply psi_inj
  rw [map_nsmul, nsmul_eq_mul]
  have : ((6 : ℕ) : ZMod 6) = 0 := rfl
  rw [this, zero_mul]

lemma all_six (y : H2 A) : (6 : ℕ) • y = 0 := by
  induction y using H2_induction_on with
  | h z =>
  have hz : (6 : ℕ) • z = 0 := by
    ext g h
    exact six_smul (z (g, h))
  rw [← map_nsmul, hz, map_zero]

lemma key (m : ℕ) (hm : (m : ℕ) • H2π A fc = 0) : ((m : ℕ) : ZMod 6) = 0 := by
  rw [← map_nsmul, H2π_eq_zero_iff] at hm
  obtain ⟨c, hc⟩ := hm
  have e : ∀ g h : Gp, (m : ZMod 6) * cz g h = chiF g * psi (c h) - psi (c (g * h)) + psi (c g) := by
    intro g h
    have := congrFun hc (g, h)
    have h2 := congrArg psi this
    simp only [d₁₂_hom_apply, map_add, map_sub, psi_rho] at h2
    rw [show chiF g = chi g from rfl, h2]
    show (m : ZMod 6) * cz g h = psi ((m : ℕ) • f (g, h))
    rw [map_nsmul, nsmul_eq_mul, f, psi_elt]
  have e1 := e (r 1) (r 0)
  have e2 := e (r 1) (r 1)
  have e3 := e (r 1) (r 2)
  have e4 := e (sr 0) (sr 0)
  have e5 := e (r 0) (r 0)
  have h1 : ((m : ZMod 6)) * 2 = 3 * psi (c (r 1)) := by
    simp only [show (r 1 * r 0 : Gp) = r 1 from rfl, show (r 1 * r 1 : Gp) = r 2 from rfl,
      show (r 1 * r 2 : Gp) = r 0 from rfl] at e1 e2 e3
    have v1 : cz (r 1) (r 0) = 0 := by decide
    have v2 : cz (r 1) (r 1) = 0 := by decide
    have v3 : cz (r 1) (r 2) = 2 := by decide
    have w : chiF (r 1) = 1 := rfl
    rw [v1, w] at e1; rw [v2, w] at e2; rw [v3, w] at e3
    linear_combination e1 + e2 + e3
  have h2 : ((m : ZMod 6)) * 3 = 0 := by
    simp only [show (sr 0 * sr 0 : Gp) = r 0 from rfl, show (r 0 * r 0 : Gp) = r 0 from rfl] at e4 e5
    have v4 : cz (sr 0) (sr 0) = 3 := by decide
    have v5 : cz (r 0) (r 0) = 0 := by decide
    have w4 : chiF (sr 0) = -1 := rfl
    have w5 : chiF (r 0) = 1 := rfl
    rw [v4, w4] at e4; rw [v5, w5] at e5
    linear_combination e4 + e5
  generalize (m : ZMod 6) = u at h1 h2
  generalize psi (c (r 1)) = v at h1
  revert u v
  decide

lemma order_six : addOrderOf (H2π A fc) = 6 := by
  rw [addOrderOf_eq_iff (by norm_num)]
  refine ⟨all_six _, fun m hm hpos h => ?_⟩
  have := (ZMod.natCast_eq_zero_iff m 6).1 (key m h)
  omega

lemma exp_six : AddMonoid.exponent (H2 A) = 6 := by
  apply Nat.dvd_antisymm
  · exact AddMonoid.exponent_dvd.2 (fun y => addOrderOf_dvd_of_nsmul_eq_zero (all_six y))
  · rw [← order_six]
    exact AddMonoid.addOrder_dvd_exponent _

end MO304829

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304829.main) := by
  intro hmain
  have hcyc := hmain MO304829.Gp MO304829.R (by
    rw [DihedralGroup.card]
    exact MO304829.exp_six)
  exact DihedralGroup.not_isCyclic (by decide) hcyc
