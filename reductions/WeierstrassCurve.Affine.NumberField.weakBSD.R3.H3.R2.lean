import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R2
-- Credit: @samuelkahessay

/-! # A varying-prime descent criterion for the analytic rank upper bound

When the analytic order exceeds the Mordell-Weil rank r, the descent lower
bound at threshold r+1 demands at least p^(r+1) classes. At a sufficiently
large prime where Sha has trivial p-torsion the Kummer cardinal is exactly
p^r. This also excludes infinite analytic order.
-/
namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2

/-- At primes of descent the Kummer exact sequence predicts the Selmer cardinal
as the product below. An analytic order of at least k should force at least
p^k classes for all sufficiently large primes p. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ k : ℕ, (k : WithTop ℤ) ≤ meromorphicOrderAt L 1 →
    ∃ B : ℕ, ∀ p : ℕ, B < p → p.Prime →
      p ^ k ≤ Nat.card (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) p).range) *
        Nat.card {x : E.tateShafarevich // p • x = 0}

/-- Arbitrarily large primes have no nonzero p-torsion in Sha. This only asks
for a sparse set of good primes and follows from the predicted finiteness of Sha. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (B : ℕ),
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∀ x : E.tateShafarevich, p • x = 0 → x = 0

/-- Mordell-Weil over the base field. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic], Module.Finite ℤ E.Point

/-- For any finitely generated abelian group, division by its torsion subgroup
does not change the multiplication-by-m index when m is coprime to its torsion
order. In particular the index then detects the rank exactly. -/
theorem card_mod_of_coprime_torsion (A : Type*) [AddCommGroup A] [Module.Finite ℤ A]
    (m : ℕ) (hm : (Nat.card (Submodule.torsion ℤ A)).Coprime m) :
    Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) m).range) = m ^ Module.finrank ℤ A := by
  let T := Submodule.torsion ℤ A
  let q := T.mkQ.toAddMonoidHom
  let H := (nsmulAddMonoidHom (α := A) m).range
  have hker : q.ker ≤ H := by
    intro x hx
    have hxT : x ∈ T := (Submodule.Quotient.mk_eq_zero T).mp hx
    obtain ⟨y, hy⟩ := hm.nsmul_right_bijective.surjective (⟨x, hxT⟩ : T)
    exact ⟨y.val, congrArg Subtype.val hy⟩
  have hmap : H.map q = (nsmulAddMonoidHom (α := A ⧸ T) m).range := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨q y, (map_nsmul q m y).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := T.mkQ_surjective y
      exact ⟨m • z, ⟨z, rfl⟩, map_nsmul q m z⟩
  change H.index = _
  rw [← H.index_map_eq (f := q) T.mkQ_surjective hker, hmap,
    AddSubgroup.index_range_nsmul, finrank_quotient_eq_of_le_torsion (le_refl T)]

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.H3 := by
  intro lower sparse fg K _ _ _ E _ L hL
  let := fg K E
  let r := Module.finrank ℤ E.Point
  by_contra! h
  have hs : ((r + 1 : ℕ) : WithTop ℤ) ≤ meromorphicOrderAt L 1 := by
    cases ho : meromorphicOrderAt L 1 with
    | top => exact le_top
    | coe z =>
      rw [ho] at h
      change (r : WithTop ℤ) < (z : WithTop ℤ) at h
      rw [← WithTop.coe_natCast, WithTop.coe_lt_coe] at h
      rw [← WithTop.coe_natCast, WithTop.coe_le_coe, Nat.cast_add, Nat.cast_one]
      exact Int.add_one_le_iff.mpr h
  obtain ⟨B, hB⟩ := lower K E L hL (r + 1) hs
  let T := Submodule.torsion ℤ E.Point
  let : Finite T := Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  obtain ⟨p, hp, prime, hSha⟩ := sparse K E (max B (Nat.card T))
  have hc : (Nat.card T).Coprime p := (prime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt Nat.card_pos (lt_of_le_of_lt (le_max_right ..) hp))).symm
  have : Unique {x : E.tateShafarevich // p • x = 0} :=
    { default := ⟨0, nsmul_zero _⟩
      uniq := fun x => Subtype.ext (hSha x.val x.property) }
  have hsize := hB p (lt_of_le_of_lt (le_max_left ..) hp) prime
  rw [card_mod_of_coprime_torsion E.Point p hc, Nat.card_unique, mul_one] at hsize
  exact (not_le_of_gt (Nat.pow_lt_pow_right prime.one_lt (Nat.lt_succ_self r))) hsize

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R2
