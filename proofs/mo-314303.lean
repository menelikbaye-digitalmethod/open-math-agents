import OMAStatements.S_mo_314303
import Mathlib

namespace OMA.P314303

open OMA.S_mo_314303 Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- An element of `ℤ_[p]` with nonzero reduction mod `p` is a unit. -/
lemma isUnit_of_toZMod_ne_zero {x : ℤ_[p]} (hx : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  by_contra h
  apply hx
  have hm : x ∈ IsLocalRing.maximalIdeal ℤ_[p] := h
  rw [← PadicInt.ker_toZMod] at hm
  exact hm

/-- An element of `ℤ_[p]` with zero reduction mod `p` has norm `< 1`. -/
lemma norm_lt_one_of_toZMod_eq_zero {x : ℤ_[p]} (hx : PadicInt.toZMod x = 0) : ‖x‖ < 1 := by
  have hm : x ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := hx
  rw [PadicInt.ker_toZMod] at hm
  exact PadicInt.mem_nonunits.mp hm

/-- A primitive `d`-th root of unity in `ZMod p` for `d ∣ p - 1`. -/
lemma exists_prim_zmod {d : ℕ} (hd : d ∣ p - 1) : ∃ ζ : ZMod p, IsPrimitiveRoot ζ d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  have hpg : IsPrimitiveRoot (g : ZMod p) (p - 1) := by
    rw [IsPrimitiveRoot.coe_units_iff, ← hord]
    exact IsPrimitiveRoot.orderOf g
  obtain ⟨k, hk⟩ := hd
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  exact ⟨(g : ZMod p) ^ k, hpg.pow hp1 (by rw [hk, mul_comm])⟩

/-- Hensel lifting: a primitive `d`-th root of unity in `ℤ_[p]` for `d ∣ p - 1`. -/
lemma exists_prim {d : ℕ} (hd : d ∣ p - 1) : ∃ ζ : ℤ_[p], IsPrimitiveRoot ζ d := by
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hp1
  have hdp : d < p := lt_of_le_of_lt (Nat.le_of_dvd hp1 hd) (Nat.sub_lt (Fact.out : p.Prime).pos one_pos)
  obtain ⟨ζ0, hζ0⟩ := exists_prim_zmod (p := p) hd
  set a : ℤ_[p] := ((ζ0.val : ℕ) : ℤ_[p]) with ha_def
  have ha : PadicInt.toZMod a = ζ0 := by rw [ha_def, map_natCast, ZMod.natCast_zmod_val]
  set F : ℤ[X] := X ^ d - 1 with hF
  have hFa : F.aeval a = a ^ d - 1 := by simp [hF]
  have hF'a : F.derivative.aeval a = (d : ℤ_[p]) * a ^ (d - 1) := by
    simp [hF, Polynomial.derivative_X_pow]
  have hζ0ne : ζ0 ≠ 0 := hζ0.ne_zero (Nat.pos_iff_ne_zero.mp hd0)
  have hdz : (d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => absurd (Nat.le_of_dvd hd0 h) (not_le.mpr hdp)
  have hunit : IsUnit (F.derivative.aeval a) := by
    rw [hF'a]
    apply isUnit_of_toZMod_ne_zero
    rw [map_mul, map_pow, map_natCast, ha]
    exact mul_ne_zero hdz (pow_ne_zero _ hζ0ne)
  have hn1 : ‖F.derivative.aeval a‖ = 1 := PadicInt.isUnit_iff.mp hunit
  have hnorm : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
    rw [hn1, one_pow, hFa]
    apply norm_lt_one_of_toZMod_eq_zero
    rw [map_sub, map_pow, map_one, ha, hζ0.pow_eq_one, sub_self]
  obtain ⟨z, hz, hza, -, -⟩ := hensels_lemma hnorm
  have hz1 : z ^ d = 1 := by
    have : F.aeval z = z ^ d - 1 := by simp [hF]
    rw [this] at hz
    exact sub_eq_zero.mp hz
  have hzr : PadicInt.toZMod z = ζ0 := by
    rw [hn1] at hza
    have hm : z - a ∈ IsLocalRing.maximalIdeal ℤ_[p] := PadicInt.mem_nonunits.mpr hza
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, sub_eq_zero] at hm
    rw [hm, ha]
  refine ⟨z, hz1, fun l hl => ?_⟩
  apply hζ0.dvd_of_pow_eq_one
  rw [← hzr, ← map_pow, hl, map_one]

lemma card_ne_zero_dvd (G : Type) [Fintype G] (hd : Nat.card G ∣ p - 1) :
    IsUnit (Nat.card G : ℤ_[p]) := by
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hd0 : 0 < Nat.card G := Nat.pos_of_dvd_of_pos hd hp1
  have hdp : Nat.card G < p :=
    lt_of_le_of_lt (Nat.le_of_dvd hp1 hd) (Nat.sub_lt (Fact.out : p.Prime).pos one_pos)
  apply isUnit_of_toZMod_ne_zero
  rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd hd0 h) (not_le.mpr hdp)

theorem main_proof (p : ℕ) [Fact p.Prime] (G : Type) [CommGroup G] [Fintype G] [IsCyclic G]
    (hd : Nat.card G ∣ p - 1) :
    Finite (G →* ℤ_[p]ˣ) ∧ ∑ᶠ χ : G →* ℤ_[p]ˣ, e p G χ = 1 := by
  classical
  obtain ⟨ζ, hζ⟩ := exists_prim (p := p) hd
  have hpos : 0 < Nat.card G := Nat.card_pos
  have : NeZero (Nat.card G) := ⟨hpos.ne'⟩
  have hE : HasEnoughRootsOfUnity ℤ_[p] (Nat.card G) :=
    ⟨⟨ζ, hζ⟩, rootsOfUnity.isCyclic ℤ_[p] (Nat.card G)⟩
  have hE' : HasEnoughRootsOfUnity ℤ_[p] (Monoid.exponent G) := by
    rw [IsCyclic.exponent_eq_card]; exact hE
  have hfin : Finite (G →* ℤ_[p]ˣ) := inferInstance
  refine ⟨hfin, ?_⟩
  let : Fintype (G →* ℤ_[p]ˣ) := Fintype.ofFinite _
  have hcard : Fintype.card (G →* ℤ_[p]ˣ) = Nat.card G := by
    rw [Fintype.card_eq_nat_card]
    exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℤ_[p]
  -- orthogonality
  have orth : ∀ σ : G, ∑ χ : G →* ℤ_[p]ˣ, (χ σ : ℤ_[p]) =
      if σ = 1 then (Nat.card G : ℤ_[p]) else 0 := by
    intro σ
    split_ifs with h
    · subst h
      simp [hcard]
    · obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℤ_[p] h
      have hS : ∑ χ : G →* ℤ_[p]ˣ, (χ σ : ℤ_[p]) =
          (ψ σ : ℤ_[p]) * ∑ χ : G →* ℤ_[p]ˣ, (χ σ : ℤ_[p]) := by
        rw [Finset.mul_sum]
        exact (Fintype.sum_equiv (Equiv.mulLeft ψ) _ _ (fun χ => by
          simp [Equiv.coe_mulLeft, MonoidHom.mul_apply, Units.val_mul])).symm
      have hne : (ψ σ : ℤ_[p]) - 1 ≠ 0 := by
        rw [sub_ne_zero]
        intro h'
        exact hψ (Units.val_eq_one.mp h')
      have h0 : ((ψ σ : ℤ_[p]) - 1) * ∑ χ : G →* ℤ_[p]ˣ, (χ σ : ℤ_[p]) = 0 := by
        rw [sub_mul, one_mul, ← hS, sub_self]
      exact (mul_eq_zero.mp h0).resolve_left hne
  rw [finsum_eq_sum_of_fintype]
  unfold e
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hinner : ∀ σ : G, ∑ χ : G →* ℤ_[p]ˣ, MonoidAlgebra.single σ (χ σ : ℤ_[p]) =
      MonoidAlgebra.single σ (if σ = 1 then (Nat.card G : ℤ_[p]) else 0) := by
    intro σ
    rw [← orth σ]
    exact (map_sum (MonoidAlgebra.singleAddHom (R := ℤ_[p]) σ) (fun χ : G →* ℤ_[p]ˣ => (χ σ : ℤ_[p])) Finset.univ).symm
  simp_rw [hinner]
  rw [Finset.sum_eq_single (1 : G) (fun b _ hb => by simp [hb]) (by simp)]
  rw [if_pos rfl, MonoidAlgebra.smul_single', Ring.inverse_mul_cancel _ (card_ne_zero_dvd G hd)]
  rfl

end OMA.P314303

theorem OMA.solution : type_of% @OMA.S_mo_314303.main := by
  intro p _ G _ _ _ hd
  exact OMA.P314303.main_proof p G hd
