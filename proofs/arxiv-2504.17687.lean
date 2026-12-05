import OMAStatements.S_arxiv_2504_17687
import Mathlib

open OMA.S_arxiv_2504_17687

namespace TruncationCounterexample

-- These are the coefficients of (1-X)^2 / (1-2X).
def coeff : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | n+2 => 2^n

noncomputable def series : Coeffs 2 1 := fun i => (coeff (i 0) : ℤ_[2])

lemma restricted_series : Restricted 2 1 series := by
  intro k
  let e := Equiv.funUnique (Fin 1) ℕ
  apply ((Finset.range (k+2)).finite_toSet.preimage e.injective.injOn).subset
  intro i hi
  change i 0 ∈ Finset.range (k+2)
  apply Finset.mem_range.mpr
  by_contra! h
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h
  apply hi
  change PadicInt.toZModPow k (coeff (i 0) : ℤ_[2]) = 0
  rw [show i 0 = (k+t)+2 by omega]
  simp only [coeff, map_natCast, pow_add]
  have hz : (2 : ZMod (2^k)) ^ k = 0 := by exact_mod_cast ZMod.natCast_self (2^k)
  push_cast
  rw [hz,zero_mul]

lemma residue_cut (k D : ℕ) (x : Fin 1 → ZMod (2^k)) :
    residueValue 2 1 (cutoff 2 1 series D) k x =
      ∑ i ∈ Finset.range (D+1), (coeff i : ZMod (2^k)) * x 0 ^ i := by
  unfold residueValue
  rw [← finsum_comp_equiv (Equiv.funUnique (Fin 1) ℕ).symm]
  simp only [cutoff, Equiv.funUnique, Equiv.piUnique, Equiv.coe_fn_symm_mk, Fintype.sum_unique,
    Fintype.prod_unique, series]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (D+1)) ?_]
  · apply Finset.sum_congr rfl
    intro i hi
    simp_all [Finset.mem_range]
  · intro i hi
    contrapose! hi
    simp_all [Function.mem_support, Nat.not_le_of_lt]

lemma geom_identity {R : Type*} [CommRing R] (x : R) (d : ℕ) :
    (1-2*x) * (∑ j ∈ Finset.range (d+2), (coeff j : R)*x^j) =
      (1-x)^2 - 2^d * x^(d+2) := by
  induction d with
  | zero => simp [coeff, Finset.sum_range_succ]; ring
  | succ d ih =>
    rw [show d+1+2 = (d+2)+1 by omega, Finset.sum_range_succ, mul_add, ih]
    simp [coeff, pow_succ]
    ring

lemma at_one {R : Type*} [CommRing R] (d : ℕ) :
    ∑ j ∈ Finset.range (d+2), (coeff j : R) * (1:R)^j = 2^d := by
  have h := geom_identity (1:R) d
  simp at h ⊢
  linear_combination -h

lemma square_obstruction (k : ℕ) (y b : ℤ) (hb : Odd b) : y^2 ≠ 2^(2*k+1)*b := by
  induction k generalizing y with
  | zero =>
    norm_num
    intro h
    rcases hb with ⟨c,hc⟩
    rcases Int.even_or_odd y with ⟨z,hz⟩ | ⟨z,hz⟩
    · have : 4*(z^2-c)=2 := by rw [hz,hc] at h; linarith only [h]
      omega
    · have : 4*(z^2+z-c)=1 := by rw [hz,hc] at h; linarith only [h]
      omega
  | succ k ih =>
    intro h
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add] at h
    have hy : Even (y^2) := ⟨2^(2*k+1)*2*b, by linarith only [h]⟩
    obtain ⟨z,hz⟩ : Even y := (Int.even_pow.mp hy).1
    apply ih z
    rw [hz] at h
    linarith only [h]


lemma no_root (k : ℕ) (x : Fin 1 → ZMod (2^(2*k+2))) :
    residueValue 2 1 (cutoff 2 1 series (2*k+2)) (2*k+2) x ≠ 0 := by
  intro h
  rw [residue_cut] at h
  let X : ℤ := (x 0).val
  have castX : (X : ZMod (2^(2*k+2))) = x 0 := by simp [X]
  have hg := geom_identity (x 0) (2*k+1)
  rw [show 2*k+1+2 = 2*k+2+1 by omega, h, mul_zero] at hg
  have he : ((1-X)^2 : ℤ) ≡ 2^(2*k+1)*X^(2*k+3) [ZMOD (2^(2*k+2) : ℕ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    push_cast
    rw [castX]
    linear_combination -hg
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp he
  push_cast at ht
  have hpow : 2*k+2 = (2*k+1)+1 := by omega
  rw [hpow, pow_succ] at ht
  have hy : (1-X)^2 = 2^(2*k+1)*(X^(2*k+3)-2*t) := by linear_combination -ht
  have hev : Even ((1-X)^2) := by
    rw [hy, pow_succ]
    exact ⟨2^(2*k)*(X^(2*k+3)-2*t), by ring⟩
  obtain ⟨z,hz⟩ := (Int.even_pow.mp hev).1
  have hx : Odd X := ⟨-z, by omega⟩
  apply square_obstruction k (1-X) _ _ hy
  obtain ⟨u, hu⟩ := hx.pow (n := 2*k+3)
  exact ⟨u-t, by omega⟩

lemma mass_zero_eq (a b : Coeffs 2 1) : rootMass 2 1 a 0 = rootMass 2 1 b 0 := by
  unfold rootMass
  have ha : ∀ x, residueValue 2 1 a 0 x = 0 := by
    intro x
    change (_ : ZMod 1) = 0
    exact Subsingleton.elim _ _
  have hb : ∀ x, residueValue 2 1 b 0 x = 0 := by
    intro x
    change (_ : ZMod 1) = 0
    exact Subsingleton.elim _ _
  simp only [ha, hb]

lemma mass_eq_of_zeta_eq (a b : Coeffs 2 1) (h : zetaCoeff 2 1 a = zetaCoeff 2 1 b) (k : ℕ) :
    rootMass 2 1 a k = rootMass 2 1 b k := by
  induction k with
  | zero => exact mass_zero_eq a b
  | succ k ih =>
    have hk := congrFun h k
    unfold zetaCoeff at hk
    linarith

end TruncationCounterexample

open TruncationCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_17687.main) := by
  intro hall
  obtain ⟨N,hN⟩ := hall 2 1 series restricted_series
  let D := 2*N+2
  have eqM := mass_eq_of_zeta_eq _ _ ((hN D (by dsimp [D]; omega)).trans
    (hN (D+1) (by dsimp [D]; omega)).symm) D
  let A := {x : Fin 1 → ZMod (2^D) // residueValue 2 1 (cutoff 2 1 series D) D x = 0}
  let B := {x : Fin 1 → ZMod (2^D) // residueValue 2 1 (cutoff 2 1 series (D+1)) D x = 0}
  haveI : IsEmpty A := ⟨fun x => no_root N x.val x.property⟩
  haveI : Nonempty B := by
    refine ⟨⟨fun _ => 1, ?_⟩⟩
    rw [residue_cut]
    change (∑ j ∈ Finset.range (D+2), (coeff j : ZMod (2^D)) * 1^j) = 0
    rw [at_one]
    exact_mod_cast ZMod.natCast_self (2^D)
  have hB : 0 < Nat.card B := Nat.card_pos
  change (Nat.card A : ℚ) / _ = (Nat.card B : ℚ) / _ at eqM
  rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_div] at eqM
  have hpos : 0 < (Nat.card B : ℚ) / (2:ℚ)^(1*D) := by positivity
  linarith
