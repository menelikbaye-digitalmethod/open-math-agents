import OMAReductions.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H2_R1_H1_R1
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Prime-coordinate extension of universal spectra in odd cyclic groups

We prove `OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H2_R1_H1_R1.H1`: if `M` is odd and `p`
is an odd prime not dividing `M`, then the common-spectrum property for tiling complements lifts
from `ZMod M` to `ZMod (M * p)`.

The core algebraic step is Tijdeman's dilation lemma in `AddMonoidAlgebra (ZMod p) (ZMod (M * p))`:
whenever `A ⊕ B = ZMod (M * p)` and `p ∤ |A|`, Frobenius gives `(p • A) ⊕ B = ZMod (M * p)`.
Splitting according to whether `p ∣ |A|` or `p ∣ |B|` then reduces the family of tiling complements
to `ZMod M`, and the lifted spectrum is `Γ_M × {0}` in the first case and `Γ_M × ZMod p` in the
second case.
-/

namespace OMA.FugledeZhouPrimeExtension

open Finset

private lemma card_of_tiling {N : ℕ} [NeZero N] {A B : Finset (ZMod N)}
    (htile : ∀ z : ZMod N, ∃! q : A × B, q.1.1 + q.2.1 = z) :
    A.card * B.card = N := by
  classical
  let f : A × B → ZMod N := fun q => q.1.1 + q.2.1
  have hbij : Function.Bijective f := by
    constructor
    · intro q₁ q₂ h
      obtain ⟨q, _, hu⟩ := htile (f q₁)
      exact (hu q₁ rfl).trans (hu q₂ h.symm).symm
    · intro z
      obtain ⟨q, hq, _⟩ := htile z
      exact ⟨q, hq⟩
  have hcard := Fintype.card_of_bijective hbij
  simpa [Fintype.card_prod, ZMod.card] using hcard

private lemma coeff_finset_sum {p N : ℕ} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (F : ι → AddMonoidAlgebra (ZMod p) (ZMod N)) (z : ZMod N) :
    (∑ i ∈ s, F i).coeff z = ∑ i ∈ s, (F i).coeff z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]

private lemma sum_single_mul_apply {p N : ℕ} [NeZero p] [NeZero N]
    (A B : Finset (ZMod N)) (f g : ZMod N → ZMod N) (z : ZMod N) :
    ((∑ a ∈ A, AddMonoidAlgebra.single (f a) (1 : ZMod p)) *
      (∑ b ∈ B, AddMonoidAlgebra.single (g b) (1 : ZMod p))).coeff z =
      (((Finset.univ.filter (fun q : A × B => f q.1.1 + g q.2.1 = z)).card : ℕ) : ZMod p) := by
  classical
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, AddMonoidAlgebra.single_mul_single, one_mul]
  rw [coeff_finset_sum]
  simp_rw [coeff_finset_sum, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hsum :
      (∑ a ∈ A, ∑ b ∈ B, if f a + g b = z then (1 : ZMod p) else 0) =
        ∑ q : A × B, if f q.1.1 + g q.2.1 = z then (1 : ZMod p) else 0 := by
    rw [Fintype.sum_prod_type]
    rw [← Finset.sum_attach A]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_attach B]
    rfl
  rw [hsum, Finset.sum_boole]

private lemma single_mul_all {p N : ℕ} [NeZero p] [NeZero N] (x : ZMod N) :
    AddMonoidAlgebra.single x (1 : ZMod p) *
      (∑ z : ZMod N, AddMonoidAlgebra.single z (1 : ZMod p)) =
      ∑ z : ZMod N, AddMonoidAlgebra.single z (1 : ZMod p) := by
  rw [Finset.mul_sum]
  simp_rw [AddMonoidAlgebra.single_mul_single, one_mul]
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)

private lemma sum_single_mul_all {p N : ℕ} [NeZero p] [NeZero N] (A : Finset (ZMod N)) :
    (∑ a ∈ A, AddMonoidAlgebra.single a (1 : ZMod p)) *
      (∑ z : ZMod N, AddMonoidAlgebra.single z (1 : ZMod p)) =
      (A.card : ZMod p) • (∑ z : ZMod N, AddMonoidAlgebra.single z (1 : ZMod p)) := by
  rw [Finset.sum_mul]
  simp_rw [single_mul_all]
  rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]

private lemma pow_mul_all {p N : ℕ} [NeZero p] [NeZero N] (A : Finset (ZMod N)) :
    ∀ k : ℕ,
      (∑ a ∈ A, AddMonoidAlgebra.single a (1 : ZMod p)) ^ k *
        (∑ z : ZMod N, AddMonoidAlgebra.single z (1 : ZMod p)) =
        ((A.card : ZMod p) ^ k) • (∑ z : ZMod N, AddMonoidAlgebra.single z (1 : ZMod p))
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, mul_assoc, sum_single_mul_all, mul_smul_comm, pow_mul_all A k, smul_smul,
        pow_succ']

/-- Tijdeman's dilation lemma modulo a prime `p`: if `A ⊕ B = ZMod N` and `p ∤ |A|`, then
`(p • A) ⊕ B = ZMod N` (in particular `a ↦ p * a` is injective on `A`). -/
private lemma mul_prime_tiling {p N : ℕ} [NeZero N] (hp : p.Prime)
    {A B : Finset (ZMod N)}
    (htile : ∀ z : ZMod N, ∃! q : A × B, q.1.1 + q.2.1 = z)
    (hndvd : ¬ p ∣ A.card) :
    ∀ z : ZMod N, ∃! q : A × B, (p : ZMod N) * q.1.1 + q.2.1 = z := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hcharR : CharP (AddMonoidAlgebra (ZMod p) (ZMod N)) p := by
    refine ⟨fun k => ?_⟩
    constructor
    · intro hk
      have h0 : ((k : AddMonoidAlgebra (ZMod p) (ZMod N)).coeff (0 : ZMod N)) = 0 := by
        rw [hk]; simp
      have hcast : ((k : AddMonoidAlgebra (ZMod p) (ZMod N)).coeff (0 : ZMod N)) = (k : ZMod p) := by
        rw [AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      rw [hcast] at h0
      exact (ZMod.natCast_eq_zero_iff k p).mp h0
    · intro hd
      ext z
      rw [AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.coeff_single]
      simp [(ZMod.natCast_eq_zero_iff k p).mpr hd]
  let fA : AddMonoidAlgebra (ZMod p) (ZMod N) := ∑ a ∈ A, AddMonoidAlgebra.single a (1 : ZMod p)
  let fB : AddMonoidAlgebra (ZMod p) (ZMod N) := ∑ b ∈ B, AddMonoidAlgebra.single b (1 : ZMod p)
  let fAll : AddMonoidAlgebra (ZMod p) (ZMod N) := ∑ z : ZMod N, AddMonoidAlgebra.single z (1 : ZMod p)
  have hAB : fA * fB = fAll := by
    ext z
    dsimp only [fA, fB]
    rw [sum_single_mul_apply A B (fun x => x) (fun x => x) z]
    have hcard1 : (Finset.univ.filter (fun q : A × B => q.1.1 + q.2.1 = z)).card = 1 := by
      obtain ⟨q, hq, hu⟩ := htile z
      rw [Finset.card_eq_one]
      refine ⟨q, ?_⟩
      ext q'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hu q' h, fun h => h ▸ hq⟩
    have hallz : fAll.coeff z = (1 : ZMod p) := by
      dsimp only [fAll]
      rw [coeff_finset_sum]
      simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [hcard1, Nat.cast_one, hallz]
  have hfAp : fA ^ p = ∑ a ∈ A, AddMonoidAlgebra.single ((p : ZMod N) * a) (1 : ZMod p) := by
    dsimp only [fA]
    have hsum := map_sum (frobenius (AddMonoidAlgebra (ZMod p) (ZMod N)) p)
      (fun a => AddMonoidAlgebra.single a (1 : ZMod p)) A
    simp only [frobenius_def] at hsum
    rw [hsum]
    apply Finset.sum_congr rfl
    intro a _
    rw [AddMonoidAlgebra.single_pow, one_pow, nsmul_eq_mul]
  have hA_ne : (A.card : ZMod p) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.natCast_eq_zero_iff A.card p).mp h0)
  have hfermat : (A.card : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hA_ne
  have hpow : fA ^ p = fA ^ (p - 1) * fA := by
    rw [← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
  have hprod : (∑ a ∈ A, AddMonoidAlgebra.single ((p : ZMod N) * a) (1 : ZMod p)) * fB = fAll := by
    calc
      (∑ a ∈ A, AddMonoidAlgebra.single ((p : ZMod N) * a) (1 : ZMod p)) * fB
          = fA ^ p * fB := by rw [hfAp]
      _ = fA ^ (p - 1) * (fA * fB) := by rw [hpow, mul_assoc]
      _ = fA ^ (p - 1) * fAll := by rw [hAB]
      _ = ((A.card : ZMod p) ^ (p - 1)) • fAll := pow_mul_all A (p - 1)
      _ = fAll := by rw [hfermat, one_smul]
  let c (z : ZMod N) : ℕ :=
    (Finset.univ.filter (fun q : A × B => (p : ZMod N) * q.1.1 + q.2.1 = z)).card
  have hc_pos : ∀ z : ZMod N, 1 ≤ c z := by
    intro z
    have hz : (c z : ZMod p) = 1 := by
      have h1 := congrArg (fun g : AddMonoidAlgebra (ZMod p) (ZMod N) => g.coeff z) hprod
      dsimp only [fB] at h1
      rw [sum_single_mul_apply A B (fun a => (p : ZMod N) * a) (fun b => b) z] at h1
      have hallz : fAll.coeff z = (1 : ZMod p) := by
        dsimp only [fAll]
        rw [coeff_finset_sum]
        simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      rw [hallz] at h1
      exact h1
    by_contra h0
    have hcz0 : c z = 0 := by omega
    rw [hcz0, Nat.cast_zero] at hz
    exact zero_ne_one hz
  have hc_sum : ∑ z : ZMod N, c z = ∑ _z : ZMod N, 1 := by
    have hfib : (∑ z : ZMod N, c z) = Fintype.card (A × B) := by
      dsimp only [c]
      rw [← Finset.card_eq_sum_card_fiberwise (f := fun q : A × B => (p : ZMod N) * q.1.1 + q.2.1)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      rfl
    rw [hfib, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, card_of_tiling htile,
      Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one]
  have hc_one : ∀ z : ZMod N, c z = 1 := by
    have hdiff : ∑ z : ZMod N, (c z - 1) = 0 := by
      have hsub : (∑ z : ZMod N, (c z - 1)) + ∑ _z : ZMod N, 1 = ∑ z : ZMod N, c z := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro z _
        exact Nat.sub_add_cancel (hc_pos z)
      omega
    intro z
    have hz0 : c z - 1 = 0 :=
      (Finset.sum_eq_zero_iff.mp hdiff) z (Finset.mem_univ z)
    have hge := hc_pos z
    omega
  intro z
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp (hc_one z)
  have hmem : q ∈ Finset.univ.filter (fun q : A × B => (p : ZMod N) * q.1.1 + q.2.1 = z) := by
    rw [hq]; exact Finset.mem_singleton_self q
  refine ⟨q, (Finset.mem_filter.mp hmem).2, fun q' hq' => ?_⟩
  have hmem' : q' ∈ Finset.univ.filter (fun q : A × B => (p : ZMod N) * q.1.1 + q.2.1 = z) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'⟩
  rw [hq, Finset.mem_singleton] at hmem'
  exact hmem'

section Maps

variable {M p : ℕ} [NeZero M] [NeZero (M * p)]

private def iotaM (M p : ℕ) [NeZero M] [NeZero (M * p)] : ZMod M →+ ZMod (M * p) :=
  ZMod.lift M ⟨{
    toFun := fun z => ((p : ℤ) * z : ℤ)
    map_zero' := by simp
    map_add' := fun a b => by push_cast; ring }, by
    have h : ((p : ℤ) * (M : ℤ) : ZMod (M * p)) = (((M * p : ℕ) : ZMod (M * p))) := by
      push_cast; ring
    simpa [ZMod.natCast_self] using h⟩

private def kappaP (M p : ℕ) [NeZero p] [NeZero (M * p)] : ZMod p →+ ZMod (M * p) :=
  ZMod.lift p ⟨{
    toFun := fun z => ((M : ℤ) * z : ℤ)
    map_zero' := by simp
    map_add' := fun a b => by push_cast; ring }, by
    have h : ((M : ℤ) * (p : ℤ) : ZMod (M * p)) = (((M * p : ℕ) : ZMod (M * p))) := by
      push_cast; ring
    simpa [ZMod.natCast_self] using h⟩

private lemma iotaM_intCast {M p : ℕ} [NeZero M] [NeZero (M * p)] (z : ℤ) :
    iotaM M p (z : ZMod M) = (((p : ℤ) * z : ℤ) : ZMod (M * p)) := by
  simp [iotaM]

private lemma kappaP_intCast {M p : ℕ} [NeZero p] [NeZero (M * p)] (z : ℤ) :
    kappaP M p (z : ZMod p) = (((M : ℤ) * z : ℤ) : ZMod (M * p)) := by
  simp [kappaP]

private def piM (M p : ℕ) : ZMod (M * p) →+* ZMod M :=
  ZMod.castHom (dvd_mul_right M p) (ZMod M)

private def piP (M p : ℕ) : ZMod (M * p) →+* ZMod p :=
  ZMod.castHom (dvd_mul_left p M) (ZMod p)

private lemma iotaM_mul (u : ZMod M) (b : ZMod (M * p)) :
    iotaM M p u * b = iotaM M p (u * piM M p b) := by
  set a : ℤ := (u.val : ℤ)
  set c : ℤ := (b.val : ℤ)
  have hu : u = (a : ZMod M) := by simp [a]
  have hb : b = (c : ZMod (M * p)) := by simp [c]
  have hpi : piM M p b = (c : ZMod M) := by rw [hb, map_intCast]
  rw [hu, hpi, ← Int.cast_mul, iotaM_intCast, iotaM_intCast, hb]
  push_cast
  ring

private lemma kappaP_mul [NeZero p] (v : ZMod p) (b : ZMod (M * p)) :
    kappaP M p v * b = kappaP M p (v * piP M p b) := by
  set a : ℤ := (v.val : ℤ)
  set c : ℤ := (b.val : ℤ)
  have hv : v = (a : ZMod p) := by simp [a]
  have hb : b = (c : ZMod (M * p)) := by simp [c]
  have hpi : piP M p b = (c : ZMod p) := by rw [hb, map_intCast]
  rw [hv, hpi, ← Int.cast_mul, kappaP_intCast, kappaP_intCast, hb]
  push_cast
  ring

private lemma iotaM_injective (hp : 0 < p) : Function.Injective (iotaM M p) := by
  intro u₁ u₂ h
  have h0 : iotaM M p (u₁ - u₂) = 0 := by rw [map_sub, h, sub_self]
  set d := u₁ - u₂
  have hd : d = ((d.val : ℤ) : ZMod M) := by simp
  rw [hd, iotaM_intCast] at h0
  have hnat : ((p * d.val : ℕ) : ZMod (M * p)) = 0 := by
    simpa [Nat.cast_mul] using h0
  have hdvd : M * p ∣ p * d.val := (ZMod.natCast_eq_zero_iff (p * d.val) (M * p)).mp hnat
  have hdvd' : M ∣ d.val := by
    rw [mul_comm M p] at hdvd
    exact (Nat.mul_dvd_mul_iff_left hp).mp hdvd
  have hdz : d.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' d.val_lt
  have hd0 : d = 0 := by
    rw [hd, hdz]; simp
  exact sub_eq_zero.mp hd0

private lemma iotaM_add_kappaP_injective [NeZero p] (hcop : M.Coprime p) :
    Function.Injective (fun uv : ZMod M × ZMod p => iotaM M p uv.1 + kappaP M p uv.2) := by
  intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
  have hsub : iotaM M p (u₁ - u₂) + kappaP M p (v₁ - v₂) = 0 := by
    simp only [map_sub]
    linear_combination h
  set u := u₁ - u₂
  set v := v₁ - v₂
  have hu_eq : u = ((u.val : ℤ) : ZMod M) := by simp
  have hv_eq : v = ((v.val : ℤ) : ZMod p) := by simp
  rw [hu_eq, hv_eq, iotaM_intCast, kappaP_intCast] at hsub
  have hnat : ((p * u.val + M * v.val : ℕ) : ZMod (M * p)) = 0 := by
    simpa [Nat.cast_add, Nat.cast_mul] using hsub
  have hdvd : M * p ∣ p * u.val + M * v.val :=
    (ZMod.natCast_eq_zero_iff _ _).mp hnat
  have hM_dvd : M ∣ p * u.val := by
    have h1 : M ∣ p * u.val + M * v.val := (dvd_mul_right M p).trans hdvd
    exact (Nat.dvd_add_left (dvd_mul_right M v.val)).mp h1
  have hu_dvd : M ∣ u.val := hcop.dvd_of_dvd_mul_left hM_dvd
  have hu0 : u.val = 0 := Nat.eq_zero_of_dvd_of_lt hu_dvd u.val_lt
  have hp_dvd : p ∣ M * v.val := by
    have h1 : p ∣ p * u.val + M * v.val := (dvd_mul_left p M).trans hdvd
    exact (Nat.dvd_add_right (dvd_mul_right p u.val)).mp h1
  have hv_dvd : p ∣ v.val := hcop.symm.dvd_of_dvd_mul_left hp_dvd
  have hv0 : v.val = 0 := Nat.eq_zero_of_dvd_of_lt hv_dvd v.val_lt
  have hu_z : u = 0 := by rw [hu_eq, hu0]; simp
  have hv_z : v = 0 := by rw [hv_eq, hv0]; simp
  exact Prod.ext (sub_eq_zero.mp hu_z) (sub_eq_zero.mp hv_z)

private lemma sum_omega_eq_zero {p : ℕ} [NeZero p] (hp : p.Prime)
    (ω : AddChar (ZMod p) ℂ)
    (hω : ∀ z : ℤ, ω (z : ZMod p) = Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (p : ℂ)))
    {v : ZMod p} (hv : v ≠ 0) :
    ∑ y : ZMod p, ω (v * y) = 0 := by
  have hshift : ω v * (∑ y : ZMod p, ω (v * y)) = ∑ y : ZMod p, ω (v * y) := by
    rw [Finset.mul_sum]
    have hterm : ∀ y : ZMod p, ω v * ω (v * y) = ω (v * (y + 1)) := by
      intro y
      rw [← AddChar.map_add_eq_mul]
      congr 1; ring
    simp_rw [hterm]
    exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ (fun _ => rfl)
  have hne1 : ω v ≠ 1 := by
    have hv_eq : v = ((v.val : ℤ) : ZMod p) := by simp
    intro h1
    rw [hv_eq, hω, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hdiv : ((v.val : ℤ) : ℂ) / (p : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ hpi
      linear_combination hn
    have hmul : ((v.val : ℤ) : ℂ) = (n : ℂ) * (p : ℂ) := (div_eq_iff hpC).mp hdiv
    have hint : (v.val : ℤ) = n * (p : ℤ) := by exact_mod_cast hmul
    have hvpos : 0 < v.val := Nat.pos_of_ne_zero (fun h0 => hv (by rw [hv_eq, h0]; simp))
    have hvlt : v.val < p := v.val_lt
    have hn_pos : 0 < n := by nlinarith
    have hn_lt : n < 1 := by nlinarith
    omega
  have hfac : (ω v - 1) * (∑ y : ZMod p, ω (v * y)) = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)

end Maps

end OMA.FugledeZhouPrimeExtension

theorem OMA.solution :
    OMA.R_Fuglede_FugledeConjecture_variants_dim_1_R1_H2_R1_H1_R1.H1 := by
  classical
  intro M p instM instMp hModd hpodd hp hndvd ih χ hχ A ℬ htile
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hemp : ℬ = ∅
  · subst ℬ; exact ⟨{0}, by simp⟩
  obtain ⟨B₀, hB₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
  have hcop : M.Coprime p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  have hcard0 : A.card * B₀.card = M * p := OMA.FugledeZhouPrimeExtension.card_of_tiling (htile B₀ hB₀)
  have hApos : 0 < A.card := by
    have hMp : 0 < M * p := Nat.pos_of_ne_zero (NeZero.ne (M * p))
    by_contra h0; simp [show A.card = 0 by omega] at hcard0; omega
  have hBcard (B : Finset (ZMod (M * p))) (hB : B ∈ ℬ) : B.card = B₀.card :=
    Nat.eq_of_mul_eq_mul_left hApos
      ((OMA.FugledeZhouPrimeExtension.card_of_tiling (htile B hB)).trans hcard0.symm)
  let ι := OMA.FugledeZhouPrimeExtension.iotaM M p
  let κ := OMA.FugledeZhouPrimeExtension.kappaP M p
  let πM := OMA.FugledeZhouPrimeExtension.piM M p
  let πP := OMA.FugledeZhouPrimeExtension.piP M p
  let ψ : AddChar (ZMod M) ℂ := χ.compAddMonoidHom ι
  have hψ : ∀ z : ℤ, ψ (z : ZMod M) =
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (M : ℂ)) := by
    intro z
    change χ (ι (z : ZMod M)) = _
    rw [OMA.FugledeZhouPrimeExtension.iotaM_intCast, hχ]
    congr 1
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    push_cast
    field_simp [hpC]
  let ω : AddChar (ZMod p) ℂ := χ.compAddMonoidHom κ
  have hω : ∀ z : ℤ, ω (z : ZMod p) =
      Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (p : ℂ)) := by
    intro z
    change χ (κ (z : ZMod p)) = _
    rw [OMA.FugledeZhouPrimeExtension.kappaP_intCast, hχ]
    congr 1
    have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    push_cast
    field_simp [hMC]
  let crt : ZMod (M * p) ≃+* ZMod M × ZMod p := ZMod.chineseRemainder hcop
  have hcrt_fst (z : ZMod (M * p)) : (crt z).1 = πM z := by
    have hz : z = (z.val : ZMod (M * p)) := by simp
    rw [hz, map_natCast, Prod.fst_natCast, map_natCast]
  have hcrt_snd (z : ZMod (M * p)) : (crt z).2 = πP z := by
    have hz : z = (z.val : ZMod (M * p)) := by simp
    rw [hz, map_natCast, Prod.snd_natCast, map_natCast]
  by_cases hpA : p ∣ A.card
  · -- Case 1: `p ∣ A.card`, hence `¬ p ∣ B.card` for every `B ∈ ℬ`.
    have hnpB0 : ¬ p ∣ B₀.card := by
      intro hpB
      obtain ⟨a', ha'⟩ := hpA
      obtain ⟨b', hb'⟩ := hpB
      have hsq : p * p ∣ M * p := by
        rw [← hcard0, ha', hb']
        exact ⟨a' * b', by ring⟩
      have hdvd : p ∣ M := by
        rw [mul_comm M p] at hsq
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hsq
      exact hndvd hdvd
    let A₀ : Finset (ZMod M) := (A.filter (fun a => πP a = 0)).image πM
    let fB (B : Finset (ZMod (M * p))) : Finset (ZMod M) :=
      B.image (fun b => (p : ZMod M) * πM b)
    let ℬ' : Finset (Finset (ZMod M)) := ℬ.image fB
    have hdil (B : Finset (ZMod (M * p))) (hB : B ∈ ℬ) :
        ∀ z : ZMod (M * p), ∃! q : A × B, q.1.1 + (p : ZMod (M * p)) * q.2.1 = z := by
      have hcomm : ∀ z : ZMod (M * p), ∃! q : B × A, q.1.1 + q.2.1 = z := by
        intro z
        obtain ⟨⟨a, b⟩, hab, hu⟩ := htile B hB z
        refine ⟨(b, a), by dsimp only; rw [add_comm]; exact hab, fun ⟨b', a'⟩ h' => ?_⟩
        have heq := hu (a', b') (by dsimp only at h' ⊢; rw [add_comm]; exact h')
        exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      have hnpB : ¬ p ∣ B.card := (hBcard B hB).symm ▸ hnpB0
      have hd := OMA.FugledeZhouPrimeExtension.mul_prime_tiling hp hcomm hnpB
      intro z
      obtain ⟨⟨b, a⟩, hba, hu⟩ := hd z
      refine ⟨(a, b), by dsimp only; rw [add_comm]; exact hba, fun ⟨a', b'⟩ h' => ?_⟩
      have heq := hu (b', a') (by dsimp only at h' ⊢; rw [add_comm]; exact h')
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    have hproj_inj (B : Finset (ZMod (M * p))) (hB : B ∈ ℬ) :
        Set.InjOn (fun b => (p : ZMod M) * πM b) (B : Set (ZMod (M * p))) := by
      intro b₁ hb₁ b₂ hb₂ heq
      have hA_ne : A.Nonempty := Finset.card_pos.mp hApos
      obtain ⟨a, ha⟩ := hA_ne
      have hp_eq : (p : ZMod (M * p)) * b₁ = (p : ZMod (M * p)) * b₂ := by
        apply crt.injective
        apply Prod.ext
        · rw [hcrt_fst, hcrt_fst]; simp only [map_mul, map_natCast, heq]
        · rw [hcrt_snd, hcrt_snd]; simp only [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
      have hsame : a + (p : ZMod (M * p)) * b₁ = a + (p : ZMod (M * p)) * b₂ := by rw [hp_eq]
      obtain ⟨q, _, hu⟩ := hdil B hB (a + (p : ZMod (M * p)) * b₁)
      have h1 := hu (⟨a, ha⟩, ⟨b₁, hb₁⟩) rfl
      have h2 := hu (⟨a, ha⟩, ⟨b₂, hb₂⟩) hsame.symm
      exact congrArg (fun x : A × B => x.2.1) (h1.trans h2.symm)
    have htile' : ∀ B' ∈ ℬ', ∀ zM : ZMod M, ∃! q : A₀ × B', q.1.1 + q.2.1 = zM := by
      intro B' hB' zM
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hB'
      let z : ZMod (M * p) := crt.symm (zM, 0)
      have hzM : πM z = zM := by
        rw [← hcrt_fst]; exact congrArg Prod.fst (crt.apply_symm_apply (zM, 0))
      have hzP : πP z = 0 := by
        rw [← hcrt_snd]; exact congrArg Prod.snd (crt.apply_symm_apply (zM, 0))
      obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, hu⟩ := hdil B hB z
      have haP : πP a = 0 := by
        have h := congrArg πP hab
        simp only [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero, hzP] at h
        exact h
      have ha0 : πM a ∈ A₀ := Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, haP⟩, rfl⟩
      have hb0 : (p : ZMod M) * πM b ∈ fB B := Finset.mem_image.mpr ⟨b, hb, rfl⟩
      have hsum : πM a + (p : ZMod M) * πM b = zM := by
        have h := congrArg πM hab
        simpa only [map_add, map_mul, map_natCast, hzM] using h
      refine ⟨(⟨πM a, ha0⟩, ⟨(p : ZMod M) * πM b, hb0⟩), hsum, ?_⟩
      rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ hab'
      obtain ⟨a₁, ha₁f, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨ha₁, ha₁P⟩ := Finset.mem_filter.mp ha₁f
      obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp hb'
      have heq_z : a₁ + (p : ZMod (M * p)) * b₁ = z := by
        apply crt.injective
        apply Prod.ext
        · rw [hcrt_fst, hcrt_fst, hzM]; simpa only [map_add, map_mul, map_natCast] using hab'
        · rw [hcrt_snd, hcrt_snd, hzP]
          simp only [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero, ha₁P]
      have hq := hu (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) heq_z
      have ha_eq : a₁ = a := congrArg (fun x : A × B => x.1.1) hq
      have hb_eq : b₁ = b := congrArg (fun x : A × B => x.2.1) hq
      subst ha_eq; subst hb_eq; rfl
    obtain ⟨ΓM, h0M, hcardM, horthM⟩ := ih ψ hψ A₀ ℬ' htile'
    let lift (g : ZMod M) : ZMod (M * p) := ι ((p : ZMod M) * g)
    have hmul_p_inj : Function.Injective (fun g : ZMod M => (p : ZMod M) * g) := by
      have hu : IsUnit (p : ZMod M) := (ZMod.isUnit_iff_coprime p M).mpr hcop.symm
      exact hu.mul_right_injective
    have hlift_inj : Function.Injective lift :=
      (OMA.FugledeZhouPrimeExtension.iotaM_injective hp.pos).comp hmul_p_inj
    let Γ : Finset (ZMod (M * p)) := ΓM.image lift
    refine ⟨Γ, ?_, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨0, h0M, by simp [lift]⟩
    · intro B hB
      have hB' : fB B ∈ ℬ' := Finset.mem_image.mpr ⟨B, hB, rfl⟩
      rw [Finset.card_image_of_injective _ hlift_inj, hcardM (fB B) hB',
        Finset.card_image_of_injOn (hproj_inj B hB)]
    · intro B hB g hg j hj hgj
      obtain ⟨g', hg', rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
      have hne' : g' ≠ j' := fun h => hgj (congrArg lift h)
      have hB' : fB B ∈ ℬ' := Finset.mem_image.mpr ⟨B, hB, rfl⟩
      have ho := horthM (fB B) hB' g' hg' j' hj' hne'
      rw [Finset.sum_image (hproj_inj B hB)] at ho
      convert ho using 2 with b
      dsimp only [lift, ψ]
      rw [← map_sub, OMA.FugledeZhouPrimeExtension.iotaM_mul]
      change χ (ι (((p : ZMod M) * g' - (p : ZMod M) * j') * πM b)) =
        χ (ι ((g' - j') * ((p : ZMod M) * πM b)))
      congr 2; ring
  · -- Case 2: `¬ p ∣ A.card`, hence `p ∣ B.card` for every `B ∈ ℬ`.
    let A' : Finset (ZMod M) := A.image (fun a => (p : ZMod M) * πM a)
    let slice (B : Finset (ZMod (M * p))) (y : ZMod p) : Finset (ZMod M) :=
      (B.filter (fun b => πP b = y)).image πM
    let ℬ' : Finset (Finset (ZMod M)) :=
      ℬ.biUnion (fun B => (Finset.univ : Finset (ZMod p)).image (slice B))
    have hdil (B : Finset (ZMod (M * p))) (hB : B ∈ ℬ) :
        ∀ z : ZMod (M * p), ∃! q : A × B, (p : ZMod (M * p)) * q.1.1 + q.2.1 = z :=
      OMA.FugledeZhouPrimeExtension.mul_prime_tiling hp (htile B hB) hpA
    have hslice_inj (B : Finset (ZMod (M * p))) (y : ZMod p) :
        Set.InjOn πM ((B.filter (fun b => πP b = y)) : Set (ZMod (M * p))) := by
      intro b₁ hb₁ b₂ hb₂ heq
      have h1 := (Finset.mem_filter.mp hb₁).2
      have h2 := (Finset.mem_filter.mp hb₂).2
      apply crt.injective
      apply Prod.ext
      · rw [hcrt_fst, hcrt_fst]; exact heq
      · rw [hcrt_snd, hcrt_snd]; exact h1.trans h2.symm
    have htile' : ∀ B' ∈ ℬ', ∀ zM : ZMod M, ∃! q : A' × B', q.1.1 + q.2.1 = zM := by
      intro B' hB' zM
      obtain ⟨B, hB, hBy⟩ := Finset.mem_biUnion.mp hB'
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hBy
      let z : ZMod (M * p) := crt.symm (zM, y)
      have hzM : πM z = zM := by
        rw [← hcrt_fst]; exact congrArg Prod.fst (crt.apply_symm_apply (zM, y))
      have hzP : πP z = y := by
        rw [← hcrt_snd]; exact congrArg Prod.snd (crt.apply_symm_apply (zM, y))
      obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, hu⟩ := hdil B hB z
      have hbP : πP b = y := by
        have h := congrArg πP hab
        simp only [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, zero_add, hzP] at h
        exact h
      have ha' : (p : ZMod M) * πM a ∈ A' := Finset.mem_image.mpr ⟨a, ha, rfl⟩
      have hb' : πM b ∈ slice B y := Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hbP⟩, rfl⟩
      have hsum : (p : ZMod M) * πM a + πM b = zM := by
        have h := congrArg πM hab
        simpa only [map_add, map_mul, map_natCast, hzM] using h
      refine ⟨(⟨(p : ZMod M) * πM a, ha'⟩, ⟨πM b, hb'⟩), hsum, ?_⟩
      rintro ⟨⟨a₁', ha₁'⟩, ⟨b₁', hb₁'⟩⟩ hab'
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp ha₁'
      obtain ⟨b₁, hb₁f, rfl⟩ := Finset.mem_image.mp hb₁'
      obtain ⟨hb₁, hb₁P⟩ := Finset.mem_filter.mp hb₁f
      have heq_z : (p : ZMod (M * p)) * a₁ + b₁ = z := by
        apply crt.injective
        apply Prod.ext
        · rw [hcrt_fst, hcrt_fst, hzM]; simpa only [map_add, map_mul, map_natCast] using hab'
        · rw [hcrt_snd, hcrt_snd, hzP]
          simp only [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, zero_add, hb₁P]
      have hq := hu (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩) heq_z
      have ha_eq : a₁ = a := congrArg (fun x : A × B => x.1.1) hq
      have hb_eq : b₁ = b := congrArg (fun x : A × B => x.2.1) hq
      subst ha_eq; subst hb_eq; rfl
    obtain ⟨ΓM, h0M, hcardM, horthM⟩ := ih ψ hψ A' ℬ' htile'
    let lift (uv : ZMod M × ZMod p) : ZMod (M * p) := ι uv.1 + κ uv.2
    have hlift_inj : Function.Injective lift :=
      OMA.FugledeZhouPrimeExtension.iotaM_add_kappaP_injective hcop
    let Γ : Finset (ZMod (M * p)) := (ΓM ×ˢ (Finset.univ : Finset (ZMod p))).image lift
    refine ⟨Γ, ?_, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨(0, 0), Finset.mem_product.mpr ⟨h0M, Finset.mem_univ _⟩,
        by simp [lift]⟩
    · intro B hB
      rw [Finset.card_image_of_injective _ hlift_inj, Finset.card_product, Finset.card_univ,
        ZMod.card]
      have hpart : B.card = ∑ y : ZMod p, (B.filter (fun b => πP b = y)).card := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := πP) (s := B) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
      have hslice_card (y : ZMod p) : (B.filter (fun b => πP b = y)).card = ΓM.card := by
        have hmem : slice B y ∈ ℬ' :=
          Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩⟩
        rw [← Finset.card_image_of_injOn (hslice_inj B y)]
        exact (hcardM (slice B y) hmem).symm
      rw [hpart]
      simp only [hslice_card, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_comm]
    · intro B hB g hg j hj hgj
      obtain ⟨⟨g₁, g₂⟩, hgm, rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨⟨j₁, j₂⟩, hjm, rfl⟩ := Finset.mem_image.mp hj
      have hg₁ : g₁ ∈ ΓM := (Finset.mem_product.mp hgm).1
      have hj₁ : j₁ ∈ ΓM := (Finset.mem_product.mp hjm).1
      have hne : g₁ ≠ j₁ ∨ g₂ ≠ j₂ := by
        by_contra h
        push Not at h
        exact hgj (by simp [lift, h.1, h.2])
      have hsplit : ∑ b ∈ B, χ ((lift (g₁, g₂) - lift (j₁, j₂)) * b) =
          ∑ y : ZMod p, ω ((g₂ - j₂) * y) *
            ∑ x ∈ slice B y, ψ ((g₁ - j₁) * x) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := πP) (s := B) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.sum_image (hslice_inj B y), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b hb
        have hby : πP b = y := (Finset.mem_filter.mp hb).2
        dsimp only [lift, ψ, ω]
        have hdiff : (ι g₁ + κ g₂ - (ι j₁ + κ j₂)) * b =
            ι ((g₁ - j₁) * πM b) + κ ((g₂ - j₂) * y) := by
          rw [← OMA.FugledeZhouPrimeExtension.iotaM_mul, ← hby,
            ← OMA.FugledeZhouPrimeExtension.kappaP_mul, map_sub, map_sub]
          ring
        rw [hdiff, AddChar.map_add_eq_mul, mul_comm]
        rfl
      rw [hsplit]
      rcases hne with hne1 | hne2
      · apply Finset.sum_eq_zero
        intro y _
        have hmem : slice B y ∈ ℬ' :=
          Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩⟩
        rw [horthM (slice B y) hmem g₁ hg₁ j₁ hj₁ hne1, mul_zero]
      · by_cases h1 : g₁ = j₁
        · subst h1
          have hinner (y : ZMod p) : ∑ x ∈ slice B y, ψ ((g₁ - g₁) * x) = (ΓM.card : ℂ) := by
            have hmem : slice B y ∈ ℬ' :=
              Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩⟩
            simp only [sub_self, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul,
              mul_one, ← hcardM (slice B y) hmem]
          simp_rw [hinner, ← Finset.sum_mul]
          rw [OMA.FugledeZhouPrimeExtension.sum_omega_eq_zero hp ω hω (sub_ne_zero.mpr hne2),
            zero_mul]
        · apply Finset.sum_eq_zero
          intro y _
          have hmem : slice B y ∈ ℬ' :=
            Finset.mem_biUnion.mpr ⟨B, hB, Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩⟩
          rw [horthM (slice B y) hmem g₁ hg₁ j₁ hj₁ h1, mul_zero]
