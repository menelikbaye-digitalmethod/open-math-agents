import OMAStatements.S_mo_374013
import Mathlib

/-!
# Proof of mo-374013
-/

namespace OMA.P_mo_374013

open IsLocalRing

lemma isArtinianRing_quotient_pow {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (r : ℕ) :
    IsArtinianRing (R ⧸ maximalIdeal R ^ r) := by
  by_cases hr : r = 0
  · subst hr
    rw [pow_zero, Ideal.one_eq_top]
    infer_instance
  · have hle : maximalIdeal R ^ r ≤ maximalIdeal R := Ideal.pow_le_self hr
    have hne : maximalIdeal R ^ r ≠ ⊤ :=
      ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hle
    have : Nontrivial (R ⧸ maximalIdeal R ^ r) := Ideal.Quotient.nontrivial_iff.mpr hne
    have : IsNoetherianRing (R ⧸ maximalIdeal R ^ r) :=
      isNoetherianRing_of_surjective R _ _ Ideal.Quotient.mk_surjective
    have : IsLocalRing (R ⧸ maximalIdeal R ^ r) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk (maximalIdeal R ^ r))
        Ideal.Quotient.mk_surjective
    have : IsLocalHom (Ideal.Quotient.mk (maximalIdeal R ^ r)) :=
      IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    have hm : maximalIdeal (R ⧸ maximalIdeal R ^ r) =
        (maximalIdeal R).map (Ideal.Quotient.mk (maximalIdeal R ^ r)) := by
      ext x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp [sup_eq_left.mpr hle]
    have hpow : maximalIdeal (R ⧸ maximalIdeal R ^ r) ^ r = 0 := by
      rw [hm, ← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_quotient_self]
    exact (isArtinianRing_iff_isNilpotent_maximalIdeal (R ⧸ maximalIdeal R ^ r)).mpr ⟨r, hpow⟩

lemma chain_stabilizes {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I : ℕ → Ideal R) (hI : Antitone I) (r : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, I n ⊔ maximalIdeal R ^ r = I N ⊔ maximalIdeal R ^ r := by
  have : IsArtinianRing (R ⧸ maximalIdeal R ^ r) := isArtinianRing_quotient_pow r
  let f := Ideal.Quotient.mk (maximalIdeal R ^ r)
  let g : ℕ →o (Ideal (R ⧸ maximalIdeal R ^ r))ᵒᵈ :=
    ⟨fun n => OrderDual.toDual ((I n).map f), fun _ _ hab => Ideal.map_mono (hI hab)⟩
  obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes g
  refine ⟨N, fun n hn => ?_⟩
  have hmap : (I n).map f = (I N).map f := OrderDual.ofDual.injective (hN n hn).symm
  have hcomap := congrArg (Ideal.comap f) hmap
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at hcomap
  have hker : Ideal.comap (Ideal.Quotient.mk (maximalIdeal R ^ r)) ⊥ = maximalIdeal R ^ r :=
    Ideal.mk_ker
  rwa [hker] at hcomap

theorem solution_aux (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (I : ℕ → Ideal R)
    (hI_anti : Antitone I) (_hI_ne : ∀ n, I n ≠ ⊤)
    (hI_pow : ∀ n, maximalIdeal R ^ (n + 1) ≤ I n) (k : ℕ) :
    ∃ n : ℕ, I n ≤ maximalIdeal R ^ k ⊔ ⨅ j, I j := by
  let m := maximalIdeal R
  have hstab : ∀ r, ∃ N, ∀ n ≥ N, I n ⊔ m ^ r = I N ⊔ m ^ r := chain_stabilizes I hI_anti
  let N : ℕ → ℕ := Nat.rec (hstab 0).choose (fun r prev => max (prev + 1) (hstab (r + 1)).choose)
  have hN_ge_choose : ∀ r, (hstab r).choose ≤ N r := by
    intro r
    cases r with
    | zero => exact le_rfl
    | succ r => exact le_max_right _ _
  have hN_step : ∀ r, N r + 1 ≤ N (r + 1) := fun r => le_max_left _ _
  have hN_ge_self : ∀ r, r ≤ N r := by
    intro r
    induction r with
    | zero => exact Nat.zero_le _
    | succ r ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hN_step r))
  have hsup_eq : ∀ r, I (N r) ⊔ m ^ r = I (N (r + 1)) ⊔ m ^ r := by
    intro r
    have h1 := (hstab r).choose_spec (N r) (hN_ge_choose r)
    have h2 := (hstab r).choose_spec (N (r + 1))
      (le_trans (hN_ge_choose r) (Nat.le_of_lt (hN_step r)))
    exact h1.trans h2.symm
  refine ⟨N k, fun x0 hx0 => ?_⟩
  have hstep : ∀ (t : ℕ) (y : R), y ∈ I (N (k + t)) →
      ∃ y' z : R, y' ∈ I (N (k + (t + 1))) ∧ z ∈ m ^ (k + t) ∧ y' + z = y := by
    intro t y hy
    have hy' : y ∈ I (N (k + (t + 1))) ⊔ m ^ (k + t) := by
      rw [← Nat.add_assoc, ← hsup_eq (k + t)]
      exact Ideal.mem_sup_left hy
    obtain ⟨y', hy', z, hz, hyz⟩ := Submodule.mem_sup.mp hy'
    exact ⟨y', z, hy', hz, hyz⟩
  let walk : ∀ t : ℕ, { y : R // y ∈ I (N (k + t)) } :=
    Nat.rec ⟨x0, hx0⟩ (fun t prev =>
      let h := hstep t prev.1 prev.2
      ⟨h.choose, h.choose_spec.choose_spec.1⟩)
  have hwalk_diff : ∀ t, (walk t).1 - (walk (t + 1)).1 ∈ m ^ (k + t) := by
    intro t
    change (walk t).1 - (hstep t (walk t).1 (walk t).2).choose ∈ m ^ (k + t)
    set h := hstep t (walk t).1 (walk t).2
    have hz := h.choose_spec.choose_spec.2.1
    have heq := h.choose_spec.choose_spec.2.2
    have hsub : (walk t).1 - h.choose = h.choose_spec.choose := sub_eq_of_eq_add' heq.symm
    rwa [hsub]
  let f : ℕ → R := fun t => x0 - (walk t).1
  have hf_diff : ∀ {a b : ℕ}, a ≤ b → f a - f b ∈ m ^ (k + a) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : f a - f (a + d) ∈ m ^ (k + a) := ih (Nat.le_add_right a d)
      have h2 : f (a + d) - f (a + (d + 1)) ∈ m ^ (k + a) := by
        have hdiff : f (a + d) - f (a + (d + 1)) = (walk (a + d + 1)).1 - (walk (a + d)).1 := by
          change f (a + d) - f (a + d + 1) = (walk (a + d + 1)).1 - (walk (a + d)).1
          simp only [f]
          ring
        rw [hdiff, ← Ideal.neg_mem_iff, neg_sub]
        exact Ideal.pow_le_pow_right (by omega) (hwalk_diff (a + d))
      convert Ideal.add_mem _ h1 h2 using 1
      ring
  let g : ℕ → R := fun t => f (t - k)
  have hg_cauchy : ∀ {a b : ℕ}, a ≤ b → g a ≡ g b [SMOD (m ^ a • ⊤ : Submodule R R)] := by
    intro a b hab
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    by_cases hak : k ≤ a
    · have hsub := hf_diff (Nat.sub_le_sub_right hab k)
      rwa [Nat.add_sub_cancel' hak] at hsub
    · have hle : f (a - k) - f (b - k) ∈ m ^ k := by
        have h0 : a - k = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hak)
        simpa [h0] using hf_diff (Nat.zero_le (b - k))
      exact Ideal.pow_le_pow_right (Nat.le_of_not_ge hak) hle
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := m) (M := R) g hg_cauchy
  have hL_mod : ∀ n, g n - L ∈ m ^ n := by
    intro n
    simpa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hL n
  have hL_mk : L ∈ m ^ k := by
    have hk0 := hL_mod k
    have hgk : g k = 0 := by
      have h1 : g k = f 0 := congrArg f (Nat.sub_self k)
      have h2 : f 0 = 0 := by
        simp only [f]
        simp [walk]
      exact h1.trans h2
    rw [hgk, zero_sub, Ideal.neg_mem_iff] at hk0
    exact hk0
  have hrem_iInf : x0 - L ∈ ⨅ j, I j := by
    rw [Ideal.mem_iInf]
    intro j
    have hm_mem : (x0 - L) - (walk (j + 1)).1 ∈ m ^ (k + (j + 1)) := by
      have hkt := hL_mod (k + (j + 1))
      have hg_eq : g (k + (j + 1)) - L = (x0 - L) - (walk (j + 1)).1 := by
        have h1 : g (k + (j + 1)) = f (j + 1) :=
          congrArg f (Nat.add_sub_cancel_left k (j + 1))
        rw [h1]
        simp only [f]
        ring
      rwa [hg_eq] at hkt
    have hm_le : m ^ (k + (j + 1)) ≤ I j :=
      le_trans (Ideal.pow_le_pow_right (by omega)) (hI_pow j)
    have hw_mem : (walk (j + 1)).1 ∈ I j :=
      hI_anti (le_trans (by omega) (hN_ge_self (k + (j + 1)))) (walk (j + 1)).2
    have hadd := Ideal.add_mem (I j) hw_mem (hm_le hm_mem)
    convert hadd using 1
    ring
  convert Submodule.add_mem_sup hL_mk hrem_iInf using 1
  ring

end OMA.P_mo_374013

theorem OMA.solution : type_of% @OMA.S_mo_374013.main :=
  OMA.P_mo_374013.solution_aux
