import OMAStatements.S_mo_179231

namespace OMA.S_mo_179231_Proof

open Polynomial
open scoped Polynomial

private lemma forward_dir {m : ℕ} (hm : 2 ≤ m) {g : ℂ[X]}
    (hirr : Irreducible (X ^ m - C g : (ℂ[X])[X])) :
    ∀ p : ℕ, p.Prime → p ∣ m → ∀ b : ℂ[X], b ^ p ≠ g := by
  rintro p hp ⟨k, rfl⟩ b rfl
  have hk : 1 ≤ k := by rcases k with _ | k <;> omega
  have hp2 : 2 ≤ p := hp.two_le
  let q : (ℂ[X])[X] := ∑ j ∈ Finset.range p, (X ^ k) ^ j * (C b) ^ (p - 1 - j)
  have hfac : (X ^ (p * k) - C (b ^ p) : (ℂ[X])[X]) = (X ^ k - C b) * q := by
    rw [mul_comm p k, pow_mul, map_pow]
    simpa [q, mul_comm] using (geom_sum₂_mul (X ^ k : (ℂ[X])[X]) (C b) p).symm
  have hmonP : (X ^ (p * k) - C (b ^ p) : (ℂ[X])[X]).Monic := monic_X_pow_sub_C _ (by nlinarith)
  have hq0 : q ≠ 0 := fun h0 => hmonP.ne_zero (by rw [hfac, h0, mul_zero])
  have hdeg1 : (X ^ k - C b : (ℂ[X])[X]).natDegree = k := natDegree_X_pow_sub_C
  have hdegq : k + q.natDegree = p * k := by
    have h := natDegree_mul (monic_X_pow_sub_C b (show k ≠ 0 by omega)).ne_zero hq0
    rw [← hfac, natDegree_X_pow_sub_C, hdeg1] at h
    exact h.symm
  rcases hirr.isUnit_or_isUnit hfac with hu | hu
  · have := natDegree_eq_zero_of_isUnit hu
    rw [hdeg1] at this
    omega
  · have := natDegree_eq_zero_of_isUnit hu
    nlinarith

private lemma monic_divisor_pow_eq {m : ℕ} {g : ℂ[X]}
    {A : (ℂ[X])[X]} (hA : A.Monic) (hdvd : A ∣ (X ^ m - C g)) :
    (A.coeff 0) ^ m = C ((-1 : ℂ) ^ (m * A.natDegree)) * g ^ A.natDegree := by
  refine Polynomial.funext fun y => ?_
  let φ : ℂ[X] →+* ℂ := evalRingHom y
  let Ay : ℂ[X] := A.map φ
  have hAy_mon : Ay.Monic := hA.map φ
  have hAy_deg : Ay.natDegree = A.natDegree := hA.natDegree_map φ
  have hsplits : Ay.Splits := IsAlgClosed.splits Ay
  have hroots_card : Ay.roots.card = A.natDegree := by
    rw [← hAy_deg]; exact Polynomial.splits_iff_card_roots.mp hsplits
  have hAy_dvd : Ay ∣ (X ^ m - C (g.eval y)) := by
    obtain ⟨B, hB⟩ := hdvd
    exact ⟨B.map φ, by simpa [Ay, φ] using congrArg (map φ) hB⟩
  have hroot_pow : ∀ r ∈ Ay.roots, r ^ m = g.eval y := by
    intro r hr
    obtain ⟨Q, hQ⟩ := hAy_dvd
    have hr' : Ay.eval r = 0 := (mem_roots hAy_mon.ne_zero).mp hr
    have := congrArg (eval r) hQ
    simp [hr', sub_eq_zero] at this
    exact this
  have heval0 : (A.coeff 0).eval y = (Ay.roots.map fun r => -r).prod := by
    have h1 : Ay.eval 0 = (A.coeff 0).eval y := by rw [← coeff_zero_eq_eval_zero, coeff_map]; rfl
    rw [← h1]
    conv_lhs => rw [hsplits.eq_prod_roots_of_monic hAy_mon]
    rw [eval_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => by simp)
  simp only [eval_pow, eval_mul, eval_C, heval0, ← Multiset.prod_map_pow]
  have hterm : (Ay.roots.map fun r => (-r) ^ m) = Ay.roots.map fun _ => (-1 : ℂ) ^ m * g.eval y :=
    Multiset.map_congr rfl fun r hr => by rw [neg_eq_neg_one_mul, mul_pow, hroot_pow r hr]
  rw [hterm, Multiset.map_const', Multiset.prod_replicate, hroots_card, mul_pow, ← pow_mul]

private lemma backward_dir {m : ℕ} (hm : 2 ≤ m) {g : ℂ[X]}
    (hno : ∀ p : ℕ, p.Prime → p ∣ m → ∀ b : ℂ[X], b ^ p ≠ g) :
    Irreducible (X ^ m - C g : (ℂ[X])[X]) := by
  have hg0 : g ≠ 0 := fun h0 =>
    hno m.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m) 0
      (by rw [zero_pow (Nat.minFac_prime (by omega)).ne_zero, h0])
  have hmonP : (X ^ m - C g : (ℂ[X])[X]).Monic := monic_X_pow_sub_C g (by omega)
  refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; rw [natDegree_X_pow_sub_C] at this; omega, ?_⟩
  intro A B hAB
  have hA0 : A ≠ 0 := fun h => hmonP.ne_zero (by rw [hAB, h, zero_mul])
  have hB0 : B ≠ 0 := fun h => hmonP.ne_zero (by rw [hAB, h, mul_zero])
  have hdeg_add : A.natDegree + B.natDegree = m := by
    rw [← natDegree_mul hA0 hB0, ← hAB, natDegree_X_pow_sub_C]
  have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hAB, hmonP.leadingCoeff]
  have huA : IsUnit A.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨B.leadingCoeff, hlc⟩
  have huB : IsUnit B.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨A.leadingCoeff, by rw [mul_comm, hlc]⟩
  by_cases hAd : A.natDegree = 0
  · exact Or.inl (by rw [eq_C_of_natDegree_eq_zero hAd, show A.coeff 0 = A.leadingCoeff by rw [leadingCoeff, hAd]]; exact huA.map C)
  · by_cases hBd : B.natDegree = 0
    · exact Or.inr (by rw [eq_C_of_natDegree_eq_zero hBd, show B.coeff 0 = B.leadingCoeff by rw [leadingCoeff, hBd]]; exact huB.map C)
    · exfalso
      obtain ⟨u, hu⟩ := huA
      let A' : (ℂ[X])[X] := C (↑u⁻¹ : ℂ[X]) * A
      have hA'_mon : A'.Monic := by rw [Monic, leadingCoeff_mul, leadingCoeff_C, ← hu]; exact u.inv_mul
      have hA'_deg : A'.natDegree = A.natDegree := natDegree_C_mul (Units.ne_zero u⁻¹)
      have hA'_dvd : A' ∣ (X ^ m - C g) := ⟨C (↑u : ℂ[X]) * B, by
        dsimp only [A']; rw [hAB]
        have h1 : (C (↑u⁻¹ : ℂ[X]) : (ℂ[X])[X]) * C (↑u : ℂ[X]) = 1 := by
          rw [← map_mul, u.inv_mul, map_one]
        calc A * B = 1 * (A * B) := (one_mul _).symm
          _ = (C (↑u⁻¹ : ℂ[X]) * C (↑u : ℂ[X])) * (A * B) := by rw [h1]
          _ = _ := by ring⟩
      have heq := monic_divisor_pow_eq hA'_mon hA'_dvd
      rw [hA'_deg] at heq
      set d := A.natDegree
      have hdm : d < m := by omega
      let r := Nat.gcd d m
      have hr_pos : 0 < r := Nat.gcd_pos_of_pos_left m (by omega)
      let m' := m / r
      let d' := d / r
      have hm_eq : m = r * m' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d m)).symm
      have hd_eq : d = r * d' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)).symm
      have hm'2 : 2 ≤ m' := by
        have : r ≤ d := Nat.gcd_le_left m (by omega)
        nlinarith
      let p := m'.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpm' : p ∣ m' := Nat.minFac_dvd m'
      have hpm : p ∣ m := hpm'.trans ⟨r, by linarith⟩
      have hcop : Nat.Coprime p d' := ((Nat.coprime_div_gcd_div_gcd hr_pos).coprime_dvd_right hpm').symm
      have hmult : ∀ z : ℂ, p ∣ g.rootMultiplicity z := by
        intro z
        have hrm := congrArg (fun f : ℂ[X] => Multiset.count z f.roots) heq
        rw [roots_C_mul _ (pow_ne_zero _ (by norm_num)), roots_pow, roots_pow,
          Multiset.count_nsmul, Multiset.count_nsmul, count_roots, count_roots,
          hm_eq, hd_eq, mul_assoc, mul_assoc] at hrm
        have hcancel := Nat.eq_of_mul_eq_mul_left hr_pos hrm
        exact hcop.dvd_of_dvd_mul_left (hcancel ▸ dvd_mul_of_dvd_left hpm' _)
      obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq g.leadingCoeff hp.pos
      let b : ℂ[X] := C μ * ∏ z ∈ g.roots.toFinset, (X - C z) ^ (g.rootMultiplicity z / p)
      refine hno p hp hpm b ?_
      rw [mul_pow, ← map_pow, hμ, ← Finset.prod_pow]
      have hprod : (∏ z ∈ g.roots.toFinset, ((X - C z) ^ (g.rootMultiplicity z / p)) ^ p) =
          (g.roots.map fun z => X - C z).prod := by
        calc (∏ z ∈ g.roots.toFinset, ((X - C z) ^ (g.rootMultiplicity z / p)) ^ p)
            = ∏ z ∈ g.roots.toFinset, (X - C z) ^ g.roots.count z := by
                refine Finset.prod_congr rfl fun z _ => ?_
                rw [← pow_mul, Nat.div_mul_cancel (hmult z), count_roots]
          _ = (g.roots.map fun z => X - C z).prod := by
                rw [← Finset.prod_multiset_map_count]
      rw [hprod]
      exact (IsAlgClosed.splits g).eq_prod_roots.symm

end OMA.S_mo_179231_Proof

theorem OMA.solution : type_of% @OMA.S_mo_179231.main :=
  fun _ hm _ => ⟨OMA.S_mo_179231_Proof.forward_dir hm, OMA.S_mo_179231_Proof.backward_dir hm⟩
