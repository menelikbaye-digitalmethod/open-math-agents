import OMAStatements.S_mo_315073
import Mathlib

namespace MO315073Proof

open MvPolynomial

private lemma pderiv_comm {R : Type*} [CommRing R] (i j : Fin 2)
    (P : MvPolynomial (Fin 2) R) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  by_cases hij : i = j
  · subst hij; rfl
  · ext m
    simp only [coeff_pderiv]
    have hi : (m + Finsupp.single j (1 : ℕ)) i = m i := by
      simp [Finsupp.single_eq_of_ne hij]
    have hj : (m + Finsupp.single i (1 : ℕ)) j = m j := by
      simp [Finsupp.single_eq_of_ne (Ne.symm hij)]
    have hadd : m + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ) =
        m + Finsupp.single j (1 : ℕ) + Finsupp.single i (1 : ℕ) := by
      abel
    rw [hi, hj, hadd]
    ring

private lemma pderiv_aeval {R : Type*} [CommRing R] (i : Fin 2)
    (A : MvPolynomial (Fin 2) R) (f : Polynomial R) :
    pderiv i (Polynomial.aeval A f) =
      Polynomial.aeval A f.derivative * pderiv i A := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    ring
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial]
    cases n with
    | zero =>
      simp
    | succ k =>
      have hpow : ∀ m : ℕ, pderiv i (A ^ (m + 1)) =
          MvPolynomial.C ((m + 1 : ℕ) : R) * A ^ m * pderiv i A := by
        intro m
        induction m with
        | zero => simp
        | succ m hm =>
          rw [pow_succ, Derivation.leibniz, hm]
          simp only [smul_eq_mul, map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
          ring
      change pderiv i (MvPolynomial.C a * A ^ (k + 1)) =
        MvPolynomial.C (a * ((k + 1 : ℕ) : R)) * A ^ (k + 1 - 1) * pderiv i A
      rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul, hpow k]
      simp only [Nat.add_sub_cancel, map_mul]
      ring

private lemma pderiv_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (i : Fin 2) (P : MvPolynomial (Fin 2) R) :
    pderiv i (MvPolynomial.map φ P) = MvPolynomial.map φ (pderiv i P) := by
  ext m
  simp [coeff_pderiv, coeff_map]

private lemma jac_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (A B : MvPolynomial (Fin 2) R) :
    OMA.S_mo_315073.jac (MvPolynomial.map φ A) (MvPolynomial.map φ B) =
      MvPolynomial.map φ (OMA.S_mo_315073.jac A B) := by
  simp [OMA.S_mo_315073.jac, pderiv_map]

private lemma aeval_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (A : MvPolynomial (Fin 2) R) (f : Polynomial R) :
    Polynomial.aeval (MvPolynomial.map φ A) (f.map φ) =
      MvPolynomial.map φ (Polynomial.aeval A f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.map_add, hp, hq]
  | monomial n a =>
    simp [Polynomial.map_monomial, Polynomial.aeval_monomial]

private lemma finsupp_sum_fin2 (m : Fin 2 →₀ ℕ) :
    m.sum (fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp [Fin.sum_univ_two]

private lemma pderiv_totalDegree_le {R : Type*} [CommRing R] (i : Fin 2)
    (P : MvPolynomial (Fin 2) R) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro m hm
  have hne : coeff m (pderiv i P) ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [coeff_pderiv] at hne
  have hP : coeff (m + Finsupp.single i 1) P ≠ 0 := fun h => hne (by simp [h])
  have hmem : m + Finsupp.single i 1 ∈ P.support := MvPolynomial.mem_support_iff.mpr hP
  have hle : (m + Finsupp.single i 1).sum (fun _ e => e) ≤ P.totalDegree :=
    Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hmem
  rw [finsupp_sum_fin2] at hle ⊢
  fin_cases i <;> simp [Finsupp.add_apply] at hle <;> omega

private lemma exists_pderiv_ne_zero_of_totalDegree_pos {K : Type*} [Field K] [CharZero K]
    (P : MvPolynomial (Fin 2) K) (hP : 1 ≤ P.totalDegree) :
    ∃ i : Fin 2, pderiv i P ≠ 0 ∧ P.totalDegree - 1 ≤ (pderiv i P).totalDegree := by
  have hne_supp : P.support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : P.totalDegree = 0 := by simp [MvPolynomial.totalDegree, h]
    omega
  obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup P.support hne_supp
    (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e)
  change P.totalDegree = m.sum (fun _ e => e) at hdeg
  rw [finsupp_sum_fin2] at hdeg
  have hcoeff : coeff m P ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hpos : 1 ≤ m 0 ∨ 1 ≤ m 1 := by omega
  rcases hpos with h0 | h1
  · let m' : Fin 2 →₀ ℕ := m - Finsupp.single 0 1
    have hadd : m' + Finsupp.single 0 1 = m := by
      ext k; fin_cases k <;> (simp [m']; try omega)
    have hne_cast : ((m' 0 : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m' 0)
    refine ⟨0, ?_, ?_⟩
    · intro hzero
      have h0' := congrArg (coeff m') hzero
      simp only [coeff_zero, coeff_pderiv, hadd] at h0'
      exact mul_ne_zero hcoeff hne_cast h0'
    · have hm' : m' ∈ (pderiv 0 P).support := by
        rw [MvPolynomial.mem_support_iff, coeff_pderiv, hadd]
        exact mul_ne_zero hcoeff hne_cast
      have hle := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hm'
      change m'.sum (fun _ e => e) ≤ (pderiv 0 P).totalDegree at hle
      rw [finsupp_sum_fin2] at hle
      simp [m'] at hle
      omega
  · let m' : Fin 2 →₀ ℕ := m - Finsupp.single 1 1
    have hadd : m' + Finsupp.single 1 1 = m := by
      ext k; fin_cases k <;> (simp [m']; try omega)
    have hne_cast : ((m' 1 : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m' 1)
    refine ⟨1, ?_, ?_⟩
    · intro hzero
      have h1' := congrArg (coeff m') hzero
      simp only [coeff_zero, coeff_pderiv, hadd] at h1'
      exact mul_ne_zero hcoeff hne_cast h1'
    · have hm' : m' ∈ (pderiv 1 P).support := by
        rw [MvPolynomial.mem_support_iff, coeff_pderiv, hadd]
        exact mul_ne_zero hcoeff hne_cast
      have hle := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hm'
      change m'.sum (fun _ e => e) ≤ (pderiv 1 P).totalDegree at hle
      rw [finsupp_sum_fin2] at hle
      simp [m'] at hle
      omega

private lemma totalDegree_add_le_mul {K : Type*} [Field K]
    {P Q : MvPolynomial (Fin 2) K} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    P.totalDegree + Q.totalDegree ≤ (P * Q).totalDegree := by
  have hPs : P.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
  have hQs : Q.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
  let SP := P.support.filter (fun s => s 0 + s 1 = P.totalDegree)
  let SQ := Q.support.filter (fun s => s 0 + s 1 = Q.totalDegree)
  have hSP : SP.Nonempty := by
    obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup P.support hPs
      (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e)
    refine ⟨m, Finset.mem_filter.mpr ⟨hm, ?_⟩⟩
    rw [← finsupp_sum_fin2]; exact hdeg.symm
  have hSQ : SQ.Nonempty := by
    obtain ⟨n, hn, hdeg⟩ := Finset.exists_mem_eq_sup Q.support hQs
      (fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e)
    refine ⟨n, Finset.mem_filter.mpr ⟨hn, ?_⟩⟩
    rw [← finsupp_sum_fin2]; exact hdeg.symm
  obtain ⟨m, hmSP, hm_max⟩ := Finset.exists_max_image SP (fun s => s 0) hSP
  obtain ⟨n, hnSQ, hn_max⟩ := Finset.exists_max_image SQ (fun s => s 0) hSQ
  have hmP : m ∈ P.support := (Finset.mem_filter.mp hmSP).1
  have hmdeg : m 0 + m 1 = P.totalDegree := (Finset.mem_filter.mp hmSP).2
  have hnQ : n ∈ Q.support := (Finset.mem_filter.mp hnSQ).1
  have hndeg : n 0 + n 1 = Q.totalDegree := (Finset.mem_filter.mp hnSQ).2
  have hcoeff_mn : coeff (m + n) (P * Q) = coeff m P * coeff n Q := by
    rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (m, n)]
    · intro x hx hne
      rcases x with ⟨a, b⟩
      by_cases ha : a ∈ P.support
      · by_cases hb : b ∈ Q.support
        · exfalso
          have hab : a + b = m + n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
          have ha_le : a 0 + a 1 ≤ P.totalDegree := by
            rw [← finsupp_sum_fin2]
            exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) ha
          have hb_le : b 0 + b 1 ≤ Q.totalDegree := by
            rw [← finsupp_sum_fin2]
            exact Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hb
          have h0 : a 0 + b 0 = m 0 + n 0 := by
            simpa [Finsupp.add_apply] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) hab
          have h1 : a 1 + b 1 = m 1 + n 1 := by
            simpa [Finsupp.add_apply] using congrArg (fun f : Fin 2 →₀ ℕ => f 1) hab
          have ha_eq : a 0 + a 1 = P.totalDegree := by omega
          have hb_eq : b 0 + b 1 = Q.totalDegree := by omega
          have ha0 : a 0 ≤ m 0 := hm_max a (Finset.mem_filter.mpr ⟨ha, ha_eq⟩)
          have hb0 : b 0 ≤ n 0 := hn_max b (Finset.mem_filter.mpr ⟨hb, hb_eq⟩)
          have ha_eq_m : a = m := by
            ext k; fin_cases k <;> dsimp <;> omega
          have hb_eq_n : b = n := by
            ext k; fin_cases k <;> dsimp <;> omega
          exact hne (Prod.ext ha_eq_m hb_eq_n)
        · simp [MvPolynomial.notMem_support_iff.mp hb]
      · simp [MvPolynomial.notMem_support_iff.mp ha]
    · intro hnot
      simp at hnot
  have hmem : m + n ∈ (P * Q).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff_mn]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hmP) (MvPolynomial.mem_support_iff.mp hnQ)
  have hle := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hmem
  change (m + n).sum (fun _ e => e) ≤ (P * Q).totalDegree at hle
  rw [finsupp_sum_fin2] at hle
  simp [Finsupp.add_apply] at hle
  omega

private lemma eq_C_of_totalDegree_eq_zero {R : Type*} [CommRing R]
    (u : MvPolynomial (Fin 2) R) (hu : u.totalDegree = 0) :
    u = MvPolynomial.C (u.coeff 0) := by
  ext m
  by_cases hm : m = 0
  · subst hm; simp
  · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
    by_contra hne
    have hmem : m ∈ u.support := MvPolynomial.mem_support_iff.mpr hne
    have hle := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hmem
    change m.sum (fun _ e => e) ≤ u.totalDegree at hle
    rw [finsupp_sum_fin2, hu] at hle
    apply hm
    ext k
    fin_cases k <;> simp <;> omega

private lemma eq_C_of_pderiv_eq_zero {K : Type*} [Field K] [CharZero K]
    (u : MvPolynomial (Fin 2) K) (h0 : pderiv 0 u = 0) (h1 : pderiv 1 u = 0) :
    u = MvPolynomial.C (u.coeff 0) := by
  apply eq_C_of_totalDegree_eq_zero
  by_contra hpos
  obtain ⟨i, hi, _⟩ := exists_pderiv_ne_zero_of_totalDegree_pos u (by omega)
  fin_cases i
  · exact hi h0
  · exact hi h1

private lemma exists_antiderivative {K : Type*} [Field K] [CharZero K]
    (g : Polynomial K) : ∃ f : Polynomial K, f.derivative = g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨fp, hfp⟩ := hp
    obtain ⟨fq, hfq⟩ := hq
    exact ⟨fp + fq, by simp [hfp, hfq]⟩
  | monomial n a =>
    refine ⟨Polynomial.monomial (n + 1) (a / ((n + 1 : ℕ) : K)), ?_⟩
    rw [Polynomial.derivative_monomial]
    have hne : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    rw [div_mul_cancel₀ _ hne]

private lemma exists_aeval_over_field {K : Type*} [Field K] [CharZero K]
    (A B : MvPolynomial (Fin 2) K) (hAB : OMA.S_mo_315073.jac A B = 1) :
    ∀ n : ℕ, ∀ w : MvPolynomial (Fin 2) K,
      w.totalDegree ≤ n → OMA.S_mo_315073.jac A w = 0 →
      ∃ f : Polynomial K, w = Polynomial.aeval A f := by
  intro n
  induction n with
  | zero =>
    intro w hw _
    have hw0 : w.totalDegree = 0 := Nat.eq_zero_of_le_zero hw
    refine ⟨Polynomial.C (w.coeff 0), ?_⟩
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    have hC := eq_C_of_totalDegree_eq_zero w hw0
    rw [hC]
    simp [MvPolynomial.smul_eq_C_mul]
  | succ n ih =>
    intro w hw hAw
    by_cases hw0 : w.totalDegree = 0
    · refine ⟨Polynomial.C (w.coeff 0), ?_⟩
      rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
      have hC := eq_C_of_totalDegree_eq_zero w hw0
      rw [hC]
      simp [MvPolynomial.smul_eq_C_mul]
    · have hw_pos : 1 ≤ w.totalDegree := by omega
      let C := pderiv 0 w * pderiv 1 B - pderiv 1 w * pderiv 0 B
      have hAB' : pderiv 0 A * pderiv 1 B - pderiv 1 A * pderiv 0 B = 1 := hAB
      have hAw' : pderiv 0 A * pderiv 1 w - pderiv 1 A * pderiv 0 w = 0 := hAw
      have hC0 : pderiv 0 w = C * pderiv 0 A := by
        dsimp only [C]
        linear_combination -pderiv 0 w * hAB' + pderiv 0 B * hAw'
      have hC1 : pderiv 1 w = C * pderiv 1 A := by
        dsimp only [C]
        linear_combination -pderiv 1 w * hAB' + pderiv 1 B * hAw'
      have hAC : OMA.S_mo_315073.jac A C = 0 := by
        have h1 := congrArg (pderiv 1) hC0
        have h2 := congrArg (pderiv 0) hC1
        rw [Derivation.leibniz] at h1 h2
        rw [pderiv_comm 1 0 w, pderiv_comm 1 0 A] at h1
        simp only [smul_eq_mul] at h1 h2
        change pderiv 0 A * pderiv 1 C - pderiv 1 A * pderiv 0 C = 0
        linear_combination h2 - h1
      have hA_pos : 1 ≤ A.totalDegree := by
        by_contra hA0
        have hAdeg : A.totalDegree = 0 := by omega
        have hAC0 := eq_C_of_totalDegree_eq_zero A hAdeg
        rw [hAC0] at hAB'
        simp at hAB'
      have hC_ne : C ≠ 0 := by
        intro hCz
        rw [hCz, zero_mul] at hC0 hC1
        have hC_eq := eq_C_of_pderiv_eq_zero w hC0 hC1
        have : w.totalDegree = 0 := by rw [hC_eq]; simp
        exact hw0 this
      have hC_deg : C.totalDegree ≤ n := by
        obtain ⟨i, hi_ne, hi_deg⟩ := exists_pderiv_ne_zero_of_totalDegree_pos A hA_pos
        have hmul := totalDegree_add_le_mul hC_ne hi_ne
        have hCi : pderiv i w = C * pderiv i A := by
          fin_cases i
          · exact hC0
          · exact hC1
        rw [← hCi] at hmul
        have hle := pderiv_totalDegree_le i w
        omega
      obtain ⟨g, hg⟩ := ih C hC_deg hAC
      obtain ⟨f0, hf0⟩ := exists_antiderivative g
      let u := w - Polynomial.aeval A f0
      have hu0 : pderiv 0 u = 0 := by
        dsimp only [u]
        rw [map_sub, pderiv_aeval, hf0, ← hg, hC0, sub_self]
      have hu1 : pderiv 1 u = 0 := by
        dsimp only [u]
        rw [map_sub, pderiv_aeval, hf0, ← hg, hC1, sub_self]
      have huC := eq_C_of_pderiv_eq_zero u hu0 hu1
      refine ⟨f0 + Polynomial.C (u.coeff 0), ?_⟩
      rw [map_add, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul,
        mul_one, ← huC]
      dsimp only [u]
      ring

private lemma poly_mul_eq_zero_of_unit_content {S : Type*} [CommRing S]
    (p : Polynomial S) (hp : (1 : S) ∈ Ideal.span (Set.range p.coeff)) :
    ∀ n : ℕ, ∀ q : Polynomial S, q.natDegree ≤ n → p * q = 0 → q = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q hqn hpq
    have hcoeff_mul : ∀ m : ℕ, ∀ j : ℕ, p.natDegree + 1 ≤ j + m →
        Polynomial.C (p.coeff j) * q = 0 := by
      intro m
      induction m with
      | zero =>
        intro j hj
        have h0 : p.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (by omega)
        simp [h0]
      | succ m ihm =>
        intro j hj
        by_cases hjm : p.natDegree + 1 ≤ j + m
        · exact ihm j hjm
        · have hlead : p.coeff j * q.coeff q.natDegree = 0 := by
            have h0 := congrArg (fun r : Polynomial S => r.coeff (j + q.natDegree)) hpq
            rw [Polynomial.coeff_zero, Polynomial.coeff_mul] at h0
            rw [Finset.sum_eq_single (j, q.natDegree)] at h0
            · exact h0
            · intro x hx hne
              rcases x with ⟨a, b⟩
              have hab : a + b = j + q.natDegree := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
              by_cases ha : j < a
              · have hja : p.natDegree + 1 ≤ a + m := by omega
                have hCa := ihm a hja
                have hCb := congrArg (fun r : Polynomial S => r.coeff b) hCa
                simpa [Polynomial.coeff_C_mul] using hCb
              · have hb : q.natDegree < b := by
                  by_contra hble
                  have : a = j := by omega
                  have : b = q.natDegree := by omega
                  exact hne (Prod.ext ‹a = j› ‹b = q.natDegree›)
                rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) hb, mul_zero]
            · intro hnot
              simp at hnot
          by_cases hq0 : q.natDegree = 0
          · ext k
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero]
            by_cases hk : k = 0
            · subst hk; rwa [← hq0]
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (by omega), mul_zero]
          · let q' := Polynomial.C (p.coeff j) * q
            have hpq' : p * q' = 0 := by
              dsimp only [q']
              rw [← mul_assoc, mul_comm p, mul_assoc, hpq, mul_zero]
            have hq'deg : q'.natDegree ≤ q.natDegree - 1 := by
              rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
              intro k hk
              dsimp only [q']
              rw [Polynomial.coeff_C_mul]
              by_cases hkeq : k = q.natDegree
              · subst hkeq; exact hlead
              · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (by omega), mul_zero]
            exact ih (q.natDegree - 1) (by omega) q' hq'deg hpq'
    have hall : ∀ j : ℕ, Polynomial.C (p.coeff j) * q = 0 := fun j =>
      hcoeff_mul (p.natDegree + 1) j (by omega)
    let annI : Ideal S :=
      { carrier := {r : S | Polynomial.C r * q = 0}
        add_mem' := fun {a b} ha hb => by
          change Polynomial.C (a + b) * q = 0
          rw [map_add, add_mul, ha, hb, add_zero]
        zero_mem' := by simp
        smul_mem' := fun c {x} hx => by
          change Polynomial.C (c * x) * q = 0
          rw [map_mul, mul_assoc, hx, mul_zero] }
    have hspan : Ideal.span (Set.range p.coeff) ≤ annI := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hall j
    have h1 : (1 : S) ∈ annI := hspan hp
    change Polynomial.C (1 : S) * q = 0 at h1
    simpa using h1

private lemma kronecker_coeff {S : Type*} [CommRing S] (N : ℕ)
    (R_poly : MvPolynomial (Fin 2) S) (hN : R_poly.totalDegree < N)
    (m : Fin 2 →₀ ℕ) (hm0 : m 0 < N) :
    (MvPolynomial.aeval ![Polynomial.X, (Polynomial.X : Polynomial S) ^ N] R_poly).coeff
      (m 0 + N * m 1) = R_poly.coeff m := by
  let φ : MvPolynomial (Fin 2) S →ₐ[S] Polynomial S :=
    MvPolynomial.aeval ![Polynomial.X, (Polynomial.X : Polynomial S) ^ N]
  have hmono : ∀ n : Fin 2 →₀ ℕ, ∀ c : S,
      φ (MvPolynomial.monomial n c) = Polynomial.monomial (n 0 + N * n 1) c := by
    intro n c
    simp only [φ, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← pow_mul, ← pow_add, Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul, mul_one,
      Polynomial.C_mul_X_pow_eq_monomial]
  conv_lhs => rw [R_poly.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ n ∈ R_poly.support,
      (φ (MvPolynomial.monomial n (R_poly.coeff n))).coeff (m 0 + N * m 1) =
        if n = m then R_poly.coeff n else 0 := by
    intro n hn
    rw [hmono n (R_poly.coeff n), Polynomial.coeff_monomial]
    have hn0 : n 0 < N := by
      have hle := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hn
      change n.sum (fun _ e => e) ≤ R_poly.totalDegree at hle
      rw [finsupp_sum_fin2] at hle
      omega
    have hiff : n 0 + N * n 1 = m 0 + N * m 1 ↔ n = m := by
      constructor
      · intro heq
        have h1 : n 1 = m 1 := by
          have hdiv := congrArg (· / N) heq
          have hNpos : 0 < N := by omega
          rw [mul_comm N (n 1), mul_comm N (m 1),
            Nat.add_mul_div_right _ _ hNpos, Nat.add_mul_div_right _ _ hNpos,
            Nat.div_eq_of_lt hn0, Nat.div_eq_of_lt hm0, zero_add, zero_add] at hdiv
          exact hdiv
        have h0 : n 0 = m 0 := by nlinarith
        ext k; fin_cases k <;> assumption
      · intro h; subst h; rfl
    by_cases hnm : n = m
    · rw [if_pos (hiff.mpr hnm), if_pos hnm]
    · rw [if_neg (mt hiff.mp hnm), if_neg hnm]
  rw [Finset.sum_congr rfl hterm]
  by_cases hm : m ∈ R_poly.support
  · rw [Finset.sum_ite_eq' R_poly.support m (fun n => R_poly.coeff n), if_pos hm]
  · rw [Finset.sum_ite_eq' R_poly.support m (fun n => R_poly.coeff n), if_neg hm,
      MvPolynomial.notMem_support_iff.mp hm]

private lemma mvpoly_mul_eq_zero_of_unit_content {S : Type*} [CommRing S]
    (P : MvPolynomial (Fin 2) S) (hP : (1 : S) ∈ Ideal.span (Set.range P.coeff))
    (Q : MvPolynomial (Fin 2) S) (hPQ : P * Q = 0) : Q = 0 := by
  let N := max P.totalDegree Q.totalDegree + 1
  have hPN : P.totalDegree < N := by dsimp only [N]; omega
  have hQN : Q.totalDegree < N := by dsimp only [N]; omega
  let φ : MvPolynomial (Fin 2) S →ₐ[S] Polynomial S :=
    MvPolynomial.aeval ![Polynomial.X, (Polynomial.X : Polynomial S) ^ N]
  have hφP : (1 : S) ∈ Ideal.span (Set.range (φ P).coeff) := by
    have hle : Ideal.span (Set.range P.coeff) ≤ Ideal.span (Set.range (φ P).coeff) := by
      rw [Ideal.span_le]
      rintro _ ⟨m, rfl⟩
      dsimp only
      by_cases hm : m ∈ P.support
      · have hm0 : m 0 < N := by
          have hsup := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hm
          change m.sum (fun _ e => e) ≤ P.totalDegree at hsup
          rw [finsupp_sum_fin2] at hsup
          omega
        have hkc := kronecker_coeff N P hPN m hm0
        rw [← hkc]
        exact Ideal.subset_span ⟨m 0 + N * m 1, rfl⟩
      · rw [MvPolynomial.notMem_support_iff.mp hm]
        exact Ideal.zero_mem _
    exact hle hP
  have hφPQ : φ P * φ Q = 0 := by
    rw [← map_mul, hPQ, map_zero]
  have hφQ : φ Q = 0 :=
    poly_mul_eq_zero_of_unit_content (φ P) hφP (φ Q).natDegree (φ Q) le_rfl hφPQ
  ext m
  rw [MvPolynomial.coeff_zero]
  by_cases hm : m ∈ Q.support
  · have hm0 : m 0 < N := by
      have hsup := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hm
      change m.sum (fun _ e => e) ≤ Q.totalDegree at hsup
      rw [finsupp_sum_fin2] at hsup
      omega
    have hkc := kronecker_coeff N Q hQN m hm0
    rw [← hkc, hφQ, Polynomial.coeff_zero]
  · exact MvPolynomial.notMem_support_iff.mp hm

private lemma constantCoeff_aeval {S : Type*} [CommRing S]
    (P : MvPolynomial (Fin 2) S) (hP0 : P.coeff 0 = 0) (h : Polynomial S) :
    MvPolynomial.constantCoeff (Polynomial.aeval P h) = h.coeff 0 := by
  have hPev : MvPolynomial.constantCoeff P = 0 := by
    rw [MvPolynomial.constantCoeff_eq, hP0]
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, Polynomial.coeff_add, hp, hq]
  | monomial n a =>
    cases n with
    | zero =>
      simp
    | succ k =>
      simp [hPev]

private lemma aeval_eq_zero_of_unit_content {S : Type*} [CommRing S]
    (P : MvPolynomial (Fin 2) S) (hP0 : P.coeff 0 = 0)
    (hP1 : (1 : S) ∈ Ideal.span (Set.range P.coeff)) :
    ∀ n : ℕ, ∀ h : Polynomial S, h.natDegree ≤ n → Polynomial.aeval P h = 0 → h = 0 := by
  intro n
  induction n with
  | zero =>
    intro h hn hh
    have hc0 : h.coeff 0 = 0 := by
      rw [← constantCoeff_aeval P hP0 h, hh, map_zero]
    ext k
    rw [Polynomial.coeff_zero]
    cases k with
    | zero => exact hc0
    | succ k => exact Polynomial.coeff_eq_zero_of_natDegree_lt (p := h) (by omega)
  | succ n ih =>
    intro h hn hh
    have hc0 : h.coeff 0 = 0 := by
      rw [← constantCoeff_aeval P hP0 h, hh, map_zero]
    have hdiv : h = Polynomial.X * h.divX := by
      have hspec := Polynomial.X_mul_divX_add h
      rw [hc0, map_zero, add_zero] at hspec
      exact hspec.symm
    have hmul : P * Polynomial.aeval P h.divX = 0 := by
      have hh' := hh
      rw [hdiv, map_mul, Polynomial.aeval_X] at hh'
      exact hh'
    have hdiv_zero : Polynomial.aeval P h.divX = 0 :=
      mvpoly_mul_eq_zero_of_unit_content P hP1 _ hmul
    have hdiv_deg : h.divX.natDegree ≤ n := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [Polynomial.coeff_divX]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (p := h) (by omega)
    have hdiv_eq : h.divX = 0 := ih h.divX hdiv_deg hdiv_zero
    rw [hdiv, hdiv_eq, mul_zero]

private lemma unit_content_of_jac_eq_one {R : Type*} [CommRing R]
    (A B : MvPolynomial (Fin 2) R) (hAB : OMA.S_mo_315073.jac A B = 1) :
    (1 : R) ∈ Ideal.span (Set.range (A - MvPolynomial.C (A.coeff 0)).coeff) := by
  let A0 := A - MvPolynomial.C (A.coeff 0)
  let J := Ideal.span (Set.range A0.coeff)
  let π := Ideal.Quotient.mk J
  have hA0_map : MvPolynomial.map π A0 = 0 := by
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨m, rfl⟩)
  have hjac0 : OMA.S_mo_315073.jac A0 B = 1 := by
    dsimp only [OMA.S_mo_315073.jac, A0]
    simp [map_sub]
    exact hAB
  have hmap1 : MvPolynomial.map π (OMA.S_mo_315073.jac A0 B) = 1 := by
    rw [hjac0, map_one]
  rw [← jac_map π A0 B, hA0_map] at hmap1
  have hjac_zero : OMA.S_mo_315073.jac (0 : MvPolynomial (Fin 2) (R ⧸ J))
      (MvPolynomial.map π B) = 0 := by
    simp [OMA.S_mo_315073.jac]
  rw [hjac_zero] at hmap1
  have h01 : (0 : R ⧸ J) = 1 := by
    simpa using congrArg (MvPolynomial.coeff (0 : Fin 2 →₀ ℕ)) hmap1
  exact Ideal.Quotient.eq_zero_iff_mem.mp h01.symm

private lemma descent_from_fractionRing {R : Type*} [CommRing R] [IsDomain R]
    (A B w : MvPolynomial (Fin 2) R) (hAB : OMA.S_mo_315073.jac A B = 1)
    (f : Polynomial (FractionRing R))
    (hf : MvPolynomial.map (algebraMap R (FractionRing R)) w =
      Polynomial.aeval (MvPolynomial.map (algebraMap R (FractionRing R)) A) f) :
    ∃ fR : Polynomial R, w = Polynomial.aeval A fR := by
  let ι := algebraMap R (FractionRing R)
  let a0 := A.coeff 0
  let A0 := A - MvPolynomial.C a0
  let f' := f.comp (Polynomial.X + Polynomial.C (ι a0))
  have hf' : MvPolynomial.map ι w = Polynomial.aeval (MvPolynomial.map ι A0) f' := by
    dsimp only [f']
    rw [Polynomial.aeval_comp, map_add, Polynomial.aeval_X, Polynomial.aeval_C]
    have hA0 : MvPolynomial.map ι A0 + algebraMap (FractionRing R) _ (ι a0) =
        MvPolynomial.map ι A := by
      dsimp only [A0]
      rw [map_sub, MvPolynomial.map_C]
      change MvPolynomial.map ι A - MvPolynomial.C (ι a0) + MvPolynomial.C (ι a0) =
        MvPolynomial.map ι A
      ring
    rw [hA0]
    exact hf
  have hsurj : ∀ k : ℕ, ∃ (a : R) (s : nonZeroDivisors R), ι s * f'.coeff k = ι a := by
    intro k
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) (f'.coeff k)
    exact ⟨a, s, by rw [mul_comm]; exact h⟩
  choose num den hden using hsurj
  let S_prod : nonZeroDivisors R := ∏ k ∈ f'.support, den k
  let s : R := S_prod.1
  have hs_ne : s ≠ 0 := nonZeroDivisors.ne_zero S_prod.2
  have hmul_mem : ∀ k : ℕ, ∃ c : R, ι s * f'.coeff k = ι c := by
    intro k
    by_cases hk : k ∈ f'.support
    · obtain ⟨t, ht⟩ : ∃ t : R, s = t * (den k).1 := by
        refine ⟨(∏ j ∈ f'.support.erase k, den j).1, ?_⟩
        dsimp only [s, S_prod]
        have hprod := Finset.mul_prod_erase f'.support den hk
        rw [← hprod, Submonoid.coe_mul, mul_comm]
      refine ⟨t * num k, ?_⟩
      rw [ht, map_mul, mul_assoc, hden k, ← map_mul]
    · refine ⟨0, ?_⟩
      rw [Polynomial.notMem_support_iff.mp hk, mul_zero, map_zero]
  choose coeff_h hcoeff_h using hmul_mem
  let h : Polynomial R := ∑ k ∈ f'.support, Polynomial.monomial k (coeff_h k)
  have hh_map : h.map ι = Polynomial.C (ι s) * f' := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    dsimp only [h]
    rw [Polynomial.finsetSum_coeff]
    have hsum : ∀ j ∈ f'.support,
        (Polynomial.monomial j (coeff_h j)).coeff k = if j = k then coeff_h j else 0 := by
      intro j _
      rw [Polynomial.coeff_monomial]
    rw [Finset.sum_congr rfl hsum]
    by_cases hk : k ∈ f'.support
    · rw [Finset.sum_ite_eq' f'.support k coeff_h, if_pos hk, hcoeff_h k]
    · rw [Finset.sum_ite_eq' f'.support k coeff_h, if_neg hk, map_zero,
        Polynomial.notMem_support_iff.mp hk, mul_zero]
  have hh_aeval : Polynomial.aeval A0 h = MvPolynomial.C s * w := by
    apply MvPolynomial.map_injective ι (IsFractionRing.injective R (FractionRing R))
    rw [← aeval_map ι A0 h, hh_map, map_mul, Polynomial.aeval_C, ← hf', map_mul,
      MvPolynomial.map_C]
    rfl
  let I : Ideal R := Ideal.span {s}
  let π := Ideal.Quotient.mk I
  have hI_aeval : Polynomial.aeval (MvPolynomial.map π A0) (h.map π) = 0 := by
    rw [aeval_map π A0 h, hh_aeval, map_mul, MvPolynomial.map_C]
    have hπs : π s = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hπs, map_zero, zero_mul]
  have hA0_zero : (MvPolynomial.map π A0).coeff 0 = 0 := by
    rw [MvPolynomial.coeff_map]
    have h0 : A0.coeff 0 = 0 := by simp [A0, a0]
    rw [h0, map_zero]
  have hA0_unit : (1 : R ⧸ I) ∈ Ideal.span (Set.range (MvPolynomial.map π A0).coeff) := by
    have h1 := unit_content_of_jac_eq_one A B hAB
    have hmem : π 1 ∈ Ideal.map π (Ideal.span (Set.range A0.coeff)) :=
      Ideal.mem_map_of_mem π h1
    rw [map_one, Ideal.map_span] at hmem
    have hsub : π '' Set.range A0.coeff ⊆ Set.range (MvPolynomial.map π A0).coeff := by
      rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨m, (MvPolynomial.coeff_map π A0 m).symm⟩
    exact Ideal.span_mono hsub hmem
  have hh_π : h.map π = 0 :=
    aeval_eq_zero_of_unit_content (MvPolynomial.map π A0) hA0_zero hA0_unit
      (h.map π).natDegree (h.map π) le_rfl hI_aeval
  have hdvd : ∀ k : ℕ, ∃ q : R, h.coeff k = s * q := by
    intro k
    have hk0 : π (h.coeff k) = 0 := by
      rw [← Polynomial.coeff_map, hh_π, Polynomial.coeff_zero]
    have hmem : h.coeff k ∈ Ideal.span {s} := Ideal.Quotient.eq_zero_iff_mem.mp hk0
    exact Ideal.mem_span_singleton.mp hmem
  choose q_h hq_h using hdvd
  let h0 : Polynomial R := ∑ k ∈ h.support, Polynomial.monomial k (q_h k)
  have hh_eq : h = Polynomial.C s * h0 := by
    ext k
    rw [Polynomial.coeff_C_mul]
    have hh0_coeff : h0.coeff k = if k ∈ h.support then q_h k else 0 := by
      dsimp only [h0]
      rw [Polynomial.finsetSum_coeff]
      have hsum : ∀ j ∈ h.support,
          (Polynomial.monomial j (q_h j)).coeff k = if j = k then q_h j else 0 := by
        intro j _
        rw [Polynomial.coeff_monomial]
      rw [Finset.sum_congr rfl hsum, Finset.sum_ite_eq' h.support k q_h]
    rw [hh0_coeff]
    by_cases hk : k ∈ h.support
    · rw [if_pos hk, hq_h k]
    · rw [if_neg hk, mul_zero, Polynomial.notMem_support_iff.mp hk]
  have hw_eq : Polynomial.aeval A0 h0 = w := by
    have hmul : MvPolynomial.C s * Polynomial.aeval A0 h0 = MvPolynomial.C s * w := by
      rw [← hh_aeval, hh_eq, map_mul, Polynomial.aeval_C]
      rfl
    have hCs_ne : (MvPolynomial.C s : MvPolynomial (Fin 2) R) ≠ 0 := by
      intro h0'
      exact hs_ne (by simpa using congrArg (MvPolynomial.coeff 0) h0')
    exact mul_left_cancel₀ hCs_ne hmul
  refine ⟨h0.comp (Polynomial.X - Polynomial.C a0), ?_⟩
  rw [Polynomial.aeval_comp, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  exact hw_eq.symm

end MO315073Proof

theorem OMA.solution : type_of% @OMA.S_mo_315073.main := by
  intro R _ _ _ A B w C hAB hw0 hw1
  have hAw : OMA.S_mo_315073.jac A w = 0 := by
    dsimp only [OMA.S_mo_315073.jac]
    rw [hw0, hw1]
    ring
  let ι := algebraMap R (FractionRing R)
  have hAB_K : OMA.S_mo_315073.jac (MvPolynomial.map ι A) (MvPolynomial.map ι B) = 1 := by
    rw [MO315073Proof.jac_map, hAB, map_one]
  have hAw_K : OMA.S_mo_315073.jac (MvPolynomial.map ι A) (MvPolynomial.map ι w) = 0 := by
    rw [MO315073Proof.jac_map, hAw, map_zero]
  obtain ⟨fK, hfK⟩ :=
    MO315073Proof.exists_aeval_over_field (MvPolynomial.map ι A) (MvPolynomial.map ι B) hAB_K
      (MvPolynomial.map ι w).totalDegree (MvPolynomial.map ι w) le_rfl hAw_K
  obtain ⟨fR, hfR⟩ :=
    MO315073Proof.descent_from_fractionRing A B w hAB fK hfK
  refine ⟨fR, hfR, ?_⟩
  have hderiv0 : MvPolynomial.pderiv 0 w =
      Polynomial.aeval A fR.derivative * MvPolynomial.pderiv 0 A := by
    rw [hfR, MO315073Proof.pderiv_aeval]
  have hderiv1 : MvPolynomial.pderiv 1 w =
      Polynomial.aeval A fR.derivative * MvPolynomial.pderiv 1 A := by
    rw [hfR, MO315073Proof.pderiv_aeval]
  have hAB' : MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 B -
      MvPolynomial.pderiv 1 A * MvPolynomial.pderiv 0 B = 1 := hAB
  linear_combination -(C - Polynomial.aeval A fR.derivative) * hAB' +
    MvPolynomial.pderiv 1 B * (hderiv0 - hw0) -
    MvPolynomial.pderiv 0 B * (hderiv1 - hw1)
