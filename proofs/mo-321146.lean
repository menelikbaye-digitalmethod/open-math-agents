import OMAStatements.S_mo_321146

namespace OMA.P_mo_321146

open OMA.S_mo_321146
open MvPolynomial

private lemma isHomogeneous_of_isPartitioned {R : Type*} [CommRing R] {d n : ℕ}
    {f : MvPolynomial (Fin d × Fin n) R} (hf : IsPartitionedHomogeneous f) :
    f.IsHomogeneous d := by
  intro m hm
  have hmem : m ∈ f.support := Finsupp.mem_support_iff.mpr hm
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]
  rw [Fintype.sum_prod_type]
  calc
    ∑ i : Fin d, ∑ j : Fin n, m (i, j) = ∑ i : Fin d, (1 : ℕ) := by
      refine Finset.sum_congr rfl fun i _ => hf m hmem i
    _ = d := by simp

private lemma homogeneousComponent_eq_self_of_isHomogeneous {R σ : Type*} [CommRing R]
    {φ : MvPolynomial σ R} {n : ℕ} (hφ : φ.IsHomogeneous n) :
    φ.homogeneousComponent n = φ := by
  ext m
  rw [coeff_homogeneousComponent]
  split_ifs with hm
  · rfl
  · by_contra hc
    have h1 := hφ (Ne.symm hc)
    rw [Finsupp.weight_apply] at h1
    apply hm
    rw [Finsupp.degree_apply]
    simpa [Finsupp.sum] using h1

private lemma homogeneousComponent_eq_zero_of_isHomogeneous {R σ : Type*} [CommRing R]
    {φ : MvPolynomial σ R} {n m : ℕ} (hφ : φ.IsHomogeneous n) (hne : n ≠ m) :
    φ.homogeneousComponent m = 0 := by
  ext s
  rw [coeff_homogeneousComponent, coeff_zero]
  split_ifs with hs
  · by_contra hc
    have h1 := hφ hc
    rw [Finsupp.weight_apply] at h1
    have h2 : Finsupp.degree s = n := by
      rw [Finsupp.degree_apply]
      simpa [Finsupp.sum] using h1
    exact hne (h2.symm.trans hs)
  · rfl

private lemma aeval_monomial_fin2 {R σ : Type*} [CommRing R] (f g : MvPolynomial σ R)
    (m : Fin 2 →₀ ℕ) (c : R) :
    aeval ![f, g] (monomial m c) = C c * f ^ m 0 * g ^ m 1 := by
  rw [aeval_monomial, algebraMap_eq]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [Fin.prod_univ_two, mul_assoc]

private lemma aeval_homogeneousComponent_isHomogeneous {R σ : Type*} [CommRing R]
    {d : ℕ} {f g : MvPolynomial σ R}
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (P : MvPolynomial (Fin 2) R) (k : ℕ) :
    (aeval ![f, g] (P.homogeneousComponent k)).IsHomogeneous (d * k) := by
  rw [(P.homogeneousComponent k).as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hdeg : m 0 + m 1 = k := by
    have h1 := (P.homogeneousComponent_isHomogeneous k) (Finsupp.mem_support_iff.mp hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
    simpa [Fin.sum_univ_two] using h1
  rw [aeval_monomial_fin2]
  have h1 : (C ((P.homogeneousComponent k).coeff m) * f ^ m 0).IsHomogeneous (d * m 0) :=
    (hf.pow (m 0)).C_mul _
  have h2 : (g ^ m 1).IsHomogeneous (d * m 1) := hg.pow (m 1)
  have h3 := h1.mul h2
  have hmul : d * m 0 + d * m 1 = d * k := by
    rw [← Nat.mul_add, hdeg]
  simpa [hmul] using h3

private lemma aeval_homogeneousComponent_eq_zero {R σ : Type*} [CommRing R]
    {d : ℕ} (hd : 1 ≤ d) {f g : MvPolynomial σ R}
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (P : MvPolynomial (Fin 2) R) (hP : aeval ![f, g] P = 0) (k : ℕ) :
    aeval ![f, g] (P.homogeneousComponent k) = 0 := by
  have hsum : P = ∑ j ∈ Finset.range (P.totalDegree + 1), P.homogeneousComponent j :=
    (sum_homogeneousComponent P).symm
  have h0 : (aeval ![f, g] P).homogeneousComponent (d * k) = 0 := by
    rw [hP, map_zero]
  rw [hsum, map_sum, map_sum] at h0
  by_cases hk : k < P.totalDegree + 1
  · have hmem : k ∈ Finset.range (P.totalDegree + 1) := Finset.mem_range.mpr hk
    rw [Finset.sum_eq_single k] at h0
    · rwa [homogeneousComponent_eq_self_of_isHomogeneous
        (aeval_homogeneousComponent_isHomogeneous hf hg P k)] at h0
    · intro j _ hjk
      have hne : d * j ≠ d * k := fun h => hjk (Nat.eq_of_mul_eq_mul_left (by omega) h)
      exact homogeneousComponent_eq_zero_of_isHomogeneous
        (aeval_homogeneousComponent_isHomogeneous hf hg P j) hne
    · intro hnot
      exact absurd hmem hnot
  · have hzero : P.homogeneousComponent k = 0 :=
      MvPolynomial.homogeneousComponent_eq_zero k P (by omega)
    rw [hzero, map_zero]

private lemma map_aeval_fin2 {R S σ : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f g : MvPolynomial σ R) (P : MvPolynomial (Fin 2) R) :
    (aeval ![f, g] P).map φ = aeval ![f.map φ, g.map φ] (P.map φ) := by
  rw [P.as_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_monomial, aeval_monomial_fin2, aeval_monomial_fin2]
  simp [map_mul, map_pow, map_C]

private lemma field_case_homogeneous {K σ : Type*} [Field K]
    {f g : MvPolynomial σ K}
    (hli : ∀ a b : K, a • f + b • g = 0 → a = 0 ∧ b = 0)
    {k : ℕ} {P : MvPolynomial (Fin 2) K} (hPk : P.IsHomogeneous k)
    (hP : aeval ![f, g] P = 0) : P = 0 := by
  by_contra hPne
  have hg_ne : g ≠ 0 := by
    intro hg0
    have h := hli 0 1 (by simp [hg0])
    exact one_ne_zero h.2
  let L := AlgebraicClosure K
  let ιKL : K →+* L := algebraMap K L
  let fL : MvPolynomial σ L := f.map ιKL
  let gL : MvPolynomial σ L := g.map ιKL
  let PL : MvPolynomial (Fin 2) L := P.map ιKL
  have hgL_ne : gL ≠ 0 := by
    intro h0
    apply hg_ne
    ext m
    have hm := congrArg (coeff m) h0
    simp only [gL, coeff_map, coeff_zero] at hm
    exact ιKL.injective (by simpa using hm)
  let q : Polynomial L := aeval ![Polynomial.X, (1 : Polynomial L)] PL
  have hq_ne : q ≠ 0 := by
    have hex : ∃ m : Fin 2 →₀ ℕ, P.coeff m ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hPne
      ext m
      exact hall m
    rcases hex with ⟨m0, hm0⟩
    have hdeg0 : m0 0 + m0 1 = k := by
      have h1 := hPk hm0
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
      simpa [Fin.sum_univ_two] using h1
    intro hq0
    have hcoeff : q.coeff (m0 0) = ιKL (P.coeff m0) := by
      dsimp only [q]
      rw [PL.as_sum, map_sum, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single m0]
      · rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        simp [Fin.prod_univ_two, PL, coeff_map]
      · intro m hm hne
        have hmP : P.coeff m ≠ 0 := by
          intro h0
          have hmem : PL.coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
          exact hmem (by simp [PL, coeff_map, h0])
        have hdegm : m 0 + m 1 = k := by
          have h1 := hPk hmP
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
          simpa [Fin.sum_univ_two] using h1
        have hm0ne : m 0 ≠ m0 0 := by
          intro heq
          apply hne
          ext i
          fin_cases i
          · exact heq
          · change m 1 = m0 1
            omega
        rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        simp [Fin.prod_univ_two, hm0ne.symm]
      · intro hnot
        exfalso
        apply hnot
        rw [MvPolynomial.mem_support_iff]
        simp [PL, coeff_map, hm0]
    rw [hq0, Polynomial.coeff_zero] at hcoeff
    exact hm0 (ιKL.injective (by simpa using hcoeff.symm))
  let F := FractionRing (MvPolynomial σ L)
  let jLF : L →+* F := (algebraMap (MvPolynomial σ L) F).comp C
  let fF : F := algebraMap (MvPolynomial σ L) F fL
  let gF : F := algebraMap (MvPolynomial σ L) F gL
  have hgF_ne : gF ≠ 0 := by
    intro h0
    exact hgL_ne (IsFractionRing.injective (MvPolynomial σ L) F (by simpa [gF] using h0))
  let r : F := fF / gF
  have heval_zero : Polynomial.eval₂ jLF r q = 0 := by
    have hmul : Polynomial.eval₂ jLF r q * gF ^ k =
        algebraMap (MvPolynomial σ L) F (aeval ![fL, gL] PL) := by
      dsimp only [q]
      rw [PL.as_sum, map_sum, Polynomial.eval₂_finsetSum, Finset.sum_mul, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmP : P.coeff m ≠ 0 := by
        intro h0
        have hmem : PL.coeff m ≠ 0 := Finsupp.mem_support_iff.mp hm
        exact hmem (by simp [PL, coeff_map, h0])
      have hdegm : m 0 + m 1 = k := by
        have h1 := hPk hmP
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
        simpa [Fin.sum_univ_two] using h1
      rw [aeval_monomial, aeval_monomial]
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
        algebraMap_eq, Polynomial.algebraMap_eq]
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
      rw [map_mul, map_mul, map_pow, map_pow]
      dsimp only [r, fF, gF, jLF]
      rw [div_pow, RingHom.comp_apply]
      have hpow : (algebraMap (MvPolynomial σ L) F gL) ^ k =
          (algebraMap (MvPolynomial σ L) F gL) ^ m 0 *
            (algebraMap (MvPolynomial σ L) F gL) ^ m 1 := by
        rw [← pow_add, hdegm]
      rw [hpow]
      have hgF_pow : (algebraMap (MvPolynomial σ L) F gL) ^ m 0 ≠ 0 := pow_ne_zero _ hgF_ne
      calc
        (algebraMap (MvPolynomial σ L) F (C (PL.coeff m)) *
            ((algebraMap (MvPolynomial σ L) F fL) ^ m 0 /
              (algebraMap (MvPolynomial σ L) F gL) ^ m 0)) *
            ((algebraMap (MvPolynomial σ L) F gL) ^ m 0 *
              (algebraMap (MvPolynomial σ L) F gL) ^ m 1)
            = algebraMap (MvPolynomial σ L) F (C (PL.coeff m)) *
                (((algebraMap (MvPolynomial σ L) F fL) ^ m 0 /
                  (algebraMap (MvPolynomial σ L) F gL) ^ m 0) *
                  (algebraMap (MvPolynomial σ L) F gL) ^ m 0) *
                (algebraMap (MvPolynomial σ L) F gL) ^ m 1 := by ring
        _ = algebraMap (MvPolynomial σ L) F (C (PL.coeff m)) *
              (algebraMap (MvPolynomial σ L) F fL) ^ m 0 *
              (algebraMap (MvPolynomial σ L) F gL) ^ m 1 := by
                rw [div_mul_cancel₀ _ hgF_pow]
        _ = algebraMap (MvPolynomial σ L) F (C (PL.coeff m)) *
              ((algebraMap (MvPolynomial σ L) F fL) ^ m 0 *
                (algebraMap (MvPolynomial σ L) F gL) ^ m 1) := by ring
    have hPL_zero : aeval ![fL, gL] PL = 0 := by
      rw [← map_aeval_fin2 ιKL f g P, hP, map_zero]
    rw [hPL_zero, map_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero k hgF_ne)
  have hsplits : q.Splits := IsAlgClosed.splits q
  have hfac := hsplits.eq_prod_roots
  have heval_fac := congrArg (Polynomial.eval₂ jLF r) hfac
  rw [heval_zero, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_multiset_prod] at heval_fac
  have hlc : jLF q.leadingCoeff ≠ 0 := by
    intro h0
    have h1 : C q.leadingCoeff = (0 : MvPolynomial σ L) :=
      IsFractionRing.injective (MvPolynomial σ L) F (by simpa [jLF] using h0)
    have h2 : q.leadingCoeff = 0 := C_eq_zero.mp h1
    exact hq_ne (Polynomial.leadingCoeff_eq_zero.mp h2)
  have hprod0 : (Multiset.map (fun x => Polynomial.eval₂ jLF r x)
      (Multiset.map (fun a => Polynomial.X - Polynomial.C a) q.roots)).prod = 0 :=
    (mul_eq_zero.mp heval_fac.symm).resolve_left hlc
  rw [Multiset.prod_eq_zero_iff] at hprod0
  rcases Multiset.mem_map.mp hprod0 with ⟨p1, hp1, hev1⟩
  rcases Multiset.mem_map.mp hp1 with ⟨a, _, rfl⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero] at hev1
  have hfL_eq : fL = C a * gL := by
    have h1 : fF = algebraMap (MvPolynomial σ L) F (C a * gL) := by
      rw [map_mul]
      dsimp only [r, jLF] at hev1
      rw [RingHom.comp_apply] at hev1
      have h2 := (div_eq_iff hgF_ne).mp hev1
      simpa [fF, gF] using h2
    exact IsFractionRing.injective (MvPolynomial σ L) F h1
  have hex_g : ∃ μ : σ →₀ ℕ, g.coeff μ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hg_ne (MvPolynomial.ext _ _ hall)
  rcases hex_g with ⟨μ, hμ⟩
  let lam : K := f.coeff μ / g.coeff μ
  have ha_eq : a = ιKL lam := by
    have hcoeff := congrArg (coeff μ) hfL_eq
    simp only [fL, gL, coeff_map, coeff_C_mul] at hcoeff
    have hgμL : ιKL (g.coeff μ) ≠ 0 := fun h => hμ (ιKL.injective (by simpa using h))
    dsimp only [lam]
    rw [map_div₀]
    exact (eq_div_iff hgμL).mpr hcoeff.symm
  have hfg : (1 : K) • f + (-lam) • g = 0 := by
    ext ν
    have hcoeff := congrArg (coeff ν) hfL_eq
    simp only [fL, gL, coeff_map, coeff_C_mul, ha_eq] at hcoeff
    have h1 : f.coeff ν = lam * g.coeff ν :=
      ιKL.injective (by simpa [map_mul] using hcoeff)
    simp [h1]
  exact one_ne_zero (hli 1 (-lam) hfg).1

private def annPoly {A : Type*} [CommRing A] (Q : MvPolynomial (Fin 2) A) : Ideal A where
  carrier := {s : A | s • Q = 0}
  add_mem' {x y} hx hy := by
    change (x + y) • Q = 0
    rw [add_smul, hx, hy, add_zero]
  zero_mem' := by change (0 : A) • Q = 0; simp
  smul_mem' c {x} hx := by
    change (c * x) • Q = 0
    rw [mul_smul, hx, smul_zero]

private def annSubmodule {A : Type*} [CommRing A] (p : Ideal A) : Submodule A A where
  carrier := {y : A | ∀ s ∈ p, s * y = 0}
  add_mem' {x y} hx hy s hs := by rw [mul_add, hx s hs, hy s hs, add_zero]
  zero_mem' s _ := mul_zero s
  smul_mem' c {x} hx s hs := by
    simp only [smul_eq_mul]
    rw [← mul_assoc, mul_comm s c, mul_assoc, hx s hs, mul_zero]

private lemma noetherian_case_homogeneous {A σ : Type*} [CommRing A] [IsNoetherianRing A]
    {f g : MvPolynomial σ A}
    (hli : ∀ a b : A, a • f + b • g = 0 → a = 0 ∧ b = 0)
    {k : ℕ} {P : MvPolynomial (Fin 2) A} (hPk : P.IsHomogeneous k)
    (hP : aeval ![f, g] P = 0) : P = 0 := by
  by_contra hPne
  let S : Set (Ideal A) := {I | ∃ r : A, r • P ≠ 0 ∧ I = annPoly (r • P)}
  have hSne : S.Nonempty := ⟨annPoly P, 1, by simpa using hPne, by simp⟩
  obtain ⟨(p : Ideal A), hpS, hp_max⟩ :=
    set_has_maximal_iff_noetherian.mpr ‹IsNoetherianRing A› S hSne
  have hex_card : ∃ m : ℕ, ∃ r : A, r • P ≠ 0 ∧ annPoly (r • P) = p ∧ (r • P).support.card = m := by
    rcases hpS with ⟨r, hr, rfl⟩
    exact ⟨(r • P).support.card, r, hr, rfl, rfl⟩
  classical
  let m0 := Nat.find hex_card
  obtain ⟨r0, hr0_ne, hr0_ann, hr0_card⟩ := Nat.find_spec hex_card
  let Q : MvPolynomial (Fin 2) A := r0 • P
  have hQ_ne : Q ≠ 0 := hr0_ne
  have hQ_ann : annPoly Q = p := hr0_ann
  have hQ_hom : Q.IsHomogeneous k := by
    have hQC : Q = C r0 * P := by dsimp only [Q]; rw [smul_eq_C_mul]
    rw [hQC]
    exact hPk.C_mul r0
  have hQ_eval : aeval ![f, g] Q = 0 := by
    dsimp only [Q]
    rw [map_smul, hP, smul_zero]
  have hp_prime : p.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : A) ∈ p := htop ▸ Submodule.mem_top
      rw [← hQ_ann] at h1
      exact hQ_ne (by simpa [annPoly] using h1)
    · intro s t hst
      by_cases ht : t ∈ p
      · exact Or.inr ht
      · left
        have htQ_ne : t • Q ≠ 0 := by
          intro h0
          apply ht
          rw [← hQ_ann]
          exact h0
        have htQ_S : annPoly (t • Q) ∈ S := ⟨t * r0, by rwa [mul_smul], by rw [mul_smul]⟩
        have hle : p ≤ annPoly (t • Q) := by
          intro x hx
          rw [← hQ_ann] at hx
          change x • (t • Q) = 0
          rw [smul_comm, hx, smul_zero]
        have heq : annPoly (t • Q) = p := le_antisymm (by
          by_contra hnot
          exact hp_max (annPoly (t • Q)) htQ_S
            (lt_of_le_of_ne hle (Ne.symm (fun h => hnot (le_of_eq h))))) hle
        rw [← heq]
        change s • (t • Q) = 0
        rw [← mul_smul]
        rw [← hQ_ann] at hst
        exact hst
  have hQ_coeff_ann : ∀ α ∈ Q.support, ∀ s : A, s * Q.coeff α = 0 ↔ s ∈ p := by
    intro α hα s
    constructor
    · intro hs0
      by_contra hsp
      have hsQ_ne : s • Q ≠ 0 := by
        intro h0
        apply hsp
        rw [← hQ_ann]
        exact h0
      have hsQ_S : annPoly (s • Q) ∈ S := ⟨s * r0, by rwa [mul_smul], by rw [mul_smul]⟩
      have hle : p ≤ annPoly (s • Q) := by
        intro x hx
        rw [← hQ_ann] at hx
        change x • (s • Q) = 0
        rw [smul_comm, hx, smul_zero]
      have heq : annPoly (s • Q) = p := le_antisymm (by
        by_contra hnot
        exact hp_max (annPoly (s • Q)) hsQ_S
          (lt_of_le_of_ne hle (Ne.symm (fun h => hnot (le_of_eq h))))) hle
      have hsub : (s • Q).support ⊆ Q.support.erase α := by
        intro β hβ
        rw [Finset.mem_erase]
        refine ⟨?_, ?_⟩
        · intro hβα
          subst hβα
          have hnz : (s • Q).coeff β ≠ 0 := Finsupp.mem_support_iff.mp hβ
          rw [coeff_smul, smul_eq_mul, hs0] at hnz
          exact hnz rfl
        · rw [MvPolynomial.mem_support_iff] at hβ ⊢
          intro h0
          apply hβ
          rw [coeff_smul, smul_eq_mul, h0, mul_zero]
      have hlt : (s • Q).support.card < m0 := by
        calc
          (s • Q).support.card ≤ (Q.support.erase α).card := Finset.card_le_card hsub
          _ < Q.support.card := Finset.card_erase_lt_of_mem hα
          _ = m0 := hr0_card
      exact Nat.find_min hex_card hlt ⟨s * r0, by rwa [mul_smul], by rwa [mul_smul], by rw [mul_smul]⟩
    · intro hsp
      rw [← hQ_ann] at hsp
      have h1 : s • Q = 0 := hsp
      have h2 := congrArg (coeff α) h1
      simpa [coeff_smul] using h2
  have : p.IsPrime := hp_prime
  let D := A ⧸ p
  let mkD : A →+* D := Ideal.Quotient.mk p
  let K := FractionRing D
  let M0 := annSubmodule p
  let instSmul : SMul D M0 := ⟨fun d y =>
    Quotient.liftOn' d (fun a => (⟨a * y.1, fun s hs => by
      have : s * (a * y.1) = a * (s * y.1) := by ring
      rw [this, y.2 s hs, mul_zero]⟩ : M0))
      (fun a b hab => by
        ext
        have hsub : b - a ∈ p := by
          have h1 : -a + b ∈ p := QuotientAddGroup.leftRel_apply.mp hab
          simpa [sub_eq_neg_add] using h1
        have h1 : (b - a) * y.1 = 0 := y.2 (b - a) hsub
        have h2 : b * y.1 - a * y.1 = 0 := by rwa [sub_mul] at h1
        exact (sub_eq_zero.mp h2).symm)⟩
  let : SMul D M0 := instSmul
  have hsmul_mk : ∀ (a : A) (y : M0), (mkD a • y : M0).1 = a * y.1 := fun _ _ => rfl
  let : Module D M0 :=
    { one_smul := fun y => by
        ext
        change (1 : A) * y.1 = y.1
        exact one_mul y.1
      mul_smul := fun d1 d2 y => by
        refine Quotient.inductionOn₂' d1 d2 fun a b => ?_
        ext
        change (a * b) * y.1 = a * (b * y.1)
        exact mul_assoc a b y.1
      smul_zero := fun d => by
        refine Quotient.inductionOn' d fun a => ?_
        ext
        change a * (0 : A) = 0
        exact mul_zero a
      smul_add := fun d y1 y2 => by
        refine Quotient.inductionOn' d fun a => ?_
        ext
        change a * (y1.1 + y2.1) = a * y1.1 + a * y2.1
        exact mul_add a y1.1 y2.1
      add_smul := fun d1 d2 y => by
        refine Quotient.inductionOn₂' d1 d2 fun a b => ?_
        ext
        change (a + b) * y.1 = a * y.1 + b * y.1
        exact add_mul a b y.1
      zero_smul := fun y => by
        ext
        change (0 : A) * y.1 = 0
        exact zero_mul y.1 }
  let V := LocalizedModule (nonZeroDivisors D) M0
  have hQ_supp_ne : Q.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hQ_ne
    ext α
    by_contra hc
    have : α ∈ Q.support := Finsupp.mem_support_iff.mpr hc
    rw [hempty] at this
    exact Finset.notMem_empty α this
  rcases hQ_supp_ne with ⟨α0, hα0⟩
  have hQ_mem_M0 : ∀ α : Fin 2 →₀ ℕ, Q.coeff α ∈ M0 := by
    intro α s hs
    by_cases hα : α ∈ Q.support
    · exact (hQ_coeff_ann α hα s).mpr hs
    · have h0 : Q.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
      rw [h0, mul_zero]
  let c0 : M0 := ⟨Q.coeff α0, hQ_mem_M0 α0⟩
  let v0 : V := LocalizedModule.mk c0 1
  have hv0_ne : v0 ≠ 0 := by
    intro hv0
    have hv0' : LocalizedModule.mk c0 (1 : nonZeroDivisors D) =
        LocalizedModule.mk (0 : M0) (1 : nonZeroDivisors D) := by
      simpa [v0, LocalizedModule.zero_mk] using hv0
    rw [LocalizedModule.mk_eq] at hv0'
    rcases hv0' with ⟨t, ht⟩
    simp only [one_smul, smul_zero] at ht
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective t.1
    have hap : a ∉ p := by
      intro hap
      have ht0 : t.1 = 0 := by
        rw [← ha]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hap
      exact nonZeroDivisors.ne_zero t.2 ht0
    have ha0 : a * Q.coeff α0 = 0 := by
      have ht' : (t.1 • c0 : M0) = 0 := ht
      rw [← ha] at ht'
      exact congrArg Subtype.val ht'
    exact hap ((hQ_coeff_ann α0 hα0 a).mp ha0)
  let B := Module.Basis.ofVectorSpace K V
  have hex_coord : ∃ i, B.repr v0 i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv0_ne
    apply B.repr.injective
    ext i
    simpa using hall i
  rcases hex_coord with ⟨i0, hi0⟩
  let φ : V →ₗ[K] K := (Finsupp.lapply i0).comp B.repr.toLinearMap
  have hφ_v0 : φ v0 ≠ 0 := hi0
  let ψ : M0 →ₗ[D] K :=
    { toFun := fun m => φ (LocalizedModule.mk m 1)
      map_add' := fun m1 m2 => by
        have hadd : LocalizedModule.mk m1 (1 : nonZeroDivisors D) + LocalizedModule.mk m2 1 =
            LocalizedModule.mk (m1 + m2) 1 := by
          rw [LocalizedModule.mk_add_mk]
          simp
        rw [← hadd, map_add]
      map_smul' := fun d m => by
        simp only [RingHom.id_apply]
        have h1 : LocalizedModule.mk (d • m) (1 : nonZeroDivisors D) =
            (algebraMap D K d) • LocalizedModule.mk m (1 : nonZeroDivisors D) := by
          change LocalizedModule.mk (d • m) 1 =
            (Localization.mk d 1 : Localization (nonZeroDivisors D)) • LocalizedModule.mk m 1
          rw [LocalizedModule.mk_smul_mk]
          simp
        rw [h1, map_smul, smul_eq_mul, Algebra.smul_def] }
  let jAK : A →+* K := (algebraMap D K).comp mkD
  let fK : MvPolynomial σ K := f.map jAK
  let gK : MvPolynomial σ K := g.map jAK
  let QK : MvPolynomial (Fin 2) K :=
    ∑ α ∈ Q.support, monomial α (ψ ⟨Q.coeff α, hQ_mem_M0 α⟩)
  have hQK_coeff : ∀ α : Fin 2 →₀ ℕ, QK.coeff α = ψ ⟨Q.coeff α, hQ_mem_M0 α⟩ := by
    intro α
    dsimp only [QK]
    rw [coeff_sum]
    by_cases hα : α ∈ Q.support
    · rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hβα
        rw [coeff_monomial, if_neg hβα]
      · intro hnot; exact absurd hα hnot
    · have h0 : Q.coeff α = 0 := MvPolynomial.notMem_support_iff.mp hα
      have hm0 : (⟨Q.coeff α, hQ_mem_M0 α⟩ : M0) = 0 := Subtype.ext h0
      rw [hm0, map_zero]
      refine Finset.sum_eq_zero fun β hβ => ?_
      have hβα : β ≠ α := fun h => hα (h ▸ hβ)
      rw [coeff_monomial, if_neg hβα]
  have hQK_ne : QK ≠ 0 := by
    intro h0
    have h1 := congrArg (coeff α0) h0
    rw [hQK_coeff α0, coeff_zero] at h1
    exact hφ_v0 h1
  have hQK_hom : QK.IsHomogeneous k := by
    intro α hα
    rw [hQK_coeff α] at hα
    have hQα : Q.coeff α ≠ 0 := by
      intro h0
      have hm0 : (⟨Q.coeff α, hQ_mem_M0 α⟩ : M0) = 0 := Subtype.ext h0
      rw [hm0, map_zero] at hα
      exact hα rfl
    exact hQ_hom hQα
  have hQK_eval : aeval ![fK, gK] QK = 0 := by
    ext μ
    rw [coeff_zero]
    dsimp only [QK]
    rw [map_sum, coeff_sum]
    have hterm : ∀ α ∈ Q.support,
        (aeval ![fK, gK] (monomial α (ψ ⟨Q.coeff α, hQ_mem_M0 α⟩))).coeff μ =
        ψ (mkD ((f ^ α 0 * g ^ α 1).coeff μ) • ⟨Q.coeff α, hQ_mem_M0 α⟩) := by
      intro α _
      rw [aeval_monomial_fin2, mul_assoc, coeff_C_mul]
      have hpow : (fK ^ α 0 * gK ^ α 1).coeff μ = jAK ((f ^ α 0 * g ^ α 1).coeff μ) := by
        dsimp only [fK, gK]
        rw [← map_pow, ← map_pow, ← map_mul, coeff_map]
      rw [hpow, map_smul, Algebra.smul_def, mul_comm]
      rfl
    rw [Finset.sum_congr rfl hterm, ← map_sum]
    have hsum0 : (∑ α ∈ Q.support,
        mkD ((f ^ α 0 * g ^ α 1).coeff μ) • (⟨Q.coeff α, hQ_mem_M0 α⟩ : M0)) = 0 := by
      ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      have hQ0 : (aeval ![f, g] Q).coeff μ = 0 := by rw [hQ_eval, coeff_zero]
      rw [Q.as_sum, map_sum, coeff_sum] at hQ0
      have hterm2 : ∀ α ∈ Q.support,
          (mkD ((f ^ α 0 * g ^ α 1).coeff μ) • (⟨Q.coeff α, hQ_mem_M0 α⟩ : M0)).1 =
          (aeval ![f, g] (monomial α (Q.coeff α))).coeff μ := by
        intro α _
        rw [hsmul_mk, aeval_monomial_fin2, mul_assoc, coeff_C_mul, mul_comm]
      rw [Finset.sum_congr rfl hterm2]
      exact hQ0
    rw [hsum0, map_zero]
  have hnot_li : ¬ (∀ a b : K, a • fK + b • gK = 0 → a = 0 ∧ b = 0) := by
    intro hliK
    exact hQK_ne (field_case_homogeneous hliK hQK_hom hQK_eval)
  push Not at hnot_li
  rcases hnot_li with ⟨aK, bK, hab_eq, hab_ne⟩
  rcases IsFractionRing.div_surjective (A := D) aK with ⟨na, da, hda, haK⟩
  rcases IsFractionRing.div_surjective (A := D) bK with ⟨nb, db, hdb, hbK⟩
  let aD : D := na * db
  let bD : D := nb * da
  have hdaK : algebraMap D K da ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero hda (IsFractionRing.injective D K (by simpa using h0))
  have hdbK : algebraMap D K db ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero hdb (IsFractionRing.injective D K (by simpa using h0))
  have habD_ne : aD ≠ 0 ∨ bD ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have ha0 : aK = 0 := by
      have hna0 : na = 0 := (mul_eq_zero.mp hboth.1).resolve_right (nonZeroDivisors.ne_zero hdb)
      rw [← haK, hna0, map_zero, zero_div]
    have hb0 : bK = 0 := by
      have hnb0 : nb = 0 := (mul_eq_zero.mp hboth.2).resolve_right (nonZeroDivisors.ne_zero hda)
      rw [← hbK, hnb0, map_zero, zero_div]
    exact (hab_ne ha0) hb0
  obtain ⟨aA, haA⟩ := Ideal.Quotient.mk_surjective aD
  obtain ⟨bA, hbA⟩ := Ideal.Quotient.mk_surjective bD
  have habA_mem : ∀ μ : σ →₀ ℕ, aA * f.coeff μ + bA * g.coeff μ ∈ p := by
    intro μ
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply IsFractionRing.injective D K
    rw [map_zero, map_add, map_mul, map_mul, map_add, map_mul, map_mul]
    have hcoeff := congrArg (coeff μ) hab_eq
    simp only [coeff_add, coeff_smul, coeff_zero, smul_eq_mul, fK, gK, coeff_map, jAK,
      RingHom.comp_apply] at hcoeff
    have hscale : (algebraMap D K da * algebraMap D K db) *
        (aK * algebraMap D K (mkD (f.coeff μ)) + bK * algebraMap D K (mkD (g.coeff μ))) = 0 := by
      rw [hcoeff, mul_zero]
    rw [← haK, ← hbK] at hscale
    have ha' : algebraMap D K (Ideal.Quotient.mk p aA) = algebraMap D K na * algebraMap D K db := by
      rw [haA]
      exact map_mul (algebraMap D K) na db
    have hb' : algebraMap D K (Ideal.Quotient.mk p bA) = algebraMap D K nb * algebraMap D K da := by
      rw [hbA]
      exact map_mul (algebraMap D K) nb da
    rw [ha', hb']
    change algebraMap D K na * algebraMap D K db * algebraMap D K (mkD (f.coeff μ)) +
      algebraMap D K nb * algebraMap D K da * algebraMap D K (mkD (g.coeff μ)) = 0
    have hsimp :
        (algebraMap D K da * algebraMap D K db) *
          (algebraMap D K na / algebraMap D K da * algebraMap D K (mkD (f.coeff μ)) +
           algebraMap D K nb / algebraMap D K db * algebraMap D K (mkD (g.coeff μ))) =
        algebraMap D K na * algebraMap D K db * algebraMap D K (mkD (f.coeff μ)) +
          algebraMap D K nb * algebraMap D K da * algebraMap D K (mkD (g.coeff μ)) := by
      rw [mul_add]
      congr 1
      · calc
          (algebraMap D K da * algebraMap D K db) *
              (algebraMap D K na / algebraMap D K da * algebraMap D K (mkD (f.coeff μ)))
              = (algebraMap D K da * (algebraMap D K na / algebraMap D K da)) *
                  (algebraMap D K db * algebraMap D K (mkD (f.coeff μ))) := by ring
          _ = algebraMap D K na * (algebraMap D K db * algebraMap D K (mkD (f.coeff μ))) := by
                rw [mul_div_cancel₀ _ hdaK]
          _ = algebraMap D K na * algebraMap D K db * algebraMap D K (mkD (f.coeff μ)) := by ring
      · calc
          (algebraMap D K da * algebraMap D K db) *
              (algebraMap D K nb / algebraMap D K db * algebraMap D K (mkD (g.coeff μ)))
              = (algebraMap D K db * (algebraMap D K nb / algebraMap D K db)) *
                  (algebraMap D K da * algebraMap D K (mkD (g.coeff μ))) := by ring
          _ = algebraMap D K nb * (algebraMap D K da * algebraMap D K (mkD (g.coeff μ))) := by
                rw [mul_div_cancel₀ _ hdbK]
          _ = algebraMap D K nb * algebraMap D K da * algebraMap D K (mkD (g.coeff μ)) := by ring
    rw [← hsimp]
    exact hscale
  have hlin_zero : (aA * Q.coeff α0) • f + (bA * Q.coeff α0) • g = 0 := by
    ext μ
    simp only [coeff_add, coeff_smul, coeff_zero, smul_eq_mul]
    have h1 : (aA * f.coeff μ + bA * g.coeff μ) * Q.coeff α0 = 0 :=
      (hQ_coeff_ann α0 hα0 _).mpr (habA_mem μ)
    linear_combination h1
  have hli_res := hli (aA * Q.coeff α0) (bA * Q.coeff α0) hlin_zero
  rcases habD_ne with haD_ne | hbD_ne
  · apply haD_ne
    rw [← haA]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hQ_coeff_ann α0 hα0 aA).mp hli_res.1)
  · apply hbD_ne
    rw [← hbA]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hQ_coeff_ann α0 hα0 bA).mp hli_res.2)

lemma main_aux : type_of% @OMA.S_mo_321146.main := by
  intro R _ d n hd f g hf hg hli P hP
  classical
  let S : Set R := ↑(f.coeffs ∪ g.coeffs ∪ P.coeffs)
  let A : Subalgebra ℤ R := Algebra.adjoin ℤ S
  have hSfin : S.Finite := Finset.finite_toSet _
  have : Algebra.FiniteType ℤ A := Algebra.FiniteType.adjoin_of_finite hSfin
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  let ιA : A →+* R := A.val.toRingHom
  have hf_mem : ∀ m : Fin d × Fin n →₀ ℕ, f.coeff m ∈ A := by
    intro m
    by_cases hm : m ∈ f.support
    · refine Algebra.subset_adjoin ?_
      simp only [S, Finset.mem_coe, Finset.mem_union]
      left; left
      exact MvPolynomial.coeff_mem_coeffs m (Finsupp.mem_support_iff.mp hm)
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      exact A.zero_mem
  have hg_mem : ∀ m : Fin d × Fin n →₀ ℕ, g.coeff m ∈ A := by
    intro m
    by_cases hm : m ∈ g.support
    · refine Algebra.subset_adjoin ?_
      simp only [S, Finset.mem_coe, Finset.mem_union]
      left; right
      exact MvPolynomial.coeff_mem_coeffs m (Finsupp.mem_support_iff.mp hm)
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      exact A.zero_mem
  have hP_mem : ∀ m : Fin 2 →₀ ℕ, P.coeff m ∈ A := by
    intro m
    by_cases hm : m ∈ P.support
    · refine Algebra.subset_adjoin ?_
      simp only [S, Finset.mem_coe, Finset.mem_union]
      right
      exact MvPolynomial.coeff_mem_coeffs m (Finsupp.mem_support_iff.mp hm)
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      exact A.zero_mem
  let fA : MvPolynomial (Fin d × Fin n) A :=
    ∑ m ∈ f.support, monomial m ⟨f.coeff m, hf_mem m⟩
  let gA : MvPolynomial (Fin d × Fin n) A :=
    ∑ m ∈ g.support, monomial m ⟨g.coeff m, hg_mem m⟩
  let PA : MvPolynomial (Fin 2) A :=
    ∑ m ∈ P.support, monomial m ⟨P.coeff m, hP_mem m⟩
  have hfA_map : fA.map ιA = f := by
    dsimp only [fA]
    rw [map_sum]
    conv_rhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun m _ => by simp [ιA]
  have hgA_map : gA.map ιA = g := by
    dsimp only [gA]
    rw [map_sum]
    conv_rhs => rw [g.as_sum]
    refine Finset.sum_congr rfl fun m _ => by simp [ιA]
  have hPA_map : PA.map ιA = P := by
    dsimp only [PA]
    rw [map_sum]
    conv_rhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun m _ => by simp [ιA]
  have hfA_hom : fA.IsHomogeneous d := by
    have hf_hom := isHomogeneous_of_isPartitioned hf
    intro m hm
    apply hf_hom
    intro h0
    apply hm
    have := congrArg (coeff m) hfA_map
    simp only [coeff_map, h0] at this
    exact Subtype.ext this
  have hgA_hom : gA.IsHomogeneous d := by
    have hg_hom := isHomogeneous_of_isPartitioned hg
    intro m hm
    apply hg_hom
    intro h0
    apply hm
    have := congrArg (coeff m) hgA_map
    simp only [coeff_map, h0] at this
    exact Subtype.ext this
  have hliA : ∀ a b : A, a • fA + b • gA = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hmap : (a : R) • f + (b : R) • g = 0 := by
      have h1 := congrArg (MvPolynomial.map ιA) hab
      rw [map_add, map_zero] at h1
      have hsm : ∀ (c : A) (q : MvPolynomial (Fin d × Fin n) A),
          (c • q).map ιA = (c : R) • (q.map ιA) := by
        intro c q
        ext m
        simp [coeff_map, coeff_smul, ιA]
      rw [hsm, hsm, hfA_map, hgA_map] at h1
      exact h1
    have hres := hli a b hmap
    exact ⟨Subtype.ext hres.1, Subtype.ext hres.2⟩
  have hPA_eval : aeval ![fA, gA] PA = 0 := by
    have hmap : (aeval ![fA, gA] PA).map ιA = 0 := by
      rw [map_aeval_fin2 ιA fA gA PA, hfA_map, hgA_map, hPA_map, hP]
    ext m
    have hm := congrArg (coeff m) hmap
    simp only [coeff_map, coeff_zero] at hm
    simpa [ιA] using hm
  have hPA_zero : PA = 0 := by
    rw [← sum_homogeneousComponent PA]
    refine Finset.sum_eq_zero fun k _ => ?_
    exact noetherian_case_homogeneous hliA (PA.homogeneousComponent_isHomogeneous k)
      (aeval_homogeneousComponent_eq_zero hd hfA_hom hgA_hom PA hPA_eval k)
  rw [← hPA_map, hPA_zero, map_zero]

end OMA.P_mo_321146

theorem OMA.solution : type_of% @OMA.S_mo_321146.main :=
  OMA.P_mo_321146.main_aux
