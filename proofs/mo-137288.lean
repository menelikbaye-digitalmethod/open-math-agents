import OMAStatements.S_mo_137288

namespace OMA.P_mo_137288

open MvPolynomial OMA.S_mo_137288

/-- Every monomial in `p.support` has total degree at least `n`. -/
private def HasOrderGe {R σ : Type} [CommRing R] (n : ℕ) (p : MvPolynomial σ R) : Prop :=
  ∀ d ∈ p.support, n ≤ d.degree

private lemma hasOrderGe_iff {R σ : Type} [CommRing R] (n : ℕ) (p : MvPolynomial σ R) :
    HasOrderGe n p ↔ ∀ k : ℕ, k < n → homogeneousComponent k p = 0 := by
  constructor
  · intro hp k hk
    apply homogeneousComponent_eq_zero'
    intro d hd
    have hle := hp d hd
    omega
  · intro h d hd
    by_contra hlt
    push Not at hlt
    have h0 := h d.degree hlt
    have hc : coeff d (homogeneousComponent d.degree p) = 0 := by rw [h0, coeff_zero]
    rw [coeff_homogeneousComponent, if_pos rfl] at hc
    exact (mem_support_iff.1 hd) hc

private lemma HasOrderGe.zero {R σ : Type} [CommRing R] (n : ℕ) :
    HasOrderGe n (0 : MvPolynomial σ R) := by
  intro d hd; simp at hd

private lemma HasOrderGe.mono {R σ : Type} [CommRing R] {m n : ℕ} {p : MvPolynomial σ R}
    (hmn : m ≤ n) (hp : HasOrderGe n p) : HasOrderGe m p :=
  fun d hd => le_trans hmn (hp d hd)

private lemma HasOrderGe.add {R σ : Type} [CommRing R] {n : ℕ} {p q : MvPolynomial σ R}
    (hp : HasOrderGe n p) (hq : HasOrderGe n q) : HasOrderGe n (p + q) := by
  classical
  intro d hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact hp d h
  · exact hq d h

private lemma HasOrderGe.neg {R σ : Type} [CommRing R] {n : ℕ} {p : MvPolynomial σ R}
    (hp : HasOrderGe n p) : HasOrderGe n (-p) := by
  intro d hd
  apply hp d
  rwa [mem_support_iff, coeff_neg, neg_ne_zero, ← mem_support_iff] at hd

private lemma HasOrderGe.sub {R σ : Type} [CommRing R] {n : ℕ} {p q : MvPolynomial σ R}
    (hp : HasOrderGe n p) (hq : HasOrderGe n q) : HasOrderGe n (p - q) := by
  rw [sub_eq_add_neg]; exact hp.add hq.neg

private lemma HasOrderGe.sum {R σ ι : Type} [CommRing R] {n : ℕ} (s : Finset ι)
    (g : ι → MvPolynomial σ R) (hg : ∀ i ∈ s, HasOrderGe n (g i)) :
    HasOrderGe n (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasOrderGe.zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)))

private lemma HasOrderGe.C_mul {R σ : Type} [CommRing R] {n : ℕ} (r : R) {p : MvPolynomial σ R}
    (hp : HasOrderGe n p) : HasOrderGe n (C r * p) := by
  intro d hd
  apply hp d
  rw [mem_support_iff, coeff_C_mul] at hd
  rw [mem_support_iff]
  intro h0
  rw [h0, mul_zero] at hd
  exact hd rfl

private lemma HasOrderGe.mul {R σ : Type} [CommRing R] {m n : ℕ} {p q : MvPolynomial σ R}
    (hp : HasOrderGe m p) (hq : HasOrderGe n q) : HasOrderGe (m + n) (p * q) := by
  classical
  intro d hd
  rw [mem_support_iff, coeff_mul] at hd
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hsum : a + b = d := by simpa using hab
  have ha : a ∈ p.support := by
    rw [mem_support_iff]; intro h0; rw [h0, zero_mul] at hne; exact hne rfl
  have hb : b ∈ q.support := by
    rw [mem_support_iff]; intro h0; rw [h0, mul_zero] at hne; exact hne rfl
  rw [← hsum, map_add]
  exact Nat.add_le_add (hp a ha) (hq b hb)

private lemma HasOrderGe.pow {R σ : Type} [CommRing R] {m : ℕ} {p : MvPolynomial σ R}
    (hp : HasOrderGe m p) (k : ℕ) : HasOrderGe (m * k) (p ^ k) := by
  induction k with
  | zero =>
    intro d hd; simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul hp

private lemma HasOrderGe.prod {R σ ι : Type} [CommRing R] (s : Finset ι) (m : ι → ℕ)
    (g : ι → MvPolynomial σ R) (hg : ∀ i ∈ s, HasOrderGe (m i) (g i)) :
    HasOrderGe (∑ i ∈ s, m i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro d _; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)))

private lemma HasOrderGe.homogeneousComponent_eq_zero {R σ : Type} [CommRing R] {m n : ℕ}
    {p : MvPolynomial σ R} (hmn : m < n) (hp : HasOrderGe n p) :
    homogeneousComponent m p = 0 :=
  (hasOrderGe_iff n p).1 hp m hmn

private lemma hasOrderGe_X {R σ : Type} [CommRing R] (i : σ) :
    HasOrderGe 1 (X i : MvPolynomial σ R) := by
  intro d hd
  have h : (X i : MvPolynomial σ R).IsHomogeneous 1 := isHomogeneous_X R i
  have hdeg : d.degree = 1 := by
    by_contra hne
    exact (mem_support_iff.1 hd) (h.coeff_eq_zero hne)
  omega

private lemma hasOrderGe_homogeneousComponent {R σ : Type} [CommRing R] (n : ℕ)
    (p : MvPolynomial σ R) : HasOrderGe n (homogeneousComponent n p) := by
  intro d hd
  rw [support_homogeneousComponent, Finset.mem_filter] at hd
  exact hd.2.ge

private lemma hasOrderGe_two_sub_homogeneousComponent_one {R σ : Type} [CommRing R]
    {p : MvPolynomial σ R} (hp : HasOrderGe 1 p) :
    HasOrderGe 2 (p - homogeneousComponent 1 p) := by
  intro d hd
  have h1 : 1 ≤ d.degree :=
    (hp.sub (hasOrderGe_homogeneousComponent 1 p)) d hd
  have hne : d.degree ≠ 1 := by
    intro hdeg
    have hc : coeff d (p - homogeneousComponent 1 p) = 0 := by
      rw [coeff_sub, coeff_homogeneousComponent, if_pos hdeg, sub_self]
    exact (mem_support_iff.1 hd) hc
  omega

private lemma hasOrderGe_aeval {R σ τ : Type} [CommRing R] {n : ℕ} {P : MvPolynomial σ R}
    (hP : HasOrderGe n P) {A : σ → MvPolynomial τ R} (hA : ∀ i, HasOrderGe 1 (A i)) :
    HasOrderGe n (aeval A P) := by
  rw [P.as_sum, map_sum]
  refine HasOrderGe.sum _ _ fun d hd => ?_
  rw [aeval_monomial, algebraMap_eq]
  have hprod : HasOrderGe d.degree (d.prod fun i k => A i ^ k) := by
    unfold Finsupp.prod
    have hdeg : d.degree = ∑ i ∈ d.support, 1 * d i := by
      simp [Finsupp.degree_apply]
    rw [hdeg]
    exact HasOrderGe.prod _ _ _ fun i _ => (hA i).pow (d i)
  exact (hprod.C_mul (coeff d P)).mono (hP d hd)

private lemma hasOrderGe_pow_sub_pow {R σ : Type} [CommRing R] {k n : ℕ}
    {U E : MvPolynomial σ R} (hU : HasOrderGe 1 U) (hE : HasOrderGe n E) (hn : 1 ≤ n) :
    HasOrderGe (k + n) ((U + E) ^ (k + 1) - U ^ (k + 1)) := by
  induction k with
  | zero =>
    simpa using hE
  | succ k ih =>
    have hrew : (U + E) ^ (k + 2) - U ^ (k + 2) =
        (U + E) * ((U + E) ^ (k + 1) - U ^ (k + 1)) + E * U ^ (k + 1) := by ring
    rw [hrew]
    have h1 : HasOrderGe (1 + (k + n)) ((U + E) * ((U + E) ^ (k + 1) - U ^ (k + 1))) :=
      (hU.add (hE.mono hn)).mul ih
    have h2 : HasOrderGe (n + 1 * (k + 1)) (E * U ^ (k + 1)) :=
      hE.mul (hU.pow (k + 1))
    exact (h1.mono (by omega)).add (h2.mono (by omega))

private lemma hasOrderGe_pow_sub_pow_two {R σ : Type} [CommRing R] {k : ℕ}
    {L E : MvPolynomial σ R} (hL : HasOrderGe 1 L) (hE : HasOrderGe 2 E) :
    HasOrderGe (k + 1) ((L + E) ^ k - L ^ k) := by
  cases k with
  | zero => simpa using HasOrderGe.zero 1
  | succ m => exact (hasOrderGe_pow_sub_pow hL hE (by omega)).mono (by omega)

private lemma hasOrderGe_prod_sub_prod {R σ ι : Type} [CommRing R] (s : Finset ι)
    (d : ι → ℕ) (L E : ι → MvPolynomial σ R)
    (hL : ∀ i, HasOrderGe 1 (L i)) (hE : ∀ i, HasOrderGe 2 (E i)) :
    HasOrderGe ((∑ i ∈ s, d i) + 1)
      ((∏ i ∈ s, (L i + E i) ^ d i) - ∏ i ∈ s, (L i) ^ d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasOrderGe.zero 1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have hrew : (L a + E a) ^ d a * (∏ i ∈ s, (L i + E i) ^ d i) -
          (L a) ^ d a * (∏ i ∈ s, (L i) ^ d i) =
        ((L a + E a) ^ d a - (L a) ^ d a) * (∏ i ∈ s, (L i + E i) ^ d i) +
          (L a) ^ d a * ((∏ i ∈ s, (L i + E i) ^ d i) - ∏ i ∈ s, (L i) ^ d i) := by ring
    rw [hrew]
    have h1 : HasOrderGe ((d a + 1) + ∑ i ∈ s, 1 * d i)
        (((L a + E a) ^ d a - (L a) ^ d a) * (∏ i ∈ s, (L i + E i) ^ d i)) :=
      (hasOrderGe_pow_sub_pow_two (hL a) (hE a)).mul
        (HasOrderGe.prod _ _ _ fun i _ => ((hL i).add ((hE i).mono (by omega))).pow (d i))
    have h2 : HasOrderGe (1 * d a + ((∑ i ∈ s, d i) + 1))
        ((L a) ^ d a * ((∏ i ∈ s, (L i + E i) ^ d i) - ∏ i ∈ s, (L i) ^ d i)) :=
      ((hL a).pow (d a)).mul ih
    have hsum1 : ∑ i ∈ s, 1 * d i = ∑ i ∈ s, d i := by simp
    rw [hsum1] at h1
    exact (h1.mono (by omega)).add (h2.mono (by omega))

/-- Degree-`n` truncation lemma (1a): if `P` has order `≥ n` and each `A i` has order `≥ 1` with
linear part `L i = homogeneousComponent 1 (A i)`, then
`homogeneousComponent n (aeval A P) = aeval L (homogeneousComponent n P)`. -/
private lemma homogeneousComponent_aeval_of_hasOrderGe {R σ τ : Type} [CommRing R] {n : ℕ}
    {P : MvPolynomial σ R} (hP : HasOrderGe n P)
    {A : σ → MvPolynomial τ R} (hA : ∀ i, HasOrderGe 1 (A i)) :
    homogeneousComponent n (aeval A P) =
      aeval (fun i => homogeneousComponent 1 (A i)) (homogeneousComponent n P) := by
  let L : σ → MvPolynomial τ R := fun i => homogeneousComponent 1 (A i)
  let E : σ → MvPolynomial τ R := fun i => A i - L i
  have hL : ∀ i, HasOrderGe 1 (L i) := fun i => hasOrderGe_homogeneousComponent 1 (A i)
  have hE : ∀ i, HasOrderGe 2 (E i) := fun i => hasOrderGe_two_sub_homogeneousComponent_one (hA i)
  have hAE : ∀ i, A i = L i + E i := fun i => by simp [E]
  rw [P.as_sum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdn : n ≤ d.degree := hP d hd
  have hmon_hom : (monomial d (coeff d P)).IsHomogeneous d.degree :=
    isHomogeneous_monomial (coeff d P) rfl
  rcases eq_or_lt_of_le hdn with hdeq | hdlt
  · rw [homogeneousComponent_of_mem hmon_hom, if_pos hdeq]
    have hL_hom : (aeval L (monomial d (coeff d P))).IsHomogeneous n := by
      have h := hmon_hom.aeval L (fun i => homogeneousComponent_isHomogeneous 1 (A i))
      rwa [one_mul, ← hdeq] at h
    have hdiff : HasOrderGe (n + 1)
        (aeval A (monomial d (coeff d P)) - aeval L (monomial d (coeff d P))) := by
      rw [aeval_monomial, aeval_monomial, algebraMap_eq, ← mul_sub]
      unfold Finsupp.prod
      have hprod_eq : (∏ i ∈ d.support, A i ^ d i) = ∏ i ∈ d.support, (L i + E i) ^ d i :=
        Finset.prod_congr rfl fun i _ => by rw [hAE i]
      rw [hprod_eq]
      have hord := hasOrderGe_prod_sub_prod d.support (fun i => d i) L E hL hE
      have hsum_deg : ∑ i ∈ d.support, d i = n := by
        simpa [Finsupp.degree_apply] using hdeq.symm
      rw [hsum_deg] at hord
      exact hord.C_mul (coeff d P)
    have h0 : homogeneousComponent n
        (aeval A (monomial d (coeff d P)) - aeval L (monomial d (coeff d P))) = 0 :=
      hdiff.homogeneousComponent_eq_zero (Nat.lt_succ_self n)
    rw [map_sub, sub_eq_zero] at h0
    rw [h0, homogeneousComponent_eq_self hL_hom]
  · rw [homogeneousComponent_of_mem hmon_hom, if_neg (ne_of_lt hdlt), map_zero]
    have hord : HasOrderGe d.degree (aeval A (monomial d (coeff d P))) := by
      classical
      refine hasOrderGe_aeval ?_ hA
      intro d' hd'
      have : d' = d := by
        rw [mem_support_iff, coeff_monomial] at hd'
        by_contra hne
        exact hd' (if_neg (Ne.symm hne))
      rw [this]
    exact hord.homogeneousComponent_eq_zero hdlt

private lemma hasOrderGe_two_sub_linear {R : Type} [CommRing R] {f : MvPolynomial (Fin 2) R}
    (hf0 : homogeneousComponent 0 f = 0) (hf1 : homogeneousComponent 1 f = X 0 + X 1) :
    HasOrderGe 2 (f - (X 0 + X 1)) := by
  have hf_ord : HasOrderGe 1 f := by
    rw [hasOrderGe_iff]
    intro k hk
    have hk0 : k = 0 := by omega
    rwa [hk0]
  have h := hasOrderGe_two_sub_homogeneousComponent_one hf_ord
  rwa [hf1] at h

/-- Degree-`n` perturbation lemma (1b, left slot):
`homogeneousComponent n (subst2 f (U + E) V - subst2 f U V) = homogeneousComponent n E`. -/
private lemma homogeneousComponent_subst2_add_left {R σ : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    {f : MvPolynomial (Fin 2) R}
    (hf0 : homogeneousComponent 0 f = 0) (hf1 : homogeneousComponent 1 f = X 0 + X 1)
    {U V E : MvPolynomial σ R}
    (hU : HasOrderGe 1 U) (hV : HasOrderGe 1 V) (hE : HasOrderGe n E) :
    homogeneousComponent n (subst2 f (U + E) V - subst2 f U V) = homogeneousComponent n E := by
  let fhi : MvPolynomial (Fin 2) R := f - (X 0 + X 1)
  have hfhi : HasOrderGe 2 fhi := hasOrderGe_two_sub_linear hf0 hf1
  have hdecomp : subst2 f (U + E) V - subst2 f U V =
      E + (subst2 fhi (U + E) V - subst2 fhi U V) := by
    have hf_eq : f = (X 0 + X 1) + fhi := by simp [fhi]
    conv_lhs => rw [hf_eq]
    simp [subst2, map_add]
    ring
  rw [hdecomp, map_add]
  suffices hzero : homogeneousComponent n (subst2 fhi (U + E) V - subst2 fhi U V) = 0 by
    rw [hzero, add_zero]
  have hord : HasOrderGe (n + 1) (subst2 fhi (U + E) V - subst2 fhi U V) := by
    unfold subst2
    rw [fhi.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine HasOrderGe.sum _ _ fun d hd => ?_
    have hd2 : 2 ≤ d 0 + d 1 := by
      have hdeg := hfhi d hd
      have hsum : d.degree = d 0 + d 1 := by
        rw [Finsupp.degree_apply]
        simpa [Finsupp.sum, Fin.sum_univ_two] using
          Finsupp.sum_fintype d (fun _ x => x) (fun _ => rfl)
      omega
    have heval : ∀ (A B : MvPolynomial σ R),
        aeval ![A, B] (monomial d (coeff d fhi)) = C (coeff d fhi) * (A ^ d 0 * B ^ d 1) := by
      intro A B
      rw [aeval_monomial, algebraMap_eq]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp
    rw [heval, heval, ← mul_sub, ← sub_mul]
    cases h0 : d 0 with
    | zero =>
      simp [HasOrderGe.zero]
    | succ k =>
      have h1 : HasOrderGe (k + n) ((U + E) ^ (k + 1) - U ^ (k + 1)) :=
        hasOrderGe_pow_sub_pow hU hE hn
      have h2 : HasOrderGe (1 * d 1) (V ^ d 1) := hV.pow (d 1)
      have h3 : HasOrderGe ((k + n) + 1 * d 1) (((U + E) ^ (k + 1) - U ^ (k + 1)) * V ^ d 1) :=
        h1.mul h2
      exact (h3.C_mul (coeff d fhi)).mono (by omega)
  exact hord.homogeneousComponent_eq_zero (Nat.lt_succ_self n)

/-- Degree-`n` perturbation lemma (1b, right slot):
`homogeneousComponent n (subst2 f U (V + E) - subst2 f U V) = homogeneousComponent n E`. -/
private lemma homogeneousComponent_subst2_add_right {R σ : Type} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    {f : MvPolynomial (Fin 2) R}
    (hf0 : homogeneousComponent 0 f = 0) (hf1 : homogeneousComponent 1 f = X 0 + X 1)
    {U V E : MvPolynomial σ R}
    (hU : HasOrderGe 1 U) (hV : HasOrderGe 1 V) (hE : HasOrderGe n E) :
    homogeneousComponent n (subst2 f U (V + E) - subst2 f U V) = homogeneousComponent n E := by
  let fhi : MvPolynomial (Fin 2) R := f - (X 0 + X 1)
  have hfhi : HasOrderGe 2 fhi := hasOrderGe_two_sub_linear hf0 hf1
  have hdecomp : subst2 f U (V + E) - subst2 f U V =
      E + (subst2 fhi U (V + E) - subst2 fhi U V) := by
    have hf_eq : f = (X 0 + X 1) + fhi := by simp [fhi]
    conv_lhs => rw [hf_eq]
    simp [subst2, map_add]
    ring
  rw [hdecomp, map_add]
  suffices hzero : homogeneousComponent n (subst2 fhi U (V + E) - subst2 fhi U V) = 0 by
    rw [hzero, add_zero]
  have hord : HasOrderGe (n + 1) (subst2 fhi U (V + E) - subst2 fhi U V) := by
    unfold subst2
    rw [fhi.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine HasOrderGe.sum _ _ fun d hd => ?_
    have hd2 : 2 ≤ d 0 + d 1 := by
      have hdeg := hfhi d hd
      have hsum : d.degree = d 0 + d 1 := by
        rw [Finsupp.degree_apply]
        simpa [Finsupp.sum, Fin.sum_univ_two] using
          Finsupp.sum_fintype d (fun _ x => x) (fun _ => rfl)
      omega
    have heval : ∀ (A B : MvPolynomial σ R),
        aeval ![A, B] (monomial d (coeff d fhi)) = C (coeff d fhi) * (A ^ d 0 * B ^ d 1) := by
      intro A B
      rw [aeval_monomial, algebraMap_eq]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
      simp
    rw [heval, heval, ← mul_sub, ← mul_sub]
    cases h1 : d 1 with
    | zero =>
      simp [HasOrderGe.zero]
    | succ k =>
      have ha : HasOrderGe (1 * d 0) (U ^ d 0) := hU.pow (d 0)
      have hb : HasOrderGe (k + n) ((V + E) ^ (k + 1) - V ^ (k + 1)) :=
        hasOrderGe_pow_sub_pow hV hE hn
      have hc : HasOrderGe (1 * d 0 + (k + n)) (U ^ d 0 * ((V + E) ^ (k + 1) - V ^ (k + 1))) :=
        ha.mul hb
      exact (hc.C_mul (coeff d fhi)).mono (by omega)
  exact hord.homogeneousComponent_eq_zero (Nat.lt_succ_self n)

private lemma aeval_subst2 {R σ τ : Type} [CommRing R] (f : MvPolynomial (Fin 2) R)
    (u v : MvPolynomial σ R) (g : σ → MvPolynomial τ R) :
    aeval g (subst2 f u v) = subst2 f (aeval g u) (aeval g v) := by
  unfold subst2
  rw [← AlgHom.comp_apply]
  congr 1
  ext i
  fin_cases i <;> simp

private lemma aeval_assocDefect {R σ : Type} [CommRing R] (f : MvPolynomial (Fin 2) R)
    (a b c : MvPolynomial σ R) :
    aeval ![a, b, c] (assocDefect f) =
      subst2 f (subst2 f a b) c - subst2 f a (subst2 f b c) := by
  unfold assocDefect
  rw [map_sub, aeval_subst2, aeval_subst2, aeval_subst2, aeval_subst2]
  simp

private lemma homogeneousComponent_one_subst2 {R σ : Type} [CommRing R]
    {f : MvPolynomial (Fin 2) R}
    (hf0 : homogeneousComponent 0 f = 0) (hf1 : homogeneousComponent 1 f = X 0 + X 1)
    {u v : MvPolynomial σ R} (hu : HasOrderGe 1 u) (hv : HasOrderGe 1 v) :
    homogeneousComponent 1 (subst2 f u v) =
      homogeneousComponent 1 u + homogeneousComponent 1 v := by
  have hf_ord : HasOrderGe 1 f := by
    rw [hasOrderGe_iff]
    intro k hk
    have hk0 : k = 0 := by omega
    rwa [hk0]
  have h := homogeneousComponent_aeval_of_hasOrderGe hf_ord (A := ![u, v]) (fun i => by
    fin_cases i
    · exact hu
    · exact hv)
  rw [hf1] at h
  simpa [subst2, map_add] using h

private lemma hasOrderGe_one_subst2 {R σ : Type} [CommRing R]
    {f : MvPolynomial (Fin 2) R} (hf0 : homogeneousComponent 0 f = 0)
    {u v : MvPolynomial σ R} (hu : HasOrderGe 1 u) (hv : HasOrderGe 1 v) :
    HasOrderGe 1 (subst2 f u v) := by
  have hf_ord : HasOrderGe 1 f := by
    rw [hasOrderGe_iff]
    intro k hk
    have hk0 : k = 0 := by omega
    rwa [hk0]
  exact hasOrderGe_aeval hf_ord (fun i => by fin_cases i <;> assumption)

end OMA.P_mo_137288

open MvPolynomial OMA.S_mo_137288 OMA.P_mo_137288

theorem OMA.solution : type_of% @OMA.S_mo_137288.main := by
  intro R _ n f hf0 hf1 hD
  -- Handle `n = 0`: `assocDefect f` has order ≥ 1, so `lazardGamma 0 f = 0`.
  cases n with
  | zero =>
    have hD1 : HasOrderGe 1 (assocDefect f) := by
      unfold assocDefect
      have hx := hasOrderGe_X (R := R) (0 : Fin 3)
      have hy := hasOrderGe_X (R := R) (1 : Fin 3)
      have hz := hasOrderGe_X (R := R) (2 : Fin 3)
      exact (hasOrderGe_one_subst2 hf0 (hasOrderGe_one_subst2 hf0 hx hy) hz).sub
        (hasOrderGe_one_subst2 hf0 hx (hasOrderGe_one_subst2 hf0 hy hz))
    have hG0 : lazardGamma 0 f = 0 := hD1.homogeneousComponent_eq_zero (by omega)
    simp [coboundary, hG0]
  | succ m =>
    set n : ℕ := m + 1
    have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le m)
    have hD_ord : HasOrderGe n (assocDefect f) := (hasOrderGe_iff n (assocDefect f)).2 hD
    -- Variables `x, y, z, w` in `MvPolynomial (Fin 4) R`.
    let x : MvPolynomial (Fin 4) R := X 0
    let y : MvPolynomial (Fin 4) R := X 1
    let z : MvPolynomial (Fin 4) R := X 2
    let w : MvPolynomial (Fin 4) R := X 3
    have hx : HasOrderGe 1 x := hasOrderGe_X 0
    have hy : HasOrderGe 1 y := hasOrderGe_X 1
    have hz : HasOrderGe 1 z := hasOrderGe_X 2
    have hw : HasOrderGe 1 w := hasOrderGe_X 3
    have hx1 : homogeneousComponent 1 x = x := homogeneousComponent_eq_self (isHomogeneous_X R 0)
    have hy1 : homogeneousComponent 1 y = y := homogeneousComponent_eq_self (isHomogeneous_X R 1)
    have hz1 : homogeneousComponent 1 z = z := homogeneousComponent_eq_self (isHomogeneous_X R 2)
    have hw1 : homogeneousComponent 1 w = w := homogeneousComponent_eq_self (isHomogeneous_X R 3)
    have hfxy : HasOrderGe 1 (subst2 f x y) := hasOrderGe_one_subst2 hf0 hx hy
    have hfyz : HasOrderGe 1 (subst2 f y z) := hasOrderGe_one_subst2 hf0 hy hz
    have hfzw : HasOrderGe 1 (subst2 f z w) := hasOrderGe_one_subst2 hf0 hz hw
    have hfxy1 : homogeneousComponent 1 (subst2 f x y) = x + y := by
      rw [homogeneousComponent_one_subst2 hf0 hf1 hx hy, hx1, hy1]
    have hfyz1 : homogeneousComponent 1 (subst2 f y z) = y + z := by
      rw [homogeneousComponent_one_subst2 hf0 hf1 hy hz, hy1, hz1]
    have hfzw1 : homogeneousComponent 1 (subst2 f z w) = z + w := by
      rw [homogeneousComponent_one_subst2 hf0 hf1 hz hw, hz1, hw1]
    -- Mac Lane pentagon identity in `MvPolynomial (Fin 4) R`.
    have hpent :
        aeval ![subst2 f x y, z, w] (assocDefect f) +
          aeval ![x, y, subst2 f z w] (assocDefect f) =
        (subst2 f (subst2 f (subst2 f x y) z) w - subst2 f (subst2 f x (subst2 f y z)) w) +
          aeval ![x, subst2 f y z, w] (assocDefect f) +
          (subst2 f x (subst2 f (subst2 f y z) w) - subst2 f x (subst2 f y (subst2 f z w))) := by
      rw [aeval_assocDefect, aeval_assocDefect, aeval_assocDefect]
      ring
    -- Apply `homogeneousComponent n` to both sides of the pentagon identity.
    have hpent_n := congrArg (homogeneousComponent n) hpent
    simp only [map_add] at hpent_n
    -- Compute each of the 5 degree-`n` homogeneous components.
    have hT1 : homogeneousComponent n (aeval ![subst2 f x y, z, w] (assocDefect f)) =
        aeval ![x + y, z, w] (lazardGamma n f) := by
      rw [homogeneousComponent_aeval_of_hasOrderGe hD_ord (fun i => by fin_cases i <;> assumption)]
      congr 1; ext i; fin_cases i <;> simp [hfxy1, hz1, hw1]
    have hT2 : homogeneousComponent n (aeval ![x, y, subst2 f z w] (assocDefect f)) =
        aeval ![x, y, z + w] (lazardGamma n f) := by
      rw [homogeneousComponent_aeval_of_hasOrderGe hD_ord (fun i => by fin_cases i <;> assumption)]
      congr 1; ext i; fin_cases i <;> simp [hx1, hy1, hfzw1]
    have hT3 : homogeneousComponent n (aeval ![x, subst2 f y z, w] (assocDefect f)) =
        aeval ![x, y + z, w] (lazardGamma n f) := by
      rw [homogeneousComponent_aeval_of_hasOrderGe hD_ord (fun i => by fin_cases i <;> assumption)]
      congr 1; ext i; fin_cases i <;> simp [hx1, hfyz1, hw1]
    have hT4 : homogeneousComponent n
        (subst2 f (subst2 f (subst2 f x y) z) w - subst2 f (subst2 f x (subst2 f y z)) w) =
        aeval ![x, y, z] (lazardGamma n f) := by
      let U : MvPolynomial (Fin 4) R := subst2 f x (subst2 f y z)
      let E : MvPolynomial (Fin 4) R := aeval ![x, y, z] (assocDefect f)
      have hUE : subst2 f (subst2 f x y) z = U + E := by
        simp [U, E, aeval_assocDefect]
      have hU_ord : HasOrderGe 1 U := hasOrderGe_one_subst2 hf0 hx hfyz
      have hE_ord : HasOrderGe n E :=
        hasOrderGe_aeval hD_ord (fun i => by fin_cases i <;> assumption)
      rw [hUE, homogeneousComponent_subst2_add_left hn hf0 hf1 hU_ord hw hE_ord]
      rw [homogeneousComponent_aeval_of_hasOrderGe hD_ord (fun i => by fin_cases i <;> assumption)]
      congr 1; ext i; fin_cases i <;> simp [hx1, hy1, hz1]
    have hT5 : homogeneousComponent n
        (subst2 f x (subst2 f (subst2 f y z) w) - subst2 f x (subst2 f y (subst2 f z w))) =
        aeval ![y, z, w] (lazardGamma n f) := by
      let V : MvPolynomial (Fin 4) R := subst2 f y (subst2 f z w)
      let E : MvPolynomial (Fin 4) R := aeval ![y, z, w] (assocDefect f)
      have hVE : subst2 f (subst2 f y z) w = V + E := by
        simp [V, E, aeval_assocDefect]
      have hV_ord : HasOrderGe 1 V := hasOrderGe_one_subst2 hf0 hy hfzw
      have hE_ord : HasOrderGe n E :=
        hasOrderGe_aeval hD_ord (fun i => by fin_cases i <;> assumption)
      rw [hVE, homogeneousComponent_subst2_add_right hn hf0 hf1 hx hV_ord hE_ord]
      rw [homogeneousComponent_aeval_of_hasOrderGe hD_ord (fun i => by fin_cases i <;> assumption)]
      congr 1; ext i; fin_cases i <;> simp [hy1, hz1, hw1]
    rw [hT1, hT2, hT3, hT4, hT5] at hpent_n
    unfold coboundary
    linear_combination -hpent_n
