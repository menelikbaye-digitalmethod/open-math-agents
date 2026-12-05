import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1

/-! Independent complementary seed-pair bound. Parent: @eltociear #31262;
seed_divisibility: @ubuwaits #7448. Helpers are local to limit parallel proof tasks. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1.H2 := by
  intro c hc _ a S b u ha _ _ hS hbal p r hp hr hdiv hnot
  have hseed := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility
    (a := a) (c := c) (by omega) hc S hbal
  have hdiv : p * r ∣ c * ∏ q ∈ S, q :=
    hdiv.trans ((dvd_mul_right _ _).trans hseed)
  have mem {q : ℕ} (hq : q.Prime) (hd : q ∣ ∏ t ∈ S, t) : q ∈ S := by
    obtain ⟨t, ht, hqt⟩ := (hq.prime.dvd_finsetProd_iff (fun t : ℕ => t)).mp hd
    exact ((Nat.prime_dvd_prime_iff_eq hq (hS t ht).1).mp hqt) ▸ ht
  by_contra! hmin
  have hpc : c < p := lt_of_lt_of_le hmin (min_le_left _ _)
  have hrc : c < r := lt_of_lt_of_le hmin (min_le_right _ _)
  have hpcop : p.Coprime c := hp.coprime_iff_not_dvd.mpr fun hd =>
    hpc.not_ge (Nat.le_of_dvd hc.pos hd)
  have hrcop : r.Coprime c := hr.coprime_iff_not_dvd.mpr fun hd =>
    hrc.not_ge (Nat.le_of_dvd hc.pos hd)
  have hpS := mem hp
    (hpcop.dvd_of_dvd_mul_left ((dvd_mul_right p r).trans hdiv))
  have hrS := mem hr
    (hrcop.dvd_of_dvd_mul_left ((dvd_mul_left r p).trans hdiv))
  have he : p = r := by
    by_contra hne
    exact hnot ⟨hpS, hrS, hne⟩
  subst r
  have hd2 : p ^ 2 ∣ c * ∏ q ∈ S, q := by simpa only [pow_two] using hdiv
  have hsquare : Squarefree (∏ q ∈ S, q) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun q hq t ht hne => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes ((hS q hq).1) ((hS t ht).1)).mpr hne))
      (fun q hq => ((hS q hq).1).squarefree)
  exact (Nat.squarefree_iff_prime_squarefree.mp hsquare p hp)
    (by simpa only [pow_two] using (hpcop.pow_left 2).dvd_of_dvd_mul_left hd2)

