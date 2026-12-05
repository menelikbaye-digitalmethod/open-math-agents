import OMAStatements.S_oeis_a120737

open Finset Nat UniqueFactorizationMonoid

theorem OMA.solution : type_of% @OMA.S_oeis_a120737.main := by
  intro k hk hd
  let P := k.primeFactors
  let e (p : ℕ) := k.factorization p + 1
  let f (p : ℕ) := (e p).minFac
  have hcount : k.divisors.card = ∏ p ∈ P, e p := Nat.card_divisors hk.ne'
  have hprime p (hp : p ∈ P) : (f p).Prime := by
    have := (prime_of_mem_primeFactors hp).factorization_pos_of_dvd hk.ne' (dvd_of_mem_primeFactors hp)
    exact minFac_prime (by change k.factorization p + 1 ≠ 1; omega)
  have hmap p (hp : p ∈ P) : f p ∈ P := by
    have hdiv := (minFac_dvd (e p)).trans (dvd_prod_of_mem e hp)
    rw [← hcount] at hdiv
    exact mem_primeFactors.mpr ⟨hprime p hp, hdiv.trans (hd.trans radical_dvd_self), hk.ne'⟩
  -- A repeated prime among the selected factors would divide the radical twice.
  have hinj : Set.InjOn f P := by
    intro p hp q hq heq
    by_contra hne
    have hsub : ({p, q} : Finset ℕ) ⊆ P := insert_subset hp (singleton_subset_iff.mpr hq)
    have hpair := prod_dvd_prod_of_subset _ _ e hsub
    rw [prod_pair hne, ← hcount] at hpair
    have hsq : Squarefree (radical k) := squarefree_radical
    have hf : f p * f p ∣ e p * e q := mul_dvd_mul (minFac_dvd _) (heq ▸ minFac_dvd _)
    exact (hprime p hp).ne_one (Nat.isUnit_iff.mp (hsq _ (hf.trans (hpair.trans hd))))
  have himage : P.image f = P := eq_of_subset_of_card_le
    (image_subset_iff.mpr hmap) (Finset.card_image_of_injOn hinj).ge
  have hback : radical k ∣ k.divisors.card := by
    have hrad : radical k = ∏ p ∈ P, f p := by
      have displayed : (∏ q ∈ P.image f, q) = ∏ p ∈ P, f p := prod_image hinj
      rw [himage] at displayed
      exact Nat.radical_eq_prod_primeFactors.trans displayed
    rw [hrad, hcount]
    exact prod_dvd_prod_of_dvd _ _ fun p _ => minFac_dvd (e p)
  rw [Nat.dvd_antisymm hd hback]
  exact Nat.div_self (Nat.radical_pos k)
