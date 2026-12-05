import OMAStatements.S_oeis_a335082
import Mathlib

namespace W191A

open Finset

lemma dvd_of_pp (D : ℕ) (hD : D ≠ 0) (x : ℤ)
    (h : ∀ r ∈ D.primeFactors, ((r ^ D.factorization r : ℕ) : ℤ) ∣ x) : (D : ℤ) ∣ x := by
  rw [Int.natCast_dvd]
  rcases Nat.eq_zero_or_pos x.natAbs with h0 | hpos
  · rw [h0]; exact dvd_zero _
  rw [← Nat.factorization_le_iff_dvd hD hpos.ne']
  intro r
  by_cases hr : r ∈ D.primeFactors
  · have hp := Nat.prime_of_mem_primeFactors hr
    have := h r hr
    rw [Int.natCast_dvd] at this
    exact (hp.pow_dvd_iff_le_factorization hpos.ne').mp this
  · have : D.factorization r = 0 := by
      rw [← Nat.support_factorization] at hr
      exact Finsupp.notMem_support_iff.mp hr
    rw [this]; exact Nat.zero_le _

lemma basis_eq (D : ℕ) (hD : D ≠ 0) (f : ℕ → ℕ)
    (hlt : ∀ p ∈ D.primeFactors, f p < D)
    (hc : ∀ p ∈ D.primeFactors, ∀ r ∈ D.primeFactors,
      f p ≡ (if r = p then 1 else 0) [MOD r ^ D.factorization r]) :
    OMA.S_oeis_a335082.basis D = D.primeFactors.image f := by
  ext e
  simp only [OMA.S_oeis_a335082.basis, mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨he, p, hp, hcong⟩
    refine ⟨p, hp, ?_⟩
    have hdvd : (D : ℤ) ∣ (f p : ℤ) - e := dvd_of_pp D hD _ (fun r hr => by
      have h1 := hcong r hr
      have h2 := hc p hp r hr
      exact Nat.modEq_iff_dvd.mp (h1.trans h2.symm))
    have h3 := hlt p hp
    have h4 := Int.eq_zero_of_abs_lt_dvd hdvd (by
      rw [abs_lt]; constructor <;> omega)
    omega
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hlt p hp, p, hp, hc p hp⟩

lemma basis_sum (D : ℕ) (hD : D ≠ 0) (f : ℕ → ℕ)
    (hlt : ∀ p ∈ D.primeFactors, f p < D)
    (hc : ∀ p ∈ D.primeFactors, ∀ r ∈ D.primeFactors,
      f p ≡ (if r = p then 1 else 0) [MOD r ^ D.factorization r]) :
    (∑ e ∈ OMA.S_oeis_a335082.basis D, e) = ∑ p ∈ D.primeFactors, f p := by
  rw [basis_eq D hD f hlt hc, sum_image]
  intro p hp p' hp' hpp
  by_contra hne
  have h1 := hc p hp p hp
  have h2 := hc p' hp' p hp
  rw [if_pos rfl] at h1
  rw [if_neg hne, ← hpp] at h2
  have h3 := h1.symm.trans h2
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpos : 0 < D.factorization p := by
    rw [← Nat.support_factorization] at hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have h5 : 2 ≤ p ^ D.factorization p :=
    le_trans hpr.two_le (Nat.le_self_pow hpos.ne' p)
  unfold Nat.ModEq at h3
  rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h3
  exact one_ne_zero h3

end W191A

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a335082.main := by
  intro n hn
  obtain ⟨m, hm2n, hm⟩ := Nat.exists_infinite_primes (2 * n + 1)
  set A := (Finset.range (n + 1)).filter Nat.Prime with hA
  have hAcard : A.card ≤ n + 1 := by
    calc A.card ≤ (Finset.range (n + 1)).card := Finset.card_filter_le _ _
      _ = n + 1 := Finset.card_range _
  have hinf : {p : ℕ | p.Prime ∧ m < p}.Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨b, hb⟩
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (b + m + 1)
    have := hb ⟨hp2, by omega⟩
    omega
  obtain ⟨T, hTsub, hTcard⟩ := hinf.exists_subset_card_eq (m - A.card)
  set S := A ∪ T with hS
  have hdisj : Disjoint A T := by
    rw [Finset.disjoint_left]
    intro a ha hT
    have h1 := (hTsub hT).2
    simp only [hA, Finset.mem_filter, Finset.mem_range] at ha
    omega
  have hScard : S.card = m := by
    rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega
  have hSprime : ∀ r ∈ S, r.Prime := by
    intro r hr
    rcases Finset.mem_union.mp hr with h | h
    · exact (Finset.mem_filter.mp h).2
    · exact (hTsub h).1
  have hSm : ∀ r ∈ S, r ≠ m := by
    intro r hr
    rcases Finset.mem_union.mp hr with h | h
    · simp only [hA, Finset.mem_filter, Finset.mem_range] at h; omega
    · have := (hTsub h).2; omega
  have hSsmall : ∀ p, p.Prime → p ≤ n → p ∈ S := by
    intro p hp hpn
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)
  have hm1 : 1 ≤ m - 1 := by omega
  set P : ℕ → ℕ := fun r => r ^ (m - 1) with hP
  set M := ∏ r ∈ S, P r with hM
  set Mr : ℕ → ℕ := fun r => ∏ x ∈ S.erase r, P x with hMr
  set c : ℕ → ℕ := fun r => (P r - 1) / m with hc
  have hPpos : ∀ r ∈ S, 0 < P r := fun r hr => pow_pos (hSprime r hr).pos _
  have hMpos : 0 < M := Finset.prod_pos hPpos
  have hMrpos : ∀ r ∈ S, 0 < Mr r := fun r _ =>
    Finset.prod_pos (fun x hx => hPpos x (Finset.mem_of_mem_erase hx))
  have hmc : ∀ r ∈ S, m * c r + 1 = P r := by
    intro r hr
    have hcop : Nat.Coprime r m := (Nat.coprime_primes (hSprime r hr) hm).mpr (hSm r hr)
    have h1 : r ^ Nat.totient m ≡ 1 [MOD m] := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hm] at h1
    have h2 : m ∣ r ^ (m - 1) - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (hSprime r hr).pos)).mp h1.symm
    have h3 := hPpos r hr
    simp only [hc, hP] at h3 ⊢
    rw [Nat.mul_div_cancel' h2]; omega
  have hPM : ∀ r ∈ S, P r * Mr r = M := fun r hr => Finset.mul_prod_erase S P hr
  have hPge : ∀ r ∈ S, m ≤ P r := by
    intro r hr
    have h1 : m - 1 < 2 ^ (m - 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (m - 1) ≤ r ^ (m - 1) := Nat.pow_le_pow_left (hSprime r hr).two_le _
    simp only [hP]; omega
  have hPdvdMr : ∀ p ∈ S, ∀ r ∈ S, r ≠ p → P r ∣ Mr p := by
    intro p hp r hr hne
    exact Finset.dvd_prod_of_mem P (Finset.mem_erase.mpr ⟨hne, hr⟩)
  set s := ∑ r ∈ S, c r * Mr r with hs
  set u := ∑ r ∈ S, Mr r with hu
  have hsu : m * s + u = m * M := by
    rw [hs, hu, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun r hr => show m * (c r * Mr r) + Mr r = M by
      rw [← hPM r hr, ← hmc r hr]; ring)]
    rw [Finset.sum_const, hScard, smul_eq_mul]
  have hsM : s ≤ M := by
    have : 0 < m := hm.pos
    by_contra h
    push Not at h
    nlinarith
  have h2nu : 2 * n * u ≤ m * M := by
    rw [hu, Finset.mul_sum]
    calc ∑ r ∈ S, 2 * n * Mr r ≤ ∑ r ∈ S, M := by
          apply Finset.sum_le_sum
          intro r hr
          rw [← hPM r hr]
          have := hPge r hr
          have := hMrpos r hr
          nlinarith
      _ = m * M := by rw [Finset.sum_const, hScard, smul_eq_mul]
  -- coprimality of s and M
  have hscop : Nat.Coprime s M := by
    apply Nat.Coprime.prod_right
    intro r hr
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd (hSprime r hr)]
    intro hdvd
    have hrP : r ∣ P r := dvd_pow_self r (by omega)
    have hsplit : s = c r * Mr r + ∑ x ∈ S.erase r, c x * Mr x := by
      rw [hs, Finset.add_sum_erase S (fun x => c x * Mr x) hr]
    have hrest : r ∣ ∑ x ∈ S.erase r, c x * Mr x := by
      apply Finset.dvd_sum
      intro x hx
      obtain ⟨hxr, hxS⟩ := Finset.mem_erase.mp hx
      exact Dvd.dvd.mul_left (hrP.trans (hPdvdMr x hxS r hr (Ne.symm hxr))) _
    have h1 : r ∣ c r * Mr r := by
      have := (Nat.dvd_add_right hrest).mp (by rw [add_comm, ← hsplit]; exact hdvd)
      exact this
    rcases (Nat.Prime.dvd_mul (hSprime r hr)).mp h1 with h | h
    · have h2 : r ∣ m * c r := Dvd.dvd.mul_left h m
      have h3 := hmc r hr
      have h4 : r ∣ m * c r + 1 := by rw [h3]; exact hrP
      have := (Nat.dvd_add_right h2).mp h4
      exact (hSprime r hr).one_lt.ne' (Nat.dvd_one.mp this)
    · rcases (Prime.dvd_finsetProd_iff (hSprime r hr).prime _).mp h with ⟨x, hx, hxd⟩
      obtain ⟨hxr, hxS⟩ := Finset.mem_erase.mp hx
      have := (Nat.prime_dvd_prime_iff_eq (hSprime r hr) (hSprime x hxS)).mp
        ((hSprime r hr).dvd_of_dvd_pow hxd)
      exact hxr this.symm
  -- Dirichlet
  have hg := Nat.gcd_eq_gcd_ab s M
  rw [hscop] at hg
  have hcopa : IsCoprime (Nat.gcdA s M) (M : ℤ) :=
    ⟨s, Nat.gcdB s M, by push_cast at hg; linarith⟩
  obtain ⟨q, hqgt, hqp, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_zmodEq (M + 2 * n) hMpos.ne' hcopa
  have hqs : (M : ℤ) ∣ (q : ℤ) * s - 1 := by
    have h1 := Int.ModEq.dvd hqmod
    have : (q : ℤ) * s - 1 = -((Nat.gcdA s M - q) * s) - Nat.gcdB s M * M := by
      push_cast at hg; linarith
    rw [this]
    exact dvd_sub (dvd_neg.mpr (Dvd.dvd.mul_right h1 _)) (dvd_mul_left _ _)
  have hqS : q ∉ S := by
    intro hq
    have h1 : P q ∣ M := Finset.dvd_prod_of_mem P hq
    have h2 := Nat.le_of_dvd hMpos h1
    have h3 : q ≤ P q := Nat.le_self_pow (by omega) q
    omega
  set N := q * M with hN
  have hN0 : N ≠ 0 := Nat.mul_ne_zero hqp.ne_zero hMpos.ne'
  have hfac : ∀ r, N.factorization r = (if r = q then 1 else 0) + (if r ∈ S then m - 1 else 0) := by
    intro r
    rw [hN, Nat.factorization_mul hqp.ne_zero hMpos.ne', Finsupp.add_apply, hqp.factorization,
      Finsupp.single_apply, hM, Nat.factorization_prod (fun x hx => (hPpos x hx).ne')]
    rw [Finsupp.finsetSum_apply]
    congr 1
    · by_cases h : r = q
      · simp [h]
      · simp [h, Ne.symm h]
    · rw [Finset.sum_congr rfl (fun x hx => by
        rw [show P x = x ^ (m - 1) from rfl, (hSprime x hx).factorization_pow, Finsupp.single_apply])]
      rw [Finset.sum_ite_eq']
  have hpf : ∀ r, r ∈ N.primeFactors ↔ r = q ∨ r ∈ S := by
    intro r
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac]
    by_cases h1 : r = q
    · subst h1; simp [hqS]
    · by_cases h2 : r ∈ S <;> simp [h1, h2] <;> omega
  have hpfeq : N.primeFactors = insert q S := by
    ext r; rw [hpf, Finset.mem_insert]
  -- the idempotents
  set f : ℕ → ℕ := fun r => if r = q then q * (M - s) + 1 else c r * (q * Mr r) with hf
  have hcong : ∀ p ∈ N.primeFactors, ∀ r ∈ N.primeFactors,
      f p ≡ (if r = p then 1 else 0) [MOD r ^ N.factorization r] := by
    intro p hp r hr
    rw [hpf] at hp hr
    rw [Nat.modEq_iff_dvd]
    rcases hp with hp | hp
    · subst p
      have hfq : f q = q * (M - s) + 1 := by simp [hf]
      rw [hfq]
      rcases hr with hr | hr
      · subst r
        rw [hfac]
        simp only [if_pos rfl, if_neg hqS, add_zero, pow_one]
        push_cast [Nat.cast_sub hsM]
        exact ⟨-((M : ℤ) - s), by ring⟩
      · have hrq : r ≠ q := fun h => hqS (h ▸ hr)
        rw [hfac]
        simp only [if_neg hrq, if_pos hr, zero_add]
        have h1 : ((r ^ (m - 1) : ℕ) : ℤ) ∣ (M : ℤ) := by
          exact_mod_cast Finset.dvd_prod_of_mem P hr
        have : ((0 : ℕ) : ℤ) - ((q * (M - s) + 1 : ℕ) : ℤ) = ((q : ℤ) * s - 1) - q * M := by
          push_cast [Nat.cast_sub hsM]; ring
        rw [this]
        exact dvd_sub (h1.trans hqs) (h1.trans (dvd_mul_left _ _))
    · have hpq : p ≠ q := fun h => hqS (h ▸ hp)
      have hfp : f p = c p * (q * Mr p) := by simp [hf, hpq]
      rw [hfp]
      rcases hr with hr | hr
      · subst r
        rw [hfac]
        simp only [eq_self_iff_true, if_true, if_neg hqS, if_neg (Ne.symm hpq), pow_one, add_zero, Nat.cast_zero, zero_sub, dvd_neg]
        exact_mod_cast Dvd.dvd.mul_left (dvd_mul_right q (Mr p)) _
      · have hrq : r ≠ q := fun h => hqS (h ▸ hr)
        rw [hfac]
        simp only [if_neg hrq, if_pos hr, zero_add]
        by_cases hrp : r = p
        · subst hrp
          rw [if_pos rfl]
          have h1 : ((r ^ (m - 1) : ℕ) : ℤ) ∣ (M : ℤ) := by
            exact_mod_cast Finset.dvd_prod_of_mem P hr
          have hsplit : s = c r * Mr r + ∑ x ∈ S.erase r, c x * Mr x := by
            rw [hs, Finset.add_sum_erase S (fun x => c x * Mr x) hr]
          have hrest : ((r ^ (m - 1) : ℕ) : ℤ) ∣ ((∑ x ∈ S.erase r, c x * Mr x : ℕ) : ℤ) := by
            apply Int.natCast_dvd_natCast.mpr
            apply Finset.dvd_sum
            intro x hx
            obtain ⟨hxr, hxS⟩ := Finset.mem_erase.mp hx
            exact Dvd.dvd.mul_left (hPdvdMr x hxS r hr (Ne.symm hxr)) _
          have : ((1 : ℕ) : ℤ) - ((c r * (q * Mr r) : ℕ) : ℤ) =
              (q : ℤ) * ((∑ x ∈ S.erase r, c x * Mr x : ℕ) : ℤ) - ((q : ℤ) * s - 1) := by
            rw [hsplit]; push_cast; ring
          rw [this]
          exact dvd_sub (Dvd.dvd.mul_left hrest _) (h1.trans hqs)
        · rw [if_neg hrp]
          simp only [Nat.cast_zero, zero_sub, dvd_neg]
          exact_mod_cast Dvd.dvd.mul_left (Dvd.dvd.mul_left (hPdvdMr p hp r hr hrp) _) _
  have hbound : ∀ p ∈ N.primeFactors, n * f p < N := by
    intro p hp
    rw [hpf] at hp
    rcases hp with hp | hp
    · subst hp
      have hfq : f p = p * (M - s) + 1 := by simp [hf]
      rw [hfq]
      obtain ⟨d, hd⟩ : ∃ d, d = M - s := ⟨_, rfl⟩
      rw [← hd]
      have hmd : m * d = u := by rw [hd]; have := hsu; rw [Nat.mul_sub]; omega
      have hm0 : 0 < m := hm.pos
      have h1 : m * (n * (p * d + 1)) < m * N := by
        rw [hN]
        have : m * (n * (p * d + 1)) = n * p * u + n * m := by rw [← hmd]; ring
        rw [this]
        have e1 : 2 * (n * p * u) ≤ p * (m * M) := by nlinarith
        have e2 : 2 * (n * m) < p * (m * M) := by
          have h5 : 2 * n < p := by omega
          have h6 : 2 * n * m < p * m := Nat.mul_lt_mul_of_pos_right h5 hm0
          have h7 : p * m ≤ p * m * M := Nat.le_mul_of_pos_right _ hMpos
          calc 2 * (n * m) = 2 * n * m := by ring
            _ < p * m * M := lt_of_lt_of_le h6 h7
            _ = p * (m * M) := by ring
        nlinarith
      exact Nat.lt_of_mul_lt_mul_left h1
    · have hpq : p ≠ q := fun h => hqS (h ▸ hp)
      have hfp : f p = c p * (q * Mr p) := by simp [hf, hpq]
      rw [hfp, hN, ← hPM p hp]
      have h1 := hmc p hp
      have h2 := hMrpos p hp
      have h3 : n * c p < P p := by nlinarith
      have h4 : 0 < q * Mr p := Nat.mul_pos hqp.pos h2
      calc n * (c p * (q * Mr p)) = (n * c p) * (q * Mr p) := by ring
        _ < P p * (q * Mr p) := Nat.mul_lt_mul_of_pos_right h3 h4
        _ = q * (P p * Mr p) := by ring
  have hsumf : ∑ p ∈ N.primeFactors, f p = N + 1 := by
    rw [hpfeq, Finset.sum_insert hqS]
    have hfq : f q = q * (M - s) + 1 := by simp [hf]
    rw [hfq]
    rw [Finset.sum_congr rfl (fun p hp => show f p = q * (c p * Mr p) by
      have hpq : p ≠ q := fun h => hqS (h ▸ hp)
      simp only [hf, if_neg hpq]; ring)]
    rw [← Finset.mul_sum, ← hs, hN]
    have : q * (M - s) + q * s = q * M := by rw [← Nat.mul_add, Nat.sub_add_cancel hsM]
    omega
  refine ⟨N, Nat.pos_of_ne_zero hN0, ?_⟩
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hk0 : k ≠ 0 := by omega
  have hkS : ∀ r, k.factorization r ≠ 0 → r ∈ S ∧ k.factorization r < m - 1 := by
    intro r hr
    have hrpf : r ∈ k.primeFactors := by
      rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hr
    have hrp := Nat.prime_of_mem_primeFactors hrpf
    have hrk := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hrpf)
    have := Nat.factorization_lt r hk0
    exact ⟨hSsmall r hrp (by omega), by omega⟩
  have hkdvd : k ∣ N := by
    rw [← Nat.factorization_le_iff_dvd hk0 hN0]
    intro r
    by_cases h : k.factorization r = 0
    · rw [h]; exact Nat.zero_le _
    · obtain ⟨h1, h2⟩ := hkS r h
      rw [hfac r, if_pos h1]; omega
  have hDfac : ∀ r, (N / k).factorization r = N.factorization r - k.factorization r := by
    intro r; rw [Nat.factorization_div hkdvd]; rfl
  have hD0 : N / k ≠ 0 := by
    intro h; rw [Nat.div_eq_zero_iff] at h; have := Nat.le_of_dvd (by omega) hkdvd; omega
  have hDpf : (N / k).primeFactors = N.primeFactors := by
    ext r
    rw [← Nat.support_factorization, ← Nat.support_factorization, Finsupp.mem_support_iff,
      Finsupp.mem_support_iff, hDfac]
    by_cases h : k.factorization r = 0
    · rw [h, Nat.sub_zero]
    · obtain ⟨h1, h2⟩ := hkS r h
      rw [hfac r, if_pos h1]; omega
  have hkN : k * (N / k) = N := Nat.mul_div_cancel' hkdvd
  have hlt : ∀ p ∈ (N / k).primeFactors, f p < N / k := by
    intro p hp
    rw [hDpf] at hp
    have h1 := hbound p hp
    have h2 : k * f p < k * (N / k) := by
      rw [hkN]; exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hk.2) h1
    exact Nat.lt_of_mul_lt_mul_left h2
  have hcD : ∀ p ∈ (N / k).primeFactors, ∀ r ∈ (N / k).primeFactors,
      f p ≡ (if r = p then 1 else 0) [MOD r ^ (N / k).factorization r] := by
    intro p hp r hr
    rw [hDpf] at hp hr
    apply Nat.ModEq.of_dvd _ (hcong p hp r hr)
    apply pow_dvd_pow
    rw [hDfac]; exact Nat.sub_le _ _
  have hbN : OMA.S_oeis_a335082.basis N = N.primeFactors.image f := by
    refine W191A.basis_eq N hN0 f (fun p hp => ?_) hcong
    have h1 := hbound p hp
    have h2 : 1 * f p ≤ n * f p := Nat.mul_le_mul_right _ hn
    omega
  refine ⟨hkdvd, ?_, ?_, ?_⟩
  · rw [hDpf, hpfeq, Finset.card_insert_of_notMem hqS, hScard]; omega
  · rw [W191A.basis_eq (N / k) hD0 f hlt hcD, hbN, hDpf]
  · rw [W191A.basis_sum (N / k) hD0 f hlt hcD, hDpf, hsumf, hkN]
