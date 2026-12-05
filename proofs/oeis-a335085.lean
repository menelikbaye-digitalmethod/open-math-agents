import OMAStatements.S_oeis_a335085
import Mathlib

open scoped BigOperators

namespace OMA.P_oeis_a335085

open OMA.S_oeis_a335085

-- A large prime power admits a coprime numerator just below one mth of it.
private theorem numerator_near_div
    {p m Q : ℕ} (hp : p.Prime) (hm : 0 < m) (hQ : 4 * m * m ≤ Q) :
    ∃ u : ℕ, p.Coprime u ∧ m * u < Q ∧
      2 * m * Q ≤ 2 * m * (m * u) + Q := by
  let t := (Q - 1) / m
  have hQpos : 0 < Q := by nlinarith
  have ht_bounds : m * t ≤ Q - 1 ∧ Q - 1 < m * t + m := by
    have h := Nat.mod_add_div (Q - 1) m
    have hrem := Nat.mod_lt (Q - 1) hm
    change (Q - 1) % m + m * t = Q - 1 at h
    omega
  have ht : 0 < t := by
    have hlarge : m + 1 ≤ Q := by nlinarith
    exact Nat.div_pos (by omega : m ≤ Q - 1) hm
  obtain ⟨u, hu, hu_le, ht_le⟩ :
      ∃ u, p.Coprime u ∧ u ≤ t ∧ t ≤ u + 1 := by
    by_cases hd : p ∣ t
    · refine ⟨t - 1, hp.coprime_iff_not_dvd.mpr ?_, by omega, by omega⟩
      intro h
      have h1 : t - (t - 1) = 1 := by omega
      exact hp.not_dvd_one (h1 ▸ Nat.dvd_sub hd h)
    · exact ⟨t, hp.coprime_iff_not_dvd.mpr hd, le_rfl, by omega⟩
  have hu_upper := Nat.mul_le_mul_left m hu_le
  have hu_lower := Nat.mul_le_mul_left m ht_le
  rw [Nat.mul_add, Nat.mul_one] at hu_lower
  have hQle : Q ≤ m * u + 2 * m := by omega
  have h2 := Nat.mul_le_mul_left (2 * m) hQle
  exact ⟨u, hu, by omega, by nlinarith⟩

private theorem primes_up_to (n : ℕ) :
    ∃ S : Finset ℕ, n + 1 ≤ S.card ∧ (∀ p ∈ S, p.Prime) ∧
      (∀ p ≤ n, p.Prime → p ∈ S) := by
  let L := Nat.nth Nat.Prime n + n + 1
  let S := (Finset.range L).filter Nat.Prime
  refine ⟨S, ?_, fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩
  · let U := (Finset.range (n + 1)).image (Nat.nth Nat.Prime)
    have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have hc : U.card = n + 1 := by
      simp [U, Finset.card_image_of_injective _ hmono.injective]
    have hsub : U ⊆ S := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      have hin : i ≤ n := by simpa using hi
      have hle : Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime n := hmono.monotone hin
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [L]; omega),
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i⟩
    exact hc ▸ Finset.card_le_card hsub
  · intro p hpn hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [L]; omega), hp⟩

private theorem construct_chain (n : ℕ) (hn : 0 < n) :
    ∃ (N : ℕ) (B : Finset ℕ), ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∃ M : ℕ, N = k * M ∧ IsSpectralBasis M B ∧ ∑ b ∈ B, b = k * M + 1 := by
  classical
  obtain ⟨S, hc, hprime, hcover⟩ := primes_up_to n
  let m := S.card
  have hnm : n < m := by omega
  have hm : 0 < m := by omega
  have hs : S.Nonempty := Finset.card_pos.mp hm
  let E := 4 * m * m + n + 1
  let Q (p : ℕ) := p ^ E
  let A := ∏ p ∈ S, Q p
  have hq (p : ℕ) (hp : p ∈ S) : E < Q p :=
    Nat.lt_pow_self (hprime p hp).one_lt
  have hA : 0 < A := Finset.prod_pos fun p hp => by have := hq p hp; omega
  let C (p : ℕ) := ∏ q ∈ S.erase p, Q q
  have hC (p : ℕ) : 0 < C p := Finset.prod_pos fun q hq' =>
    pow_pos (hprime q (Finset.mem_of_mem_erase hq')).pos _
  have hCA (p : ℕ) (hp : p ∈ S) : C p * Q p = A :=
    Finset.prod_erase_mul S Q hp
  have hCdvd (p q : ℕ) (hq : q ∈ S) (hne : q ≠ p) : Q q ∣ C p :=
    Finset.dvd_prod_of_mem Q (Finset.mem_erase.mpr ⟨hne, hq⟩)
  have hExists (p : ℕ) : ∃ u : ℕ, p ∈ S →
      p.Coprime u ∧ m * u < Q p ∧ 2 * m * Q p ≤ 2 * m * (m * u) + Q p := by
    by_cases hp : p ∈ S
    · obtain ⟨u, hu⟩ := numerator_near_div (hprime p hp) hm
        (by dsimp [E] at *; have := hq p hp; omega : 4 * m * m ≤ Q p)
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose u hu using hExists
  let w (p : ℕ) := C p * u p
  let r := ∑ p ∈ S, w p
  have hwupper (p : ℕ) (hp : p ∈ S) : m * w p < A := by
    have h := Nat.mul_lt_mul_of_pos_left (hu p hp).2.1 (hC p)
    simpa [w, ← hCA p hp, mul_left_comm] using h
  have hwlower (p : ℕ) (hp : p ∈ S) :
      2 * m * A ≤ 2 * m * (m * w p) + A := by
    have h := Nat.mul_le_mul_left (C p) (hu p hp).2.2
    rw [Nat.mul_add] at h
    rw [← hCA p hp]
    dsimp [w]
    convert h using 1 <;> ring
  have hrlt : r < A := by
    have h := Finset.sum_lt_sum_of_nonempty hs hwupper
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
    exact Nat.lt_of_mul_lt_mul_left (show m * r < m * A from h)
  have hrlower : 2 * m * A ≤ 2 * m * r + A := by
    have h := Finset.sum_le_sum hwlower
    have hlhs : (∑ _p ∈ S, 2 * m * A) = m * (2 * m * A) := by
      simp [m, nsmul_eq_mul]
    have hrhs : (∑ p ∈ S, (2 * m * (m * w p) + A)) = m * (2 * m * r + A) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
      change 2 * m * (m * r) + m * A = m * (2 * m * r + A)
      ring
    rw [hlhs, hrhs] at h
    exact Nat.le_of_mul_le_mul_left h hm
  have hwdvd (p q : ℕ) (hp : p ∈ S) (hne : p ≠ q) : Q p ∣ w q :=
    dvd_mul_of_dvd_left (hCdvd q p hp hne) _
  have hrmod (p : ℕ) (hp : p ∈ S) : r ≡ w p [MOD Q p] := by
    have hdiv : Q p ∣ ∑ q ∈ S.erase p, w q :=
      Finset.dvd_sum fun q hq' => hwdvd p q hp (Finset.ne_of_mem_erase hq').symm
    change (∑ q ∈ S, w q) ≡ w p [MOD Q p]
    rw [← Finset.sum_erase_add _ _ hp]
    simpa using hdiv.modEq_zero_nat.add (Nat.ModEq.refl (w p))
  have hrcop : r.Coprime A := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    have hpC : p.Coprime (C p) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq'
      exact ((Nat.coprime_primes (hprime p hp)
        (hprime q (Finset.mem_of_mem_erase hq'))).mpr
          (Finset.ne_of_mem_erase hq').symm).pow_right _
    have hpw : (w p).Coprime p := (hpC.mul_right (hu p hp).1).symm
    have hpwQ : (w p).Coprime (Q p) := hpw.pow_right _
    show Nat.gcd r (Q p) = 1
    exact (hrmod p hp).gcd_eq.trans hpwQ
  -- Multiplication by P makes each of the chosen terms 1 at its own prime power.
  let a := ((r : ZMod A)⁻¹).val
  have hra : r * a ≡ 1 [MOD A] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa [a] using (ZMod.mul_val_inv hrcop)
  have hacop : a.Coprime A := Nat.coprime_of_mul_modEq_one r (by
    rw [Nat.mul_comm]
    exact hra)
  obtain ⟨P, hP_gt, hP, hPa⟩ := Nat.forall_exists_prime_gt_and_modEq
    (max (S.sup id) (2 * m)) hA.ne' hacop
  have hPS : P ∉ S := by
    intro hp
    have hle : P ≤ S.sup id := Finset.le_sup (f := id) hp
    omega
  have hPr : P * r ≡ 1 [MOD A] := by
    rw [mul_comm] at hra
    exact (hPa.mul_right r).trans hra
  let T := insert P S
  have hcardT : 2 ≤ T.card := by rw [Finset.card_insert_of_notMem hPS]; omega
  let z := (A - r) * P + 1
  have hzsum : P * r + z = A * P + 1 := by
    dsimp [z]
    calc
      P * r + ((A - r) * P + 1) = (r * P + (A - r) * P) + 1 := by ac_rfl
      _ = A * P + 1 := by rw [← Nat.add_mul, Nat.add_sub_of_le hrlt.le]
  have hzdiv : A ∣ z := by
    have hAP : A * P + 1 ≡ 1 [MOD A] := Nat.ModEq.modulus_mul_add
    have h : P * r + z ≡ P * r + 0 [MOD A] := by
      rw [hzsum, Nat.add_zero]
      exact hAP.trans hPr.symm
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' (P * r) h)
  have hzsmall : n * z < A * P := by
    have hd : 2 * m * (A - r) ≤ A := by
      have h : 2 * m * r + 2 * m * (A - r) = 2 * m * A := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hrlt.le]
      omega
    have hdP := Nat.mul_le_mul_right P hd
    have hAP : 2 * m < A * P := lt_of_lt_of_le
      (lt_of_le_of_lt (le_max_right _ _) hP_gt)
      (Nat.le_mul_of_pos_left P hA)
    have hn2 := Nat.mul_le_mul_right z (show 2 * n ≤ 2 * m by omega)
    dsimp [z] at *
    nlinarith
  let b (p : ℕ) := if p = P then z else P * w p
  have hbsmall (p : ℕ) (hp : p ∈ T) : n * b p < A * P := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simpa [b] using hzsmall
    · have hpne : p ≠ P := fun h => hPS (h ▸ hp)
      have h := Nat.mul_lt_mul_of_pos_right (hwupper p hp) hP.pos
      have hle := Nat.mul_le_mul_right (b p) hnm.le
      have hb : b p = P * w p := if_neg hpne
      rw [hb] at hle ⊢
      simp only [mul_left_comm m P, ← mul_assoc] at hle ⊢
      nlinarith
  have hbold (p : ℕ) (hp : p ∈ S) : b p = P * w p :=
    if_neg (show p ≠ P from fun h => hPS (h ▸ hp))
  have hbnew : b P = z := if_pos rfl
  have hbself (p : ℕ) (hp : p ∈ S) : b p ≡ 1 [MOD Q p] := by
    have hqa : Q p ∣ A := Finset.dvd_prod_of_mem Q hp
    exact (by rw [hbold p hp]; exact (hrmod p hp).symm.mul_left P :
      b p ≡ P * r [MOD Q p]).trans (hPr.of_dvd hqa)
  have hbPself : b P ≡ 1 [MOD P] := by
    rw [hbnew]
    dsimp [z]
    rw [mul_comm]
    exact Nat.ModEq.modulus_mul_add
  have hbother (p q : ℕ) (hp : p ∈ T) (hq : q ∈ S) (hne : q ≠ p) :
      Q q ∣ b p := by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · rw [hbnew]
      exact (Finset.dvd_prod_of_mem Q hq).trans hzdiv
    · rw [hbold p hp]
      exact dvd_mul_of_dvd_right (hwdvd q p hq hne) _
  have hbPother (p : ℕ) (hp : p ∈ S) : P ∣ b p := by
    rw [hbold p hp]
    exact dvd_mul_right _ _
  have hb_inj : Set.InjOn b (↑T : Set ℕ) := by
    intro p hp q hq' heq
    by_contra hne
    rcases Finset.mem_insert.mp (show p ∈ T from hp) with hpP | hp'
    · have hqS : q ∈ S :=
        (Finset.mem_insert.mp (show q ∈ T from hq')).resolve_left
          (fun hqP => hne (hpP.trans hqP.symm))
      have heq' : b P = b q := hpP ▸ heq
      have hd : P ∣ b P := by rw [heq']; exact hbPother q hqS
      exact hP.not_dvd_one (Nat.modEq_zero_iff_dvd.mp
        (hbPself.symm.trans hd.modEq_zero_nat))
    · have hd : Q p ∣ b p := by rw [heq]; exact hbother q p hq' hp' hne
      have hpd : p ∣ Q p := dvd_pow_self _ (by dsimp [E]; omega)
      exact (hprime p hp').not_dvd_one (hpd.trans (Nat.modEq_zero_iff_dvd.mp
        ((hbself p hp').symm.trans hd.modEq_zero_nat)))
  have hsumB : (∑ x ∈ T.image b, x) = A * P + 1 := by
    rw [Finset.sum_image (fun _ hp _ hq heq => hb_inj hp hq heq),
      Finset.sum_insert hPS, hbnew]
    have hsum : (∑ p ∈ S, b p) = P * r := by
      change (∑ p ∈ S, b p) = P * ∑ p ∈ S, w p
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hbold
    rw [hsum, add_comm]
    exact hzsum
  refine ⟨A * P, T.image b, fun k hk hkn => ?_⟩
  -- Division by k reduces some exponents, and each prime still occurs.
  let e (p : ℕ) := E - k.factorization p
  have hkpos : 0 < k := by omega
  have hkfac (p : ℕ) (hp : p ∈ S) : k.factorization p < E := by
    have hpow : k ≤ p ^ n := by
      have h := Nat.lt_pow_self (n := n) (hprime p hp).one_lt
      omega
    have hn' := Nat.factorization_le_of_le_pow hpow
    dsimp [E]
    omega
  have hepos (p : ℕ) (hp : p ∈ S) : 0 < e p := by
    dsimp [e]
    have := hkfac p hp
    omega
  have hkprod : k = ∏ p ∈ S, p ^ k.factorization p := by
    calc
      k = ∏ p ∈ k.primeFactors, p ^ k.factorization p :=
        Nat.prod_primeFactors_pow_factorization hkpos.ne'
      _ = ∏ p ∈ S, p ^ k.factorization p := by
        refine Finset.prod_subset ?_ ?_
        · intro p hp
          have hm := Nat.mem_primeFactors.mp hp
          exact hcover p ((Nat.le_of_dvd hkpos hm.2.1).trans hkn) hm.1
        · intro p _ hp
          have hzero : k.factorization p = 0 := Finsupp.notMem_support_iff.mp
            (by simpa only [Nat.support_factorization] using hp)
          rw [hzero, pow_zero]
  let W := ∏ p ∈ S, p ^ e p
  have hWA : k * W = A := by
    conv_lhs => rw [hkprod]
    dsimp [W, A]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_add, Nat.add_sub_of_le (hkfac p hp).le]
  let F (p : ℕ) := if p = P then 1 else e p
  have hF_old (p : ℕ) (hp : p ∈ S) : F p = e p :=
    if_neg (show p ≠ P from fun h => hPS (h ▸ hp))
  have hFnew : F P = 1 := if_pos rfl
  have hMW : W * P = ∏ p ∈ T, p ^ F p := by
    rw [Finset.prod_insert hPS, hFnew, pow_one, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun p hp => by rw [hF_old p hp]
  have hN : A * P = k * (W * P) := by rw [← Nat.mul_assoc, hWA]
  refine ⟨W * P, hN, ⟨T, F, b, hcardT, ?_, hMW, rfl, ?_⟩, hsumB.trans (congrArg (· + 1) hN)⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨hP, by rw [hFnew]; decide⟩
    · exact ⟨hprime p hp, by rw [hF_old p hp]; exact hepos p hp⟩
  · intro p hp
    have hsmall : b p < W * P := by
      have hmul := Nat.mul_le_mul_right (b p) hkn
      exact Nat.lt_of_mul_lt_mul_left (calc
        k * b p ≤ n * b p := hmul
        _ < A * P := hbsmall p hp
        _ = k * (W * P) := hN)
    have hF_dvd (q : ℕ) (hq : q ∈ S) : q ^ F q ∣ Q q := by
      rw [hF_old q hq]
      exact pow_dvd_pow q (Nat.sub_le _ _)
    refine ⟨hsmall, ?_, ?_⟩
    · rcases Finset.mem_insert.mp hp with rfl | hp
      · simpa only [hFnew, pow_one] using hbPself
      · exact (hbself p hp).of_dvd (hF_dvd p hp)
    · intro q hq hne
      rcases Finset.mem_insert.mp hq with rfl | hq
      · rw [hFnew, pow_one]
        exact hbPother p ((Finset.mem_insert.mp hp).resolve_left hne.symm)
      · exact (hF_dvd q hq).trans (hbother p q hp hq hne)

end OMA.P_oeis_a335085

theorem OMA.solution : type_of% @OMA.S_oeis_a335085.main := by
  exact OMA.P_oeis_a335085.construct_chain
