import OMAStatements.S_oeis_a335084
import Mathlib

namespace OMA.P_oeis_a335084

open scoped BigOperators
open OMA.S_oeis_a335084

private theorem component_unique {N p b c : ℕ} (hN : 0 < N)
    (hb : IsComponent N p b) (hc : IsComponent N p c) : b = c := by
  wlog hbc : b ≤ c generalizing b c
  · exact (this hc hb (by omega)).symm
  have hprod : (∏ r ∈ N.primeFactors, r ^ N.factorization r) ∣ c - b := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro i hi j hj hij
      exact Nat.coprime_iff_isRelPrime.mp
        (Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hi)
          (Nat.prime_of_mem_primeFactors hj) hij)
    · intro r hr
      by_cases heq : r = p
      · subst r
        exact (show b ≡ c [MOD p ^ N.factorization p] from hb.2.1.trans hc.2.1.symm).dvd'
      · exact Nat.dvd_sub (hc.2.2 r hr heq) (hb.2.2 r hr heq)
  rw [← Nat.prod_primeFactors_pow_factorization hN.ne'] at hprod
  by_contra hne
  have hle := Nat.le_of_dvd (show 0 < c - b by omega) hprod
  have := hc.1
  omega

private theorem component_pow_gt_one {N p : ℕ} (hp : p ∈ N.primeFactors) :
    1 < p ^ N.factorization p := by
  obtain ⟨hpp, hpd, hN⟩ := Nat.mem_primeFactors.mp hp
  exact one_lt_pow₀ hpp.one_lt (hpp.factorization_pos_of_dvd hN hpd).ne'

private theorem basis_of_components {N : ℕ} {f : ℕ → ℕ} (hN : 0 < N)
    (hcard : 2 ≤ N.primeFactors.card) (hf : ∀ p ∈ N.primeFactors, IsComponent N p (f p)) :
    IsBasis N (N.primeFactors.image f) := by
  refine ⟨hN, hcard, ?_⟩
  intro b
  constructor
  · intro hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨p, hp, hf p hp⟩
  · rintro ⟨p, hp, hb⟩
    exact Finset.mem_image.mpr ⟨p, hp, component_unique hN (hf p hp) hb⟩

private theorem components_injective {N : ℕ} {f : ℕ → ℕ}
    (hf : ∀ p ∈ N.primeFactors, IsComponent N p (f p)) :
    Set.InjOn f N.primeFactors := by
  intro p hp r hr h
  by_contra hne
  have hz := Nat.mod_eq_zero_of_dvd ((hf r hr).2.2 p hp hne)
  rw [← h, (hf p hp).2.1] at hz
  exact Nat.one_ne_zero hz

private theorem component_of_dvd {N M p b : ℕ} (hN : N ≠ 0)
    (hMN : M ∣ N) (hs : M.primeFactors = N.primeFactors)
    (hp : p ∈ N.primeFactors) (hb : IsComponent N p b) (hlt : b < M) :
    IsComponent M p b := by
  have hpm : p ∈ M.primeFactors := hs ▸ hp
  have hmod : b ≡ 1 [MOD p ^ N.factorization p] := by
    show b % _ = 1 % _
    rw [hb.2.1, Nat.mod_eq_of_lt (component_pow_gt_one hp)]
  have hmod' := hmod.of_dvd (Nat.ordProj_dvd_ordProj_of_dvd hN hMN p)
  refine ⟨hlt, ?_, ?_⟩
  · show b % _ = 1
    rw [show b % (p ^ M.factorization p) = 1 % (p ^ M.factorization p) from hmod',
      Nat.mod_eq_of_lt (component_pow_gt_one hpm)]
  · intro r hr hrp
    exact (Nat.ordProj_dvd_ordProj_of_dvd hN hMN r).trans (hb.2.2 r (hs ▸ hr) hrp)

private theorem exists_small_coprime {p a t : ℕ} (hp : p.Prime) (ht : 0 < t)
    (ha : 3 * t < a) : ∃ b : ℕ, ¬ p ∣ b ∧ t * b < a ∧ a < t * b + 3 * t := by
  let u := a / t
  have hua : t * u + a % t = a := Nat.div_add_mod a t
  have hur : a % t < t := Nat.mod_lt a ht
  have hu : 3 ≤ u := by
    by_contra! h
    have hle := Nat.mul_le_mul_left t (show u ≤ 2 by omega)
    omega
  have hdiff (hp₁ : p ∣ u - 1) (hp₂ : p ∣ u - 2) : False := by
    have hd := Nat.dvd_sub hp₁ hp₂
    have he : u - 1 - (u - 2) = 1 := by omega
    rw [he] at hd
    exact hp.not_dvd_one hd
  by_cases hd : p ∣ u - 1
  · refine ⟨u - 2, hdiff hd, ?_, ?_⟩
    all_goals
      have he : t * (u - 2) + 2 * t = t * u := by
        rw [Nat.mul_sub_left_distrib]
        have hle := Nat.mul_le_mul_left t (show 2 ≤ u by omega)
        omega
      omega
  · refine ⟨u - 1, hd, ?_, ?_⟩
    all_goals
      have he : t * (u - 1) + t = t * u := by
        rw [Nat.mul_sub_left_distrib, mul_one]
        have hle := Nat.mul_le_mul_left t (show 1 ≤ u by omega)
        simpa using Nat.sub_add_cancel (by simpa using hle : t ≤ t * u)
      omega

private theorem sum_mul_compl_modEq {s : Finset ℕ} {a b : ℕ → ℕ}
    {p : ℕ} (hp : p ∈ s) :
    (∑ r ∈ s, (∏ i ∈ s.erase r, a i) * b r) ≡
      (∏ i ∈ s.erase p, a i) * b p [MOD a p] := by
  rw [← Finset.sum_erase_add _ _ hp]
  have hd : a p ∣ ∑ r ∈ s.erase p, (∏ i ∈ s.erase r, a i) * b r := by
    apply Finset.dvd_sum
    intro r hr
    exact dvd_mul_of_dvd_left
      (Finset.dvd_prod_of_mem a (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1.symm, hp⟩)) _
  simpa using hd.modEq_zero_nat.add_right ((∏ i ∈ s.erase p, a i) * b p)

private theorem prime_with_inverse {A W : ℕ} (hA : 1 < A) (hW : W.Coprime A) (bound : ℕ) :
    ∃ q > bound, q.Prime ∧ q * W ≡ 1 [MOD A] := by
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hW hA
  have hm' : m * W ≡ 1 [MOD A] := by
    show m * W % A = 1 % A
    rw [mul_comm, hm, Nat.mod_eq_of_lt hA]
  obtain ⟨q, hq, hqp, hqm⟩ :=
    Nat.forall_exists_prime_gt_and_modEq bound (show A ≠ 0 by omega)
      (Nat.coprime_of_mul_modEq_one W hm')
  exact ⟨q, hq, hqp, (hqm.mul_right W).trans hm'⟩

private theorem factorization_prime_product {s : Finset ℕ} (hs : ∀ r ∈ s, r.Prime)
    {p : ℕ} (hp : p ∈ s) (e : ℕ) :
    (∏ r ∈ s, r ^ e).factorization p = e := by
  rw [Nat.factorization_prod_apply (fun r hr => pow_ne_zero e (hs r hr).ne_zero)]
  rw [Finset.sum_eq_single p]
  · rw [Nat.factorization_pow_self (hs p hp)]
  · intro r hr hne
    simp [(hs r hr).factorization_pow, hne]
  · exact fun h => (h hp).elim

private theorem exists_chain (n : ℕ) (hn : 0 < n) :
    ∃ T : ℕ, ∃ B : Finset ℕ, ∀ k : ℕ, 1 ≤ k → k ≤ n →
      T = k * (T / k) ∧ IsBasis (T / k) B ∧ ∑ b ∈ B, b = T + 1 := by
  classical
  -- Include the prime factors of every chain index, with enough extra primes
  -- to keep each coordinate representative below the last chain member.
  obtain ⟨u, hu, hu_card⟩ := Nat.infinite_setOfPred_prime.exists_subset_card_eq (2 * n)
  let s := u ∪ n.factorial.primeFactors
  let t := s.card
  have ht : 2 * n ≤ t := hu_card ▸ Finset.card_le_card (Finset.subset_union_left (s₁ := u))
  have ht0 : 0 < t := by omega
  have hne : s.Nonempty := Finset.card_pos.mp ht0
  have hs : ∀ p ∈ s, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hu hp
    · exact Nat.prime_of_mem_primeFactors hp
  let L := 6 * n * t + n + 2
  let a := fun p : ℕ => p ^ L
  let R := ∏ p ∈ s, p
  let A := ∏ p ∈ s, a p
  have hL : L ≠ 0 := by simp [L]
  have ha (p : ℕ) (hp : p ∈ s) : 6 * n * t < a p := by
    have hL' : 6 * n * t < L := by dsimp [L]; omega
    exact hL'.trans (Nat.lt_pow_self (hs p hp).one_lt)
  have ha' (p : ℕ) (hp : p ∈ s) : 3 * t < a p := by
    have h := ha p hp
    nlinarith only [h, Nat.mul_le_mul_right t (show 3 ≤ 6 * n by omega)]
  have hapos (p : ℕ) (hp : p ∈ s) : 0 < a p := pow_pos (hs p hp).pos _
  have hR : 0 < R := Finset.prod_pos fun p hp => (hs p hp).pos
  have hA : 0 < A := Finset.prod_pos hapos
  have hAeq : A = R ^ L := by dsimp [A, a, R]; rw [Finset.prod_pow]
  have hAs : A.primeFactors = s := by
    rw [hAeq, Nat.primeFactors_pow _ hL, Nat.primeFactors_prod hs]
  have hA1 : 1 < A := by
    obtain ⟨p, hp⟩ := hne
    have hd : a p ∣ A := Finset.dvd_prod_of_mem a hp
    exact (show 1 < a p from by have := ha' p hp; omega).trans_le (Nat.le_of_dvd hA hd)
  have hb_ex (p : ℕ) (hp : p ∈ s) := exists_small_coprime (hs p hp) ht0 (ha' p hp)
  have hb_all (p : ℕ) : ∃ b : ℕ, p ∈ s →
      ¬ p ∣ b ∧ t * b < a p ∧ a p < t * b + 3 * t := by
    by_cases hp : p ∈ s
    · obtain ⟨b, hb⟩ := hb_ex p hp
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose b hb using hb_all
  -- The ratios w p / A nearly partition one into t equal pieces.
  let d := fun p => ∏ r ∈ s.erase p, a r
  let w := fun p => d p * b p
  let W := ∑ p ∈ s, w p
  have hdpos (p : ℕ) : 0 < d p :=
    Finset.prod_pos fun r hr => hapos r (Finset.mem_of_mem_erase hr)
  have hd (p : ℕ) (hp : p ∈ s) : d p * a p = A := Finset.prod_erase_mul s a hp
  have haw (p r : ℕ) (hp : p ∈ s) (hpr : p ≠ r) : a p ∣ w r :=
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem a (Finset.mem_erase.mpr ⟨hpr, hp⟩)) _
  have hupper (p : ℕ) (hp : p ∈ s) : t * w p < A := by
    have h := Nat.mul_lt_mul_of_pos_left (hb p hp |>.2.1) (hdpos p)
    dsimp [w]
    nlinarith only [h, hd p hp]
  have hlower (p : ℕ) (hp : p ∈ s) : (2 * n) * a p < (2 * n) * (t * b p) + a p := by
    have h := Nat.mul_lt_mul_of_pos_left (hb p hp |>.2.2) (show 0 < 2 * n by omega)
    nlinarith only [h, ha p hp]
  have hlower' (p : ℕ) (hp : p ∈ s) : (2 * n) * A < (2 * n) * (t * w p) + A := by
    have h := Nat.mul_lt_mul_of_pos_left (hlower p hp) (hdpos p)
    dsimp [w]
    rw [mul_add] at h
    calc
      (2 * n) * A = d p * ((2 * n) * a p) := by rw [← hd p hp]; ring
      _ < d p * ((2 * n) * (t * b p)) + d p * a p := h
      _ = (2 * n) * (t * (d p * b p)) + A := by rw [← hd p hp]; ring
  have hWlt : W < A := by
    refine Nat.lt_of_mul_lt_mul_left (show t * W < t * A from ?_)
    simpa [W, t, Finset.mul_sum] using Finset.sum_lt_sum_of_nonempty hne hupper
  have hWclose : (2 * n) * A < (2 * n) * W + A := by
    refine Nat.lt_of_mul_lt_mul_left (show t * ((2 * n) * A) < t * ((2 * n) * W + A) from ?_)
    calc
      t * ((2 * n) * A) = ∑ _ ∈ s, (2 * n) * A := by simp [t]
      _ < ∑ p ∈ s, ((2 * n) * (t * w p) + A) :=
        Finset.sum_lt_sum_of_nonempty hne hlower'
      _ = t * ((2 * n) * W + A) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.nsmul_eq_mul]
        change (2 * n) * (t * W) + t * A = t * ((2 * n) * W + A)
        ring
  have hshift (p : ℕ) (hp : p ∈ s) : W ≡ w p [MOD a p] :=
    sum_mul_compl_modEq hp
  have hWcop : W.Coprime A := by
    by_contra h
    obtain ⟨p, hpp, hpW, hpA⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hp : p ∈ s := hAs ▸ Nat.mem_primeFactors.mpr ⟨hpp, hpA, hA.ne'⟩
    have hwp : w p ≡ 0 [MOD p] :=
      ((hshift p hp).of_dvd (dvd_pow_self p hL)).symm.trans hpW.modEq_zero_nat
    have hd_coprime : p.Coprime (d p) := by
      apply Nat.Coprime.prod_right
      intro r hr
      exact ((Nat.coprime_primes hpp (hs r (Finset.mem_of_mem_erase hr))).mpr
        (Finset.mem_erase.mp hr).1.symm).pow_right _
    have hpw := Nat.modEq_zero_iff_dvd.mp hwp
    exact (hb p hp).1 (hd_coprime.dvd_of_dvd_mul_left hpw)
  -- The prime q makes q * w p the coordinate for p. The remaining
  -- coordinate makes the sum exactly T + 1 and belongs to q.
  obtain ⟨q, hq, hqp, hqW⟩ := prime_with_inverse hA1 hWcop (max A (2 * n))
  let T := q * A
  have hT : 0 < T := Nat.mul_pos hqp.pos hA
  have hqA : A < q := (le_max_left _ _).trans_lt hq
  have hq_n : 2 * n < q := (le_max_right _ _).trans_lt hq
  have hqs : q ∉ s := by
    intro h
    have : q ∣ A := (Nat.mem_primeFactors.mp (hAs ▸ h)).2.1
    exact (not_le_of_gt hqA) (Nat.le_of_dvd hA this)
  have hTs : T.primeFactors = insert q s := by
    simp [T, Nat.primeFactors_mul hqp.ne_zero hA.ne', hqp.primeFactors, hAs]
  have hTcard : 2 ≤ T.primeFactors.card := by
    rw [hTs, Finset.card_insert_of_notMem hqs]
    omega
  have hTord (p : ℕ) (hp : p ∈ s) : p ^ T.factorization p = a p := by
    have hnep : p ≠ q := fun h => hqs (h ▸ hp)
    rw [show T = q * A from rfl, Nat.factorization_mul hqp.ne_zero hA.ne',
      Finsupp.add_apply, hqp.factorization, Finsupp.single_apply,
      if_neg hnep.symm, zero_add, factorization_prime_product hs hp]
  have hqord : q ^ T.factorization q = q := by
    have hz := Nat.factorization_eq_zero_of_lt hqA
    simp [T, Nat.factorization_mul hqp.ne_zero hA.ne', hqp.factorization_self, hz]
  let E := T + 1 - q * W
  have hqwT : q * W < T := Nat.mul_lt_mul_of_pos_left hWlt hqp.pos
  have hE : E + q * W = T + 1 := Nat.sub_add_cancel (by omega)
  have hEdvd : A ∣ E := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply hqW.add_right_cancel
    rw [hE, zero_add]
    simpa only [T, mul_comm q A] using
      Nat.ModEq.modulus_mul_add (m := A) (a := q) (b := 1)
  have hEq : E ≡ 1 [MOD q] := by
    have hzero : q * W ≡ 0 [MOD q] := (dvd_mul_right q W).modEq_zero_nat
    apply hzero.add_right_cancel
    rw [hE, add_zero]
    exact Nat.ModEq.modulus_mul_add
  have hboundE : n * E < T := by
    have h := Nat.mul_lt_mul_of_pos_left hWclose hqp.pos
    have hlarge : 2 * n < T :=
      hq_n.trans_le (Nat.le_of_dvd hT (dvd_mul_right q A))
    have heq : (2 * n) * E + (2 * n) * (q * W) = (2 * n) * (T + 1) := by
      rw [← mul_add, hE]
    dsimp [T] at hlarge heq ⊢
    nlinarith only [h, hlarge, heq]
  let f := fun p => if p = q then E else q * w p
  have hbound (p : ℕ) (hp : p ∈ T.primeFactors) : n * f p < T := by
    rw [hTs] at hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simpa [f] using hboundE
    · have hnep : p ≠ q := fun h => hqs (h ▸ hp)
      have h := (Nat.mul_le_mul_right (w p) (show n ≤ t by omega)).trans_lt (hupper p hp)
      have h' := Nat.mul_lt_mul_of_pos_left h hqp.pos
      simpa [T, f, if_neg hnep, mul_left_comm n q] using h'
  have hf (p : ℕ) (hp : p ∈ T.primeFactors) : IsComponent T p (f p) := by
    have hlt : f p < T := (Nat.le_mul_of_pos_left _ hn).trans_lt (hbound p hp)
    refine ⟨hlt, ?_, ?_⟩
    · rw [hTs] at hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · simpa [f, hqord, Nat.ModEq, Nat.mod_eq_of_lt hqp.one_lt] using hEq
      · have hnep : p ≠ q := fun h => hqs (h ▸ hp)
        have hpA := Finset.dvd_prod_of_mem a hp
        have hcon := ((hshift p hp).mul_left q).symm.trans (hqW.of_dvd hpA)
        have ha1 : 1 < a p := by have := ha' p hp; omega
        simpa [f, if_neg hnep, hTord p hp, Nat.ModEq, Nat.mod_eq_of_lt ha1] using hcon
    · intro r hr hrp
      rw [hTs] at hp hr
      rcases Finset.mem_insert.mp hp with rfl | hp
      · have hrs := (Finset.mem_insert.mp hr).resolve_left hrp
        simpa [f, hTord r hrs] using (Finset.dvd_prod_of_mem a hrs).trans hEdvd
      · have hnep : p ≠ q := fun h => hqs (h ▸ hp)
        rcases Finset.mem_insert.mp hr with rfl | hr
        · simp [f, if_neg hnep, hqord]
        · simpa [f, if_neg hnep, hTord r hr] using dvd_mul_of_dvd_right (haw r p hr hrp) q
  let B := T.primeFactors.image f
  have hBsum : ∑ v ∈ B, v = T + 1 := by
    rw [show B = T.primeFactors.image f from rfl, Finset.sum_image (components_injective hf)]
    rw [hTs, Finset.sum_insert hqs]
    have hsum : (∑ p ∈ s, f p) = q * W := by
      change (∑ p ∈ s, f p) = q * ∑ p ∈ s, w p
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have hpq : p ≠ q := fun h => hqs (h ▸ hp)
      simp only [f, if_neg hpq]
    rw [hsum]
    simpa only [f, if_pos rfl] using hE
  refine ⟨T, B, ?_⟩
  intro k hk hkn
  have hk0 : k ≠ 0 := by omega
  have hks : k.primeFactors ⊆ s := fun p hp =>
    Finset.mem_union_right _ (Nat.primeFactors_mono (Nat.dvd_factorial hk hkn)
      (Nat.factorial_ne_zero n) hp)
  have hRk : k ∣ R ^ k := (Nat.dvd_pow_self_iff hk0 hR.ne').mpr
    (by rw [Nat.primeFactors_prod hs]; exact hks)
  have hkA : k ∣ A := hRk.trans (by
    rw [hAeq]
    exact pow_dvd_pow R (by dsimp [L]; omega))
  have hkT : k ∣ T := hkA.trans (dvd_mul_left A q)
  let M := T / k
  have hTM : T = k * M := (Nat.mul_div_cancel' hkT).symm
  have hM : 0 < M := by
    have : 0 < k * M := hTM ▸ hT
    exact Nat.pos_of_mul_pos_left this
  have hMT : M ∣ T := ⟨k, by rw [hTM, mul_comm]⟩
  -- Division by k preserves every prime factor and the same representatives
  -- still lie below the new modulus M.
  have hMs : M.primeFactors = T.primeFactors := by
    apply Finset.Subset.antisymm (Nat.primeFactors_mono hMT hT.ne')
    intro p hp
    rw [hTs] at hp
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_of_mem_primeFactors (hTs ▸ hp), ?_, hM.ne'⟩
    rcases Finset.mem_insert.mp hp with hpq | hp
    · subst p
      apply (Nat.coprime_of_lt_prime hk0 (by omega) hqp).dvd_of_dvd_mul_left
      rw [← hTM]
      exact dvd_mul_right q A
    · have hpR : p ∣ R := Finset.dvd_prod_of_mem _ hp
      have hkRp : k * p ∣ A := by
        rw [hAeq, ← show k + 1 + (L - (k + 1)) = L by dsimp [L]; omega, pow_add, pow_succ R k]
        exact (Nat.mul_dvd_mul hRk hpR).trans (dvd_mul_right _ _)
      have hkpT : k * p ∣ T := hkRp.trans (dvd_mul_left A q)
      rw [hTM] at hkpT
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) hkpT
  have hfM (p : ℕ) (hp : p ∈ M.primeFactors) : IsComponent M p (f p) := by
    have hpt : p ∈ T.primeFactors := hMs ▸ hp
    apply component_of_dvd hT.ne' hMT hMs hpt (hf p hpt)
    have h := (Nat.mul_le_mul_right (f p) hkn).trans_lt (hbound p hpt)
    rw [hTM] at h
    exact Nat.lt_of_mul_lt_mul_left h
  exact ⟨hTM, by
      rw [show B = T.primeFactors.image f from rfl, ← hMs]
      exact basis_of_components hM (hMs ▸ hTcard) hfM, hBsum⟩

end OMA.P_oeis_a335084

theorem OMA.solution : type_of% @OMA.S_oeis_a335084.main := by
  intro n hn
  obtain ⟨T, B, h⟩ := OMA.P_oeis_a335084.exists_chain n hn
  refine ⟨fun k => T / k, B, ?_⟩
  intro k hk hkn
  obtain ⟨he, hb, hsum⟩ := h k hk hkn
  simpa only [Nat.div_one, ← he] using And.intro he (And.intro hb hsum)
