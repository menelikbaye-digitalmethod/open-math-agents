import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2

/-! Exclude the binary-source-13 branch of the repeated-prime-11 case. -/

-- Credit: @Rexarrior. Uses the ancestor unitary balance and path bound. The initial
-- support restriction with 13 present also appears in board note #232087.


/- Small simple factors in the repeated-11 branch when 13 is a binary source. -/

namespace ElevenSmall

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_mul_pow_of_odd_primes_eq)

private def Root (p : ℕ) : Prop :=
  p = 127 ∨ p = 241 ∨ p = 967 ∨ p = 5323 ∨ p = 8191

private instance (p : ℕ) : Decidable (Root p) := by unfold Root; infer_instance

private def multipliers : List ℕ := [1, 127, 241, 967, 1933, 5323, 8191]

private def multiplier (i : Fin 7) : ℕ := multipliers.get i

private def criterion (k j d : ℕ) : Prop :=
  let p := 2 ^ k * 11 ^ j * d - 1
  64 < p → p < 16000 → p % 3 = 1 → p.Prime →
    (d = 1 ∧ Root p) ∨ (d = 967 ∧ p = 1933)

private def checkEntry (k j d : ℕ) : Bool :=
  let p := 2 ^ k * 11 ^ j * d - 1
  if p ≤ 64 ∨ 16000 ≤ p ∨ p % 3 ≠ 1 then true
  else if (d = 1 ∧ Root p) ∨ (d = 967 ∧ p = 1933) then true
  else (List.range 128).any fun q => decide (2 ≤ q ∧ q < p ∧ p % q = 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
private theorem finite_table_check :
    (List.range 14).all (fun k =>
      (List.range 5).all (fun j => multipliers.all (checkEntry k j))) = true := by
  decide

private theorem finite_table (k : Fin 14) (j : Fin 5) (i : Fin 7) :
    criterion k j (multiplier i) := by
  have hk := List.all_eq_true.mp finite_table_check k (List.mem_range.mpr k.isLt)
  have hj := List.all_eq_true.mp hk j (List.mem_range.mpr j.isLt)
  have hi := List.all_eq_true.mp hj (multiplier i) (List.get_mem _ _)
  dsimp [criterion]
  intro hlo hhi hmod hp
  simp only [checkEntry, if_neg (show ¬ (_ ≤ 64 ∨ 16000 ≤ _ ∨ _ % 3 ≠ 1) from
    fun h => h.elim (fun h => (not_le_of_gt hlo) h)
      (fun h => h.elim (fun h => (not_le_of_gt hhi) h) (fun h => h hmod)))] at hi
  split at hi
  · assumption
  · obtain ⟨q, _, hq⟩ := List.any_eq_true.mp hi
    obtain ⟨hq2, hql, hqd⟩ := of_decide_eq_true hq
    obtain rfl | rfl := hp.eq_one_or_self_of_dvd q (Nat.dvd_iff_mod_eq_zero.mpr hqd)
    · omega
    · omega

private theorem from_table {p k j d : ℕ} (hp : p.Prime) (hlo : 64 < p)
    (hhi : p < 16000) (hm : p % 3 = 1)
    (hd : ∃ i, multiplier i = d) (he : p + 1 = 2 ^ k * 11 ^ j * d) :
    (d = 1 ∧ Root p) ∨ (d = 967 ∧ p = 1933) := by
  obtain ⟨i, hi⟩ := hd
  have hd0 : 0 < d := by
    by_contra! hn
    rw [show d = 0 by omega, mul_zero] at he
    omega
  have h2j : 0 < 2 ^ k := by positivity
  have h11j : 0 < 11 ^ j := by positivity
  have hk : k < 14 := by
    by_contra! hc
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hc
    have hle : 2 ^ k ≤ 2 ^ k * 11 ^ j * d :=
      (Nat.le_mul_of_pos_right _ h11j).trans (Nat.le_mul_of_pos_right _ hd0)
    omega
  have hj : j < 5 := by
    by_contra! hc
    have hh := Nat.pow_le_pow_right (by decide : 0 < 11) hc
    have hle : 11 ^ j ≤ 2 ^ k * 11 ^ j * d :=
      (Nat.le_mul_of_pos_left _ h2j).trans (Nat.le_mul_of_pos_right _ hd0)
    omega
  have hval : 2 ^ k * 11 ^ j * multiplier i - 1 = p := by
    rw [hi, ← he]
    omega
  have h := finite_table ⟨k, hk⟩ ⟨j, hj⟩ i
  dsimp only [criterion, Fin.val_mk] at h
  rw [hval] at h
  simpa only [hi] using h hlo hhi hm hp

private theorem even_succ {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 2 ∣ p + 1 := by
  have hpodd := hp.odd_of_ne_two hp2
  rw [Nat.odd_iff] at hpodd
  exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)

private theorem twice_le {p d : ℕ} (heven : 2 ∣ p + 1) (hodd : Odd d)
    (hd : d ∣ p + 1) : 2 * d ≤ p + 1 := by
  have hcop : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.odd_iff.mp hodd]
    decide)
  exact Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd heven hd)

/-- Small simple vertices once the binary source has reserved 5 and 13,
and their successors have reserved 3 and 7. -/
theorem classify (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 64 < p ∧ p % 3 = 1)
    (hClosed : ∀ p ∈ P, ∀ q, q.Prime → q ∣ p + 1 → q = 2 ∨ q = 11 ∨ q ∈ P)
    (hSquare : ∀ p ∈ P, ∀ q ∈ P, ¬ q * q ∣ p + 1)
    (p : ℕ) (hp : p ∈ P) (hhi : p < 16000) :
    (Root p ∧ ∀ q ∈ P, ¬ q ∣ p + 1) ∨
      (p = 1933 ∧ 967 ∈ P ∧ ∀ q ∈ P, q ∣ p + 1 → q = 967) := by
  classical
  have two_dvd (q : ℕ) (hq : q ∈ P) : 2 ∣ q + 1 :=
    even_succ (hP q hq).1 (by have := (hP q hq).2.1; omega)
  have odd_mem (q : ℕ) (hq : q ∈ P) : Odd q :=
    (hP q hq).1.odd_of_ne_two (by have := (hP q hq).2.1; omega)
  have no_child_case (v : ℕ) (hv : v ∈ P) (hvl : v < 16000)
      (hn : ∀ q ∈ P, ¬ q ∣ v + 1) : Root v := by
    obtain ⟨k, j, hij⟩ := two_pow_mul_pow_of_odd_primes_eq
      (M := v + 1) (z := 11) (by omega) (by
        intro q hq hq2 hd
        rcases hClosed v hv q hq hd with rfl | rfl | hqP
        · contradiction
        · rfl
        · exact False.elim (hn q hqP hd))
    have hh := from_table (hP v hv).1 (hP v hv).2.1 hvl (hP v hv).2.2
      (d := 1) ⟨0, by decide⟩ (by simpa only [mul_one] using hij)
    rcases hh with h | h
    · exact h.2
    · omega
  have lower (v : ℕ) (hv : v ∈ P) : 127 ≤ v := by
    by_contra! hlt
    have hr := no_child_case v hv (by omega) (by
      intro q hq hd
      have hle := twice_le (two_dvd v hv) (odd_mem q hq) hd
      have hqlo := (hP q hq).2.1
      omega)
    unfold Root at hr
    omega
  have only_child (v q r : ℕ) (hv : v ∈ P) (hvl : v < 16000)
      (hq : q ∈ P) (hr : r ∈ P) (hdq : q ∣ v + 1) (hdr : r ∣ v + 1) : q = r := by
    by_contra hne
    have hcop := (hP q hq).1.coprime_iff_not_dvd.mpr (fun h =>
      hne (((hP r hr).1.eq_one_or_self_of_dvd q h).resolve_left (hP q hq).1.ne_one))
    have hle := twice_le (two_dvd v hv) ((odd_mem q hq).mul (odd_mem r hr))
      (hcop.mul_dvd_of_dvd_of_dvd hdq hdr)
    have hql := lower q hq
    have hrl := lower r hr
    have hprod : 127 * 127 ≤ q * r := Nat.mul_le_mul hql hrl
    omega
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hn : ∀ q ∈ P, ¬ q ∣ p + 1
    · exact Or.inl ⟨no_child_case p hp hhi hn, hn⟩
    push Not at hn
    obtain ⟨q, hq, hqd⟩ := hn
    have hqp : q < p := by
      have := twice_le (two_dvd p hp) (odd_mem q hq) hqd
      have := lower q hq
      omega
    have hqI : ∃ i, multiplier i = q := by
      rcases ih q hqp hq (by omega) with h | h
      · rcases h.1 with rfl | rfl | rfl | rfl | rfl
        · exact ⟨1, by decide⟩
        · exact ⟨2, by decide⟩
        · exact ⟨3, by decide⟩
        · exact ⟨5, by decide⟩
        · exact ⟨6, by decide⟩
      · obtain rfl := h.1
        exact ⟨4, by decide⟩
    obtain ⟨t, ht⟩ := hqd
    have ht0 : t ≠ 0 := by rintro rfl; simp at ht
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq
      (M := t) (z := 11) ht0 (by
        intro r hr hr2 hrd
        have hrd' : r ∣ p + 1 := by rw [ht]; exact hrd.mul_left q
        rcases hClosed p hp r hr hrd' with rfl | rfl | hrP
        · contradiction
        · rfl
        · have he := only_child p q r hp hhi hq hrP ⟨t, ht⟩ hrd'
          subst r
          apply False.elim
          apply hSquare p hp q hq
          rw [ht]
          exact mul_dvd_mul_left q hrd)
    have heq : p + 1 = 2 ^ k * 11 ^ j * q := by rw [ht, hkj, mul_comm q]
    rcases from_table (hP p hp).1 (hP p hp).2.1 hhi (hP p hp).2.2 hqI heq with h | h
    · have := lower q hq
      omega
    · refine Or.inr ⟨h.2, h.1 ▸ hq, ?_⟩
      intro r hr hrd
      exact (only_child p q r hp hhi hq hr ⟨t, ht⟩ hrd).symm.trans h.1

end ElevenSmall


/- Bounds for the product of weights of large leaves in the repeated-11 case. -/

namespace ElevenTail

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (geom_bound zleaf_bound two_pow_mul_pow_of_odd_primes_eq)

private theorem dyadic_fiber (Q : Finset ℕ) {u : ℕ} (hu : 4 ≤ u)
    (hQ : ∀ q ∈ Q, ∃ r : ℕ, q + 1 = u * 4 ^ r) :
    (∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1))) ≤ (u : ℚ) / ((u : ℚ) - 3) := by
  classical
  choose! R hR using hQ
  let f (r : ℕ) : ℚ := (u : ℚ) * 4 ^ r / ((u : ℚ) * 4 ^ r - 2)
  have hinj : Set.InjOn R (↑Q : Set ℕ) := by
    intro x hx y hy he
    have h := hR x hx
    rw [he, ← hR y hy] at h
    omega
  calc
    (∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1))) = ∏ q ∈ Q, f (R q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have he : (q : ℚ) + 1 = (u : ℚ) * 4 ^ R q := by exact_mod_cast hR q hq
      simp only [f, ← he]
      congr 1
      ring
    _ = ∏ r ∈ Q.image R, f r := by rw [Finset.prod_image hinj]
    _ ≤ (u : ℚ) / ((u : ℚ) - 3) := by
      have h := geom_bound (z := 4) (c := 2) (v := u) (by decide) (Q.image R).card
        (Q.image R) 0 rfl (by simpa using hu) (fun _ _ => Nat.zero_le _)
      simpa [f, show (2 : ℚ) + 1 = 3 by norm_num] using h

private def firstExp : ℕ → ℕ
  | 0 => 15
  | 1 => 12
  | 2 => 9
  | 3 => 4
  | _ => 1

private def start (j : ℕ) : ℕ := 2 ^ firstExp j * 11 ^ j

private theorem shift_exponent {q k j : ℕ} (hq : 16000 ≤ q) (hj : j < 5)
    (hk : 1 ≤ k) (hodd : Odd (k + j)) (he : q + 1 = 2 ^ k * 11 ^ j) :
    ∃ r : ℕ, q + 1 = start j * 4 ^ r := by
  have hp : Odd (firstExp j + j) := by
    interval_cases j <;> decide
  have hsmall : 2 ^ (firstExp j - 2) * 11 ^ j < 16001 := by
    interval_cases j <;> decide
  have ho := Nat.odd_iff.mp hodd
  have hop := Nat.odd_iff.mp hp
  have hge : firstExp j ≤ k := by
    by_contra! hlt
    have hk' : k ≤ firstExp j - 2 := by omega
    have hle := Nat.mul_le_mul_right (11 ^ j)
      (Nat.pow_le_pow_right (by decide : 0 < 2) hk')
    omega
  obtain ⟨r, hr⟩ : ∃ r : ℕ, k = firstExp j + 2 * r :=
    ⟨(k - firstExp j) / 2, by omega⟩
  refine ⟨r, ?_⟩
  rw [he, hr, pow_add, pow_mul]
  change 2 ^ firstExp j * 4 ^ r * 11 ^ j = 2 ^ firstExp j * 11 ^ j * 4 ^ r
  ac_rfl

private def weight (j : ℕ) : ℚ :=
  if j < 5 then (start j : ℚ) / ((start j : ℚ) - 3)
  else (11 : ℚ) ^ 5 / ((11 : ℚ) ^ 5 - 3)

/-- Product bound on every finite collection of large repeated-11 leaves.
The parity constraint comes from the supplied primes being 1 modulo 3. -/
theorem large_leaf_bound (L : Finset ℕ)
    (hL : ∀ p ∈ L, 16000 ≤ p ∧ ∃ k j : ℕ, 1 ≤ k ∧ Odd (k+j) ∧ p+1 = 2^k*11^j) :
    (∏ p ∈ L, ((p : ℚ)+1)/((p : ℚ)-1)) ≤ 100047 / 100000 := by
  classical
  choose! K J hKJ using (fun p (hp : p ∈ L) => (hL p hp).2)
  let g (p : ℕ) : ℕ := min (J p) 5
  have hg : ∀ q ∈ L, g q ∈ Finset.range 6 := by
    intro q hq
    simp only [Finset.mem_range, g]
    omega
  rw [← Finset.prod_fiberwise_of_maps_to (g := g) (t := Finset.range 6) hg]
  refine (Finset.prod_le_prod (g := weight) (fun j _ => Finset.prod_nonneg fun q hq => ?_) (fun j hj => ?_)).trans ?_
  · have hq' := (hL q (Finset.mem_filter.mp hq).1).1
    have h : (16000 : ℚ) ≤ q := by exact_mod_cast hq'
    exact div_nonneg (by positivity) (by linarith)
  · by_cases hj' : j < 5
    · have hstart : 4 ≤ start j := by interval_cases j <;> decide
      simp only [weight, if_pos hj']
      apply dyadic_fiber _ hstart
      intro q hq
      obtain ⟨hqL, heq⟩ := Finset.mem_filter.mp hq
      have heq' : J q = j := by dsimp [g] at heq; omega
      obtain ⟨hk, hodd, he⟩ := hKJ q hqL
      rw [heq'] at hodd he
      exact shift_exponent (hL q hqL).1 hj' hk hodd he
    · simp only [weight, if_neg hj']
      apply zleaf_bound (by decide : 4 ≤ 11) 5 (by decide)
      intro q hq
      obtain ⟨hqL, heq⟩ := Finset.mem_filter.mp hq
      have hJ : 5 ≤ J q := by dsimp [g] at heq; omega
      exact ⟨K q, J q, (hKJ q hqL).1, hJ, (hKJ q hqL).2.2⟩
  · norm_num [Finset.prod_range_succ, weight, start, firstExp]

/-- The form-based bound with the usual simple-prime and leaf hypotheses. -/
theorem large_leaf_bound_of_prime_children (L : Finset ℕ)
    (hL : ∀ p ∈ L, p.Prime ∧ 16000 ≤ p ∧ p % 3 = 1)
    (hleaf : ∀ p ∈ L, ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 → q = 11) :
    (∏ p ∈ L, ((p : ℚ)+1)/((p : ℚ)-1)) ≤ 100047 / 100000 := by
  apply large_leaf_bound L
  intro p hp
  obtain ⟨hprime, hlarge, hmod⟩ := hL p hp
  obtain ⟨k, j, he⟩ := two_pow_mul_pow_of_odd_primes_eq
    (M := p + 1) (z := 11) (by omega) (hleaf p hp)
  have hk : 1 ≤ k := by
    by_contra! hz
    have heven := Nat.odd_iff.mp (hprime.odd_of_ne_two (by omega))
    have hpow : Odd ((11 : ℕ) ^ j) := (by decide : Odd (11 : ℕ)).pow
    have hodd := Nat.odd_iff.mp hpow
    rw [show k = 0 by omega, pow_zero, one_mul] at he
    omega
  have hmod' : p + 1 ≡ 2 ^ (k+j) [MOD 3] := by
    rw [he, pow_add]
    exact (Nat.ModEq.refl _).mul ((show (11 : ℕ) ≡ 2 [MOD 3] by decide).pow j)
  refine ⟨hlarge, k, j, hk, ?_, he⟩
  by_contra hnot
  have hev : Even (k+j) := by
    rw [Nat.odd_iff] at hnot
    rw [Nat.even_iff]
    omega
  obtain ⟨t, ht⟩ := hev
  have hx : (2 : ℕ) ^ (k+j) ≡ 1 [MOD 3] := by
    rw [ht, ← two_mul, pow_mul]
    simpa using (show (4 : ℕ) ≡ 1 [MOD 3] by decide).pow t
  have hbad := hmod'.trans hx
  change (p + 1) % 3 = 1 % 3 at hbad
  omega

end ElevenTail



/- Abundancy bound in the repeated-11 branch when the binary seed contains 13. -/

namespace ElevenBranch

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen B_anti one_add_le_B two_pow_mul_pow_of_odd_primes_eq
    kernel_balance_one prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 lower_kill table_close kk_le balance_q)

private def abundance (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
private def hull (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5
  else if p = 5 then 6 / 5
  else if p = 7 then 16 / 13
  else if p = 13 then 14 / 13
  else if p = 127 ∨ p = 241 ∨ p = 1933 then abundance p * hull 16000
  else if p = 967 then abundance p * abundance 1933 * hull 16000
  else hull p

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) :
    abundance p ≤ weight p ∧ weight p ≤ hull p := by
  unfold weight
  split_ifs with h3 h5 h7 h13 hsmall h967
  · subst p; norm_num [abundance, hull]
  · subst p; norm_num [abundance, hull]
  · subst p; norm_num [abundance, hull]
  · subst p; norm_num [abundance, hull]
  · rcases hsmall with rfl | rfl | rfl <;> norm_num [abundance, hull]
  · subst p; norm_num [abundance, hull]
  · exact ⟨one_add_le_B hp, le_rfl⟩

private theorem fixed_mass :
    (∏ p ∈ ({3, 5, 7, 13} : Finset ℕ), (1 + 1 / (p : ℚ))) = 128 / 65 := by
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  norm_num

private theorem classify_mod3 {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3)
    (hnot : ¬ 3 ∣ p + 1) : p % 3 = 1 := by
  have hn : ¬ 3 ∣ p := by
    intro h
    exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  omega

private theorem thirteen_seed {a : ℕ} (h : a % 12 = 6) : 13 ∣ 2 ^ a + 1 := by
  simpa [add_comm (1 : ℕ)] using
    (by decide : 13 ∣ 1 + (2 : ℕ) ^ 6).trans (one_add_pow_dvd_of_odd_mul (z := 2) h)

private theorem large_leaf_shape {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h3 : p % 3 = 1)
    (hleaf : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 → q ∈ ({11} : Finset ℕ)) :
    ∃ k j : ℕ, 1 ≤ k ∧ Odd (k + j) ∧ p + 1 = 2 ^ k * 11 ^ j := by
  obtain ⟨k, j, heq⟩ := two_pow_mul_pow_of_odd_primes_eq (z := 11) (by omega : p + 1 ≠ 0)
    (fun q hq hq2 hd => Finset.mem_singleton.mp (hleaf q hq hq2 hd))
  have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hk : 1 ≤ k := by
    by_contra! h
    have hk0 : k = 0 := by omega
    have ho : (11 ^ j : ℕ) % 2 = 1 := by simp [Nat.pow_mod]
    rw [hk0, pow_zero, one_mul] at heq
    omega
  have hpow : (2 ^ (k + j) : ℕ) % 3 = 2 := by
    have h := congrArg (fun n : ℕ => n % 3) heq
    rw [Nat.mul_mod, Nat.pow_mod 11, show 11 % 3 = 2 by decide] at h
    rw [pow_add, Nat.mul_mod]
    omega
  have hodd : Odd (k + j) := by
    by_contra h
    have hev : Even (k + j) := Nat.not_odd_iff_even.mp h
    obtain ⟨t, ht⟩ := hev
    have hcast : (2 : ℕ) ^ (t + t) % 3 = 1 := by
      rw [← two_mul, pow_mul, Nat.pow_mod]
      norm_num
    rw [ht, hcast] at hpow
    omega
  exact ⟨k, j, hk, hodd, heq⟩

variable
  (smallCert :
    ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime ∧ 64 < p ∧ p % 3 = 1) →
      (∀ p ∈ Q, ∀ q, q.Prime → q ∣ p + 1 → q = 2 ∨ q = 11 ∨ q ∈ Q) →
      (∀ p ∈ Q, ∀ q ∈ Q, ¬ q * q ∣ p + 1) →
      ∀ p ∈ Q, p < 16000 →
        (p ∈ ({127, 241, 967, 5323, 8191} : Finset ℕ) ∧ ∀ q ∈ Q, ¬ q ∣ p + 1) ∨
        (p = 1933 ∧ ∀ q ∈ Q, q ∣ p + 1 ↔ q = 967))
  (tailCert :
    ∀ (L : Finset ℕ),
      (∀ p ∈ L, 16000 ≤ p ∧ ∃ k j : ℕ, 1 ≤ k ∧ Odd (k + j) ∧ p + 1 = 2 ^ k * 11 ^ j) →
      (∏ p ∈ L, ((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ 100047 / 100000)

include smallCert tailCert in
set_option maxRecDepth 10000 in
/-- With 13 already supplied by the binary source, the remaining simple support
has too little unitary abundancy. -/
theorem binary_thirteen_impossible {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ a + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 11 ^ e * ∏ p ∈ P, p)
    (ha : 18 ≤ a) (he : 32 ≤ e) (ha4 : a % 4 = 2) (ha12 : a % 12 = 6) : False := by
  classical
  have h11 : Nat.Prime 11 := by decide
  have hK := prime_dvd_prime_pow (e := e) h11
  obtain ⟨child, seed, unique, seed_owns, _, noSquare, _, _⟩ := facts hP hK balance
  obtain ⟨h3P, h5P, no5, only5⟩ := setup5 hP h11 (by decide) balance ha4
  have h13seed := thirteen_seed ha12
  have h13P : 13 ∈ P := seed 13 (by decide) (by decide) (by decide) h13seed
  have h7P : 7 ∈ P := child 7 (by decide) (by decide) (by decide) 13 h13P (by decide)
  have only13 (p : ℕ) (hp : p ∈ P) (hd : 7 ∣ p + 1) : p = 13 :=
    unique 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)
  have no13 (p : ℕ) (hp : p ∈ P) : ¬ 13 ∣ p + 1 :=
    seed_owns 13 (by decide) (by decide) (by decide) h13seed p hp
  let fixed : Finset ℕ := {3, 5, 7, 13}
  have hfixed : fixed ⊆ P := by
    intro p hp
    simp [fixed] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  let Q := P \ fixed
  have hsub : Q ⊆ P := fun _ hp => (Finset.mem_sdiff.mp hp).1
  have memQ (p : ℕ) (hp : p ∈ P) (h3 : p ≠ 3) (h5 : p ≠ 5)
      (h7 : p ≠ 7) (h13 : p ≠ 13) : p ∈ Q :=
    Finset.mem_sdiff.mpr ⟨hp, by simp [fixed, h3, h5, h7, h13]⟩
  have hQ (p : ℕ) (hp : p ∈ Q) : p.Prime ∧ 64 < p ∧ p % 3 = 1 := by
    obtain ⟨hpP, hpF⟩ := Finset.mem_sdiff.mp hp
    have hp3 : p ≠ 3 := by intro h; apply hpF; simp [fixed, h]
    have hp5 : p ≠ 5 := by intro h; apply hpF; simp [fixed, h]
    refine ⟨(hP p hpP).1, ?_, classify_mod3 (hP p hpP).1 hp3
      (fun h => hp5 (only5 p hpP h))⟩
    by_contra! hs
    have hr : (0 : ℚ) < p := by exact_mod_cast (hP p hpP).1.pos
    have hpr : (p : ℚ) ≤ 64 := by exact_mod_cast hs
    have hinv := one_div_le_one_div_of_le hr hpr
    refine lower_kill hP h11 balance (S := insert p fixed)
      (Finset.insert_subset_iff.mpr ⟨hpP, hfixed⟩) ?_
    rw [Finset.prod_insert hpF]
    have hnum : ∏ x ∈ fixed, (1 + 1 / (x : ℚ)) = 128 / 65 := fixed_mass
    rw [hnum]
    linarith
  have hClosed (p : ℕ) (hp : p ∈ Q) (q : ℕ) (hq : q.Prime) (hd : q ∣ p + 1) :
      q = 2 ∨ q = 11 ∨ q ∈ Q := by
    by_cases hq2 : q = 2
    · exact Or.inl hq2
    by_cases hq11 : q = 11
    · exact Or.inr (Or.inl hq11)
    have hpP := hsub hp
    have hpFixed := (Finset.mem_sdiff.mp hp).2
    have hqP := child q hq hq2 (by simpa using hq11) p hpP hd
    refine Or.inr (Or.inr (memQ q hqP ?_ ?_ ?_ ?_))
    · rintro rfl; exact hpFixed (by simp [fixed, only5 p hpP hd])
    · rintro rfl; exact no5 p hpP hd
    · rintro rfl; exact hpFixed (by simp [fixed, only13 p hpP hd])
    · rintro rfl; exact no13 p hpP hd
  have hSquare (p : ℕ) (hp : p ∈ Q) (q : ℕ) (hq : q ∈ Q) : ¬ q * q ∣ p + 1 := by
    have hq2 := (hP q (hsub hq)).2
    have hq11 : q ≠ 11 := by have := (hQ q hq).2.1; omega
    exact noSquare q (hQ q hq).1 hq2 (by simpa using hq11) p (hsub hp)
  have small (p : ℕ) (hp : p ∈ Q) (hl : p < 16000) :=
    smallCert Q hQ hClosed hSquare p hp hl
  have hB (p : ℕ) (hp : p ∈ P) := weight_bounds (hP p hp).1.two_le
  have special_step (p c : ℕ) (hp : p ∈ P) (hc : c ∈ P) (hd : c ∣ p + 1)
      (hneq : weight c ≠ hull c) : abundance c * weight p ≤ weight c := by
    by_cases hc3 : c = 3
    · subst c
      rw [only5 p hp hd]
      norm_num [weight, abundance]
    by_cases hc5 : c = 5
    · subst c
      exact (no5 p hp hd).elim
    by_cases hc7 : c = 7
    · subst c
      rw [only13 p hp hd]
      norm_num [weight, abundance]
    by_cases hc13 : c = 13
    · subst c
      exact (no13 p hp hd).elim
    have hcQ := memQ c hc hc3 hc5 hc7 hc13
    have hcases : c = 127 ∨ c = 241 ∨ c = 1933 ∨ c = 967 := by
      by_contra! h
      exact hneq (by simp [weight, hc3, hc5, hc7, hc13, h.1, h.2.1, h.2.2.1, h.2.2.2])
    by_cases hlarge : 16000 ≤ p
    · have hb := (hB p hp).2.trans (B_anti (by decide : 2 ≤ 16000) hlarge)
      have hz : (0 : ℚ) ≤ abundance c := by unfold abundance; positivity
      refine (mul_le_mul_of_nonneg_left hb hz).trans ?_
      rcases hcases with rfl | rfl | rfl | rfl <;> norm_num [weight, abundance, hull]
    · have hcLarge := (hQ c hcQ).2.1
      have hpQ : p ∈ Q := memQ p hp
        (by rintro rfl; have := Nat.le_of_dvd (by decide : 0 < 3+1) hd; omega)
        (by rintro rfl; have := Nat.le_of_dvd (by decide : 0 < 5+1) hd; omega)
        (by rintro rfl; have := Nat.le_of_dvd (by decide : 0 < 7+1) hd; omega)
        (by rintro rfl; have := Nat.le_of_dvd (by decide : 0 < 13+1) hd; omega)
      rcases small p hpQ (by omega) with ⟨_, hn⟩ | ⟨rfl, hs⟩
      · exact (hn c hcQ hd).elim
      · obtain rfl := (hs c hcQ).mp hd
        norm_num [weight, abundance, hull]
  obtain ⟨L, hLP, hleaf, hmain⟩ := master_gen hP hK (by positivity) balance weight
    (fun p hp => hB p hp) (fun p hp c hc hd _ hn => special_step p c hp hc hd hn)
  let low := L.filter (fun p => p < 16000)
  let high := L.filter (fun p => ¬ p < 16000)
  let roots : Finset ℕ := {3, 7, 127, 241, 967, 5323, 8191}
  have hRoots : ∏ p ∈ roots, weight p =
      342886220842197344238086127616 / 171610268204461357590119830575 := by
    dsimp [roots]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num [weight, abundance, hull]
  have hlo : low ⊆ roots := by
    intro p hp
    have ⟨hpL, hlt⟩ := Finset.mem_filter.mp hp
    have hpP := hLP hpL
    obtain hf | hf := em (p ∈ fixed)
    · simp [fixed] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · decide
      · specialize hleaf 5 hpL 3 (by decide) (by decide) (by decide)
        norm_num at hleaf
      · decide
      · specialize hleaf 13 hpL 7 (by decide) (by decide) (by decide)
        norm_num at hleaf
    · have hpQ := Finset.mem_sdiff.mpr ⟨hpP, hf⟩
      rcases small p hpQ hlt with ⟨hm, _⟩ | ⟨rfl, _⟩
      · simp [roots] at hm ⊢
        tauto
      · specialize hleaf 1933 hpL 967 (by norm_num) (by decide) (by decide)
        norm_num at hleaf
  have hLow : ∏ p ∈ low, weight p ≤ ∏ p ∈ roots, weight p := by
    apply Finset.prod_le_prod_of_subset_of_one_le hlo
    · intro p hp
      have := (hB p (hLP (Finset.mem_filter.mp hp).1)).1
      unfold abundance at this
      have hr : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith
    · intro p hp _
      simp [roots] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [weight, abundance, hull]
  have hshape (p : ℕ) (hp : p ∈ high) :
      16000 ≤ p ∧ ∃ k j : ℕ, 1 ≤ k ∧ Odd (k+j) ∧ p+1 = 2^k * 11^j := by
    obtain ⟨hpL, hn⟩ := Finset.mem_filter.mp hp
    have hpP := hLP hpL
    have hlarge : 16000 ≤ p := by omega
    have hp3 := classify_mod3 (hP p hpP).1 (by omega)
      (fun hd => by have := only5 p hpP hd; omega)
    exact ⟨hlarge, large_leaf_shape (hP p hpP).1 (hP p hpP).2 hp3 (hleaf p hpL)⟩
  have hHigh : ∏ p ∈ high, weight p ≤ 100047 / 100000 := by
    refine le_trans (Finset.prod_le_prod ?_ ?_) (tailCert high hshape)
    · intro p hp
      have := (hB p (hLP (Finset.mem_filter.mp hp).1)).1
      unfold abundance at this
      have hr : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith
    · exact fun p hp => (hB p (hLP (Finset.mem_filter.mp hp).1)).2
  have hprod : ∏ p ∈ L, weight p ≤ (∏ p ∈ roots, weight p) * (100047 / 100000) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun p => p < 16000) weight]
    refine mul_le_mul hLow hHigh ?_ ?_
    · apply Finset.prod_nonneg
      intro p hp
      have := (hB p (hLP (Finset.mem_filter.mp hp).1)).1
      unfold abundance at this
      have hr : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith
    · rw [hRoots]
      norm_num
  have hratio : (0 : ℚ) ≤ ((1 + 11 ^ e : ℕ) : ℚ) / ((11 ^ e : ℕ) : ℚ) := by positivity
  have hn : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ a) *
      (((1 + 11 ^ e : ℕ) : ℚ) / ((11 ^ e : ℕ) : ℚ)) *
      ((∏ p ∈ roots, weight p) * (100047 / 100000)) :=
    hmain.trans (mul_le_mul_of_nonneg_left hprod (mul_nonneg (by positivity) hratio))
  refine table_close ha hn hratio (kk_le (by decide) (le_rfl : 11 ≤ 11) he)
    ?_ (by norm_num) le_rfl ?_
  · rw [hRoots]
    norm_num
  · rw [hRoots]
    norm_num

/-- At a=6, the four forced simple primes and 2 already contribute
the full ratio 2, before including the repeated prime. -/
private theorem six_impossible {e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ 6 + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (6 + 1) * 11 ^ e * ∏ p ∈ P, p) : False := by
  classical
  have hz : Nat.Prime 11 := by decide
  have ⟨h3, h5, _, _⟩ := setup5 hP hz (by decide) balance (by decide)
  have ⟨child, seed, _, _, _, _, _, _⟩ := facts hP (prime_dvd_prime_pow (e := e) hz) balance
  have h13 : 13 ∈ P := seed 13 (by decide) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := child 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  let F : Finset ℕ := {3, 5, 7, 13}
  have hF : F ⊆ P := by
    intro q hq
    simp [F] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> assumption
  have hm : (128 / 65 : ℚ) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := by
    have hEq : ∏ p ∈ F, (1 + 1 / (p : ℚ)) = 128 / 65 := fixed_mass
    rw [← hEq]
    exact Finset.prod_le_prod_of_subset_of_one_le hF
      (fun p _ => by positivity)
      (fun p _ _ => by
        have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
        linarith)
  let ratio : ℚ := ((1 + 11 ^ e : ℕ) : ℚ) / ((11 ^ e : ℕ) : ℚ)
  have hr : 1 < ratio := by
    have hzq : (0 : ℚ) < ((11 ^ e : ℕ) : ℚ) := by positivity
    unfold ratio
    rw [lt_div_iff₀ hzq, Nat.cast_add, Nat.cast_one]
    linarith
  have hbal : (65 / 64 : ℚ) * ratio * (∏ p ∈ P, (1 + 1 / (p : ℚ))) = 2 := by
    have h := balance_q hP (show 0 < (11 : ℕ) ^ e by positivity) balance
    norm_num [ratio] at h ⊢
    exact h
  have hle : (65 / 64 : ℚ) * ratio * (128 / 65) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hm (mul_nonneg (by norm_num) (le_trans (by norm_num) hr.le))).trans hbal.le
  nlinarith only [hr, hle]

include smallCert tailCert in
/-- In the repeated-11 case, 13 cannot be a binary seed. -/
theorem no_thirteen_seed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 32 = 0)
    (ha4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n % 12 ≠ 6 := by
  intro hm
  obtain ⟨h11n, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have h11pf := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 11), h11n, hn.2.ne'⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one hn h11pf (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  by_cases ha : 18 ≤ padicValNat 2 n
  · have h11pos : n.factorization 11 ≠ 0 :=
      (Nat.Prime.factorization_pos_of_dvd (by decide : Nat.Prime 11) hn.2.ne' h11n).ne'
    exact binary_thirteen_impossible smallCert tailCert hP balance ha (by omega) ha4 hm
  · have ha6 : padicValNat 2 n = 6 := by omega
    rw [ha6] at balance
    exact six_impossible hP balance

end ElevenBranch

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R1

/-- Bound the branch where the binary exponent is 2 modulo 12. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 12 = 2 →
    padicValNat 2 n ≤ A

/-- Bound the branch where the binary exponent is 10 modulo 12. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 12 = 10 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hs he h20 h28 h4
  have h6 := ElevenBranch.no_thirteen_seed
    (smallCert := by
      intro Q hQ hClosed hSquare p hp hlt
      rcases ElevenSmall.classify Q hQ hClosed hSquare p hp hlt with ⟨hR, h⟩ | ⟨rfl, _, h⟩
      · exact Or.inl ⟨by simpa [ElevenSmall.Root] using hR, h⟩
      · exact Or.inr ⟨rfl, fun q hq => ⟨h q hq, by rintro rfl; decide⟩⟩)
    ElevenTail.large_leaf_bound hn hs he h4
  have hclasses : padicValNat 2 n % 12 = 2 ∨ padicValNat 2 n % 12 = 10 := by omega
  rcases hclasses with h | h
  · exact (hA n hn hs he h20 h28 h).trans (le_max_left _ _)
  · exact (hB n hn hs he h20 h28 h).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R1
