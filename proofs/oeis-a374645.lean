import OMAStatements.S_oeis_a374645

-- Problem: A374645: a(1) = 1, a(2) = 6, a(3) = 2; for n > 3, a(n) is the smallest unused positive number that is coprime to a(n-1) but has a common fa
-- Upstream: formal-conjectures statements/oeis-a374645.lean:0 (declaration OMA.S_oeis_a374645.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_oeis_a374645

private def candidates (N : ℕ) : Set ℕ :=
  {m | 1 ≤ m ∧ m ∉ tab N ∧ Ok (tab N) m}

private noncomputable def pick (N : ℕ) : ℕ := sInf (candidates N)

private noncomputable def last (N : ℕ) : ℕ := (tab N).getLastD 0

private theorem tab_step (N : ℕ) : tab (N + 1) = tab N ++ [pick N] := rfl

private theorem last_step (N : ℕ) : last (N + 1) = pick N := by
  simp [last, tab_step]

private theorem drop_step (N : ℕ) : (tab (N + 1)).dropLast = tab N := by
  rw [tab_step, List.dropLast_concat]

private theorem tab_prefix {N K : ℕ} (h : N ≤ K) : tab N <+: tab K := by
  induction K, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ K h ih =>
    rw [tab_step]
    exact ih.trans (List.prefix_append _ _)

private theorem last_mem (N : ℕ) : last N ∈ tab N := by
  cases N with
  | zero => decide
  | succ N => simp [last_step, tab_step]

private theorem gcd_gt_one {p x y : ℕ} (hp : Nat.Prime p) (hx : p ∣ x)
    (hy : p ∣ y) (hy0 : 0 < y) : 1 < Nat.gcd x y :=
  hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right x hy0) (Nat.dvd_gcd hx hy))

private theorem prime_of_gcd {x y : ℕ} (h : 1 < Nat.gcd x y) :
    ∃ p, Nat.Prime p ∧ p ∣ x ∧ p ∣ y := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd x y ≠ 1)
  exact ⟨p, hp, hd.trans (Nat.gcd_dvd_left ..), hd.trans (Nat.gcd_dvd_right ..)⟩

private theorem coprime_not_common {x y p : ℕ} (hc : Nat.Coprime x y)
    (hp : Nat.Prime p) (hx : p ∣ x) : ¬ p ∣ y := by
  intro hy
  have hd := Nat.dvd_gcd hx hy
  rw [hc.gcd_eq_one] at hd
  exact hp.not_dvd_one hd

private theorem power_above (N p : ℕ) (hp : Nat.Prime p) :
    ∃ k : ℕ, k ≠ 0 ∧ (tab N).sum < p ^ k := by
  refine ⟨(tab N).sum + 1, by omega, ?_⟩
  exact (Nat.lt_succ_self _).trans (Nat.lt_pow_self hp.one_lt)

private theorem candidates_nonempty {N : ℕ}
    (htab : ∀ t ∈ tab N, 0 < t)
    (hprime : ∃ t ∈ (tab N).dropLast, 1 < Nat.gcd t (last N) ∧
        ∃ p, Nat.Prime p ∧ p ∣ t ∧ ¬ p ∣ last N) :
    (candidates N).Nonempty := by
  obtain ⟨t, ht, hg, p, hp, hpt, hpn⟩ := hprime
  obtain ⟨k, hk, hlarge⟩ := power_above N p hp
  refine ⟨p ^ k, Nat.pow_pos hp.pos, fun hm => ?_, ?_⟩
  · exact (not_lt_of_ge (List.le_sum_of_mem hm)) hlarge
  · exact ⟨(hp.coprime_iff_not_dvd.mpr hpn).symm.pow_right _, t, ht, hg,
      gcd_gt_one hp (dvd_pow_self p hk) hpt (htab t (List.dropLast_subset _ ht))⟩

-- The witness for the previous choice supplies a prime coprime to the new last term.
private theorem good_state (N : ℕ) :
    (∀ t ∈ tab N, 0 < t) ∧
    ∃ t ∈ (tab N).dropLast, 1 < Nat.gcd t (last N) ∧
      ∃ p, Nat.Prime p ∧ p ∣ t ∧ ¬ p ∣ last N := by
  induction N with
  | zero =>
    refine ⟨?_, 6, by decide, by decide, 3, Nat.prime_three, by decide, by decide⟩
    intro t ht
    change t ∈ [1, 6, 2] at ht
    simp at ht
    omega
  | succ N ih =>
    have hpick := Nat.sInf_mem (candidates_nonempty ih.1 ih.2)
    obtain ⟨hpos, _, hc, t, ht, hg, hgt⟩ := hpick
    obtain ⟨p, hp, hpt, hpl⟩ := prime_of_gcd hg
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [tab_step, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact ih.1 _ hx
      · exact hpos
    · rw [drop_step, last_step]
      exact ⟨t, List.dropLast_subset _ ht, Nat.gcd_comm _ _ ▸ hgt,
        p, hp, hpt, coprime_not_common hc hp hpl⟩

private theorem pick_good (N : ℕ) : pick N ∈ candidates N :=
  Nat.sInf_mem (candidates_nonempty (good_state N).1 (good_state N).2)

private theorem pick_prime_witness (N : ℕ) :
    ∃ t ∈ (tab N).dropLast, 1 < Nat.gcd t (last N) ∧
      ∃ p, Nat.Prime p ∧ p ∣ pick N ∧ p ∣ t := by
  obtain ⟨t, ht, htl, hp⟩ := (pick_good N).2.2.2
  exact ⟨t, ht, htl, prime_of_gcd hp⟩

private theorem eligible {N m t p : ℕ} (hc : Nat.Coprime (last N) m)
    (ht : t ∈ (tab N).dropLast) (htl : 1 < Nat.gcd t (last N))
    (hp : Nat.Prime p) (hpm : p ∣ m) (hpt : p ∣ t) : Ok (tab N) m :=
  ⟨hc, t, ht, htl, gcd_gt_one hp hpm hpt ((good_state N).1 _ (List.dropLast_subset _ ht))⟩

private theorem pick_le {N m : ℕ} (hm : 0 < m) (hf : m ∉ tab N)
    (ho : Ok (tab N) m) : pick N ≤ m :=
  Nat.sInf_le (show m ∈ candidates N from ⟨hm, hf, ho⟩)

private theorem pick_mem (N : ℕ) : pick N ∈ tab (N + 1) := by
  simp [tab_step]

private theorem pick_injective : Function.Injective pick := by
  have ne {i j : ℕ} (hij : i < j) : pick i ≠ pick j := by
    intro he
    exact (pick_good j).2.1 (he ▸ (tab_prefix hij).subset (pick_mem i))
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact (ne h he).elim
  · exact h
  · exact (ne h he.symm).elim

private theorem pick_eventually_gt (m : ℕ) : ∃ B, ∀ N ≥ B, m < pick N := by
  classical
  induction m with
  | zero => exact ⟨0, fun N _ => (pick_good N).1⟩
  | succ m ih =>
    obtain ⟨B, hB⟩ := ih
    by_cases h : ∃ K, pick K = m + 1
    · obtain ⟨K, hK⟩ := h
      refine ⟨max B (K + 1), fun N hN => ?_⟩
      have hlt := hB N ((le_max_left _ _).trans hN)
      have hne : pick N ≠ m + 1 := by
        intro he
        have he' := pick_injective (he.trans hK.symm)
        have hle := (le_max_right B (K + 1)).trans hN
        omega
      omega
    · refine ⟨B, fun N hN => ?_⟩
      have hlt := hB N hN
      have hne : pick N ≠ m + 1 := fun he => h ⟨N, he⟩
      omega

-- A fixed candidate beats all sufficiently late choices if it is still unused.
private theorem force_mem {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ B : ℕ, ∃ N ≥ B, Ok (tab N) m) : ∃ N, m ∈ tab N := by
  classical
  by_contra hn
  obtain ⟨B, hB⟩ := pick_eventually_gt m
  obtain ⟨N, hN, ho⟩ := h B
  have hc : m ∈ candidates N := ⟨hm, fun hx => hn ⟨N, hx⟩, ho⟩
  exact (Nat.not_le_of_gt (hB N hN)) (Nat.sInf_le hc)

private theorem witness_later {t J N : ℕ} (ht : t ∈ tab J) (h : J < N) :
    t ∈ (tab N).dropLast := by
  cases N with
  | zero => omega
  | succ N =>
    rw [drop_step]
    exact (tab_prefix (show J ≤ N by omega)).subset ht

private theorem later_last_of_mem {m B K : ℕ} (hf : m ∉ tab B) (hm : m ∈ tab K) :
    ∃ N > B, last N = m := by
  induction K with
  | zero => exact (hf ((tab_prefix (Nat.zero_le B)).subset hm)).elim
  | succ K ih =>
    rw [tab_step, List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact ih hm
    · have hk : B < K + 1 := by
        by_contra! h
        exact hf ((tab_prefix h).subset (hm ▸ pick_mem K))
      exact ⟨K + 1, hk, (last_step K).trans hm.symm⟩

private theorem tab_length (N : ℕ) : (tab N).length = N + 3 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [tab_step, ih]

private theorem tab_nodup (N : ℕ) : (tab N).Nodup := by
  induction N with
  | zero => decide
  | succ N ih =>
    rw [tab_step, List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy he
    simp only [List.mem_singleton] at hy
    exact (pick_good N).2.1 ((he.trans hy) ▸ hx)

private theorem getD_stable {N K i : ℕ} (h : N ≤ K) (hi : i < (tab N).length) :
    (tab N).getD i 0 = (tab K).getD i 0 := by
  rw [List.getD_eq_getElem _ _ hi,
    List.getD_eq_getElem _ _ (by simp only [tab_length] at hi ⊢; omega)]
  exact (tab_prefix h).getElem hi

private theorem a_eq_getD {n N : ℕ} (hi : n - 1 < (tab N).length) :
    a n = (tab N).getD (n - 1) 0 := by
  unfold a
  rcases le_total (n - 1) N with h | h
  · exact getD_stable h (by rw [tab_length]; omega)
  · exact (getD_stable h hi).symm


private def Seen (p N : ℕ) : Prop := ∃ x ∈ tab N, p ∣ x

private theorem seen_mono {p M N : ℕ} (hle : M ≤ N) (h : Seen p M) : Seen p N := by
  obtain ⟨x, hx, hp⟩ := h
  exact ⟨x, (tab_prefix hle).subset hx, hp⟩

private theorem first_pick_dvd {p J : ℕ} (hf : ¬ Seen p 0) (h : Seen p J) :
    ∃ N, ¬ Seen p N ∧ p ∣ pick N := by
  induction J with
  | zero => exact (hf h).elim
  | succ J ih =>
    by_cases hj : Seen p J
    · exact ih hj
    · obtain ⟨x, hx, hd⟩ := h
      rw [tab_step, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact (hj ⟨x, hx, hd⟩).elim
      · exact ⟨J, hj, hd⟩

private theorem unbounded_prime_divisors (D : ℕ) :
    ∃ p J, D < p ∧ Nat.Prime p ∧ Seen p J := by
  by_contra! h
  obtain ⟨q, hqD, hq⟩ := Nat.exists_infinite_primes (D + 1)
  have hqf (N : ℕ) : ¬ Seen q N := h q N (by omega) hq
  obtain ⟨N, hN⟩ := pick_eventually_gt (D * q)
  obtain ⟨t, ht, htl, p, hp, hpp, hpt⟩ := pick_prime_witness N
  have hle : p ≤ D := by
    by_contra! hlt
    exact h p N hlt hp ⟨t, List.dropLast_subset _ ht, hpt⟩
  have hcl := (pick_good N).2.2.1
  have hcp := hcl.coprime_dvd_right hpp
  have hcq := (hq.coprime_iff_not_dvd.mpr (fun hd => hqf N ⟨last N, last_mem N, hd⟩)).symm
  have hpos := Nat.mul_pos hp.pos hq.pos
  have hf : p * q ∉ tab N := fun hm => hqf N ⟨p * q, hm, dvd_mul_left q p⟩
  have hbound := pick_le hpos hf (eligible (hcp.mul_right hcq) ht htl hp (dvd_mul_right p q) hpt)
  exact (not_lt_of_ge (hbound.trans (Nat.mul_le_mul_right q hle))) (hN N le_rfl)

-- At the first appearance of a large new prime, an allegedly exhausted prime's
-- high power can replace it and give a smaller fresh candidate.
private theorem prime_recurs {p : ℕ} (hp : Nat.Prime p) (B : ℕ) :
    ∃ N ≥ B, p ∣ last N := by
  by_contra! h
  have old {N x : ℕ} (hx : x ∈ tab N) (hd : p ∣ x) : x ∈ tab B := by
    induction N with
    | zero => exact (tab_prefix (Nat.zero_le B)).subset hx
    | succ N ih =>
      by_cases hNB : N + 1 ≤ B
      · exact (tab_prefix hNB).subset hx
      · rw [tab_step, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact ih hx
        · exact (h (N + 1) (by omega) (by simpa only [last_step] using hd)).elim
  obtain ⟨k, hk, hlarge⟩ := power_above B p hp
  obtain ⟨q, J, hqD, hq, hqJ⟩ := unbounded_prime_divisors (max (tab B).sum (p ^ k))
  have hqOld : ¬ Seen q B := by
    rintro ⟨x, hx, hqx⟩
    have hqx' := Nat.le_of_dvd ((good_state B).1 _ hx) hqx
    exact (not_lt_of_ge (hqx'.trans (List.le_sum_of_mem hx)))
      ((le_max_left _ _).trans_lt hqD)
  obtain ⟨N, hf, hqpick⟩ :=
    first_pick_dvd (fun h0 => hqOld (seen_mono (Nat.zero_le B) h0)) hqJ
  have hBN : B ≤ N := by
    by_contra! hlt
    exact hqOld (seen_mono (by omega : N + 1 ≤ B) ⟨_, pick_mem N, hqpick⟩)
  obtain ⟨t, ht, htl, r, hr, hrpick, hrt⟩ := pick_prime_witness N
  have hrq : r ≠ q := by
    rintro rfl
    exact hf ⟨t, List.dropLast_subset _ ht, hrt⟩
  obtain ⟨d, hd⟩ := hqpick
  have hrd : r ∣ d := by
    rw [hd] at hrpick
    exact (hr.dvd_mul.mp hrpick).resolve_left (fun h => hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp h))
  have hdp : 0 < d := by
    have hpos := (pick_good N).1
    rw [hd] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  have hdvd : d ∣ pick N := hd ▸ dvd_mul_left d q
  have hc := (pick_good N).2.2.1.coprime_dvd_right hdvd
  have hcp := (hp.coprime_iff_not_dvd.mpr (h N hBN)).symm.pow_right k
  have hpd := dvd_pow_self p hk
  have hnew : d * p ^ k ∉ tab N := by
    intro hm
    have hmB := old hm (hpd.trans (dvd_mul_left _ _))
    have hs := List.le_sum_of_mem hmB
    exact (not_lt_of_ge ((Nat.le_mul_of_pos_left _ hdp).trans hs)) hlarge
  have hle := pick_le (Nat.mul_pos hdp (Nat.pow_pos hp.pos)) hnew
    (eligible (hc.mul_right hcp) ht htl hr (hrd.trans (dvd_mul_right _ _)) hrt)
  have hlt := Nat.mul_lt_mul_of_pos_right ((le_max_right _ _).trans_lt hqD) hdp
  rw [hd, Nat.mul_comm d (p ^ k)] at hle
  exact (not_lt_of_ge hle) hlt


private def Linked (p q : ℕ) : Prop := ∃ J t, t ∈ tab J ∧ p ∣ t ∧ q ∣ t

private theorem Linked.symm {p q : ℕ} (h : Linked p q) : Linked q p := by
  obtain ⟨J, t, ht, hp, hq⟩ := h
  exact ⟨J, t, ht, hq, hp⟩

private theorem link_two_three : Linked 2 3 :=
  ⟨0, 6, by simp [tab], by norm_num, by norm_num⟩

-- Every first appearance of a prime in the prefix is linked to a prime from an earlier
-- prefix, since the prime supplied by the witness already divides an earlier term.
private theorem prime_induction (P : ℕ → Prop) (h2 : P 2) (h3 : P 3)
    (step : ∀ {p q}, Nat.Prime p → Nat.Prime q → p ≠ q → Linked p q → P q → P p)
    {p J : ℕ} (hp : Nat.Prime p) (h : Seen p J) : P p := by
  induction J generalizing p with
  | zero =>
    obtain ⟨t, ht, hpt⟩ := h
    change t ∈ [1, 6, 2] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact (hp.not_dvd_one hpt).elim
    · change p ∣ 2 * 3 at hpt
      rcases hp.dvd_mul.mp hpt with h | h
      · exact ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h).symm ▸ h2
      · exact ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h).symm ▸ h3
    · exact ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpt).symm ▸ h2
  | succ J ih =>
    by_cases hs : Seen p J
    · exact ih hp hs
    · obtain ⟨t, ht, hpt⟩ := h
      rw [tab_step, List.mem_append, List.mem_singleton] at ht
      rcases ht with ht | rfl
      · exact (hs ⟨t, ht, hpt⟩).elim
      · obtain ⟨x, hx, _, q, hq, hqp, hqx⟩ := pick_prime_witness J
        have hqJ : Seen q J := ⟨x, List.dropLast_subset _ hx, hqx⟩
        have hne : p ≠ q := fun e => hs (e.symm ▸ hqJ)
        exact step hp hq hne ⟨J + 1, pick J, pick_mem J, hpt, hqp⟩ (ih hq hqJ)

private def Missing (p : ℕ) : Prop :=
  ∃ k : ℕ, k ≠ 0 ∧ ∀ N, p ^ k ∉ tab N

private theorem missing_not_eligible {p k : ℕ} (hp : Nat.Prime p)
    (hf : ∀ N, p ^ k ∉ tab N) : ∃ B, ∀ N ≥ B, ¬ Ok (tab N) (p ^ k) := by
  obtain ⟨B, hB⟩ := pick_eventually_gt (p ^ k)
  exact ⟨B, fun N hN ho =>
    (not_lt_of_ge (pick_le (Nat.pow_pos hp.pos) (hf N) ho)) (hB N hN)⟩

private theorem link_eventual {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hl : Linked p q) (hm : Missing p) :
    ∃ B, ∀ N ≥ B, q ∣ last N → p ∣ last N := by
  obtain ⟨J, t, ht, hpt, hqt⟩ := hl
  obtain ⟨k, hk, hf⟩ := hm
  obtain ⟨B, hB⟩ := missing_not_eligible hp hf
  refine ⟨max B (J + 1), fun N hN hqN => ?_⟩
  by_contra hpd
  have htN := witness_later ht (show J < N from
    lt_of_lt_of_le (Nat.lt_succ_self J) ((le_max_right B (J + 1)).trans hN))
  exact hB N ((le_max_left _ _).trans hN)
    (eligible ((hp.coprime_iff_not_dvd.mpr hpd).symm.pow_right k) htN
      (gcd_gt_one hq hqt hqN ((good_state N).1 _ (last_mem N))) hp (dvd_pow_self p hk) hpt)

private theorem missing_link {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hne : p ≠ q) (hl : Linked p q) (hm : Missing p) : Missing q := by
  obtain ⟨B, hB⟩ := link_eventual hp hq hl hm
  obtain ⟨k, hk, hlarge⟩ := power_above B q hq
  have hf : q ^ k ∉ tab B := fun h => (not_lt_of_ge (List.le_sum_of_mem h)) hlarge
  refine ⟨k, hk, fun K h => ?_⟩
  obtain ⟨N, hN, he⟩ := later_last_of_mem hf h
  have hd := hB N hN.le (he.symm ▸ dvd_pow_self q hk)
  rw [he] at hd
  have hc : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))
  exact (hp.coprime_iff_not_dvd.mp (hc.pow_right k)) hd

private def Together (p q : ℕ) : Prop :=
  ∃ B, ∀ N ≥ B, p ∣ last N ↔ q ∣ last N

private theorem Together.trans {p q r : ℕ} (hpq : Together p q) (hqr : Together q r) :
    Together p r := by
  obtain ⟨B, hB⟩ := hpq
  obtain ⟨C, hC⟩ := hqr
  exact ⟨max B C, fun N hN =>
    (hB N ((le_max_left _ _).trans hN)).trans (hC N ((le_max_right _ _).trans hN))⟩

private theorem link_together {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hl : Linked p q) (hmp : Missing p) (hmq : Missing q) : Together p q := by
  obtain ⟨B, hB⟩ := link_eventual hp hq hl hmp
  obtain ⟨C, hC⟩ := link_eventual hq hp hl.symm hmq
  exact ⟨max B C, fun N hN =>
    ⟨hC N ((le_max_right _ _).trans hN), hB N ((le_max_left _ _).trans hN)⟩⟩

private theorem missing_implies_two {p : ℕ} (hp : Nat.Prime p) (hm : Missing p) : Missing 2 := by
  obtain ⟨J, _, hJ⟩ := prime_recurs hp 0
  apply prime_induction (fun p => Missing p → Missing 2) (fun h => h) _ _ hp
    (show Seen p J from ⟨last J, last_mem J, hJ⟩) hm
  · exact missing_link Nat.prime_three Nat.prime_two (by norm_num) link_two_three.symm
  · intro p q hp hq hne hl ih hm
    exact ih (missing_link hp hq hne hl hm)

private theorem synchronized {p J : ℕ} (hp : Nat.Prime p) (hs : Seen p J)
    (hm : Missing 2) : Missing p ∧ Together 2 p := by
  have hm3 := missing_link Nat.prime_two Nat.prime_three (by norm_num) link_two_three hm
  apply prime_induction (fun p => Missing p ∧ Together 2 p)
    ⟨hm, 0, fun _ _ => Iff.rfl⟩
    ⟨hm3, link_together Nat.prime_two Nat.prime_three link_two_three hm hm3⟩ _ hp hs
  intro p q hp hq hne hl ih
  have hmp := missing_link hq hp hne.symm hl.symm ih.1
  exact ⟨hmp, ih.2.trans (link_together hq hp hl.symm ih.1 hmp)⟩


private theorem first_pair {p q J : ℕ}
    (h0 : ∀ t ∈ tab 0, p ∣ t → ¬ q ∣ t)
    (h : ∃ x ∈ tab J, p ∣ x ∧ q ∣ x) :
    ∃ N, (∀ t ∈ tab N, p ∣ t → ¬ q ∣ t) ∧ p ∣ pick N ∧ q ∣ pick N := by
  induction J with
  | zero =>
    obtain ⟨x, hx, hp, hq⟩ := h
    exact (h0 x hx hp hq).elim
  | succ J ih =>
    by_cases hJ : ∃ x ∈ tab J, p ∣ x ∧ q ∣ x
    · exact ih hJ
    · obtain ⟨x, hx, hp, hq⟩ := h
      rw [tab_step, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact (hJ ⟨x, hx, hp, hq⟩).elim
      · exact ⟨J, fun t ht hp hq => hJ ⟨t, ht, hp, hq⟩, hp, hq⟩

private theorem prime_coprime {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hne : p ≠ q) : Nat.Coprime p q :=
  hp.coprime_iff_not_dvd.mpr (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))

-- If a power of two were missing, late even terms would all be divisible by three,
-- but three could no longer be the prime supplied by their eligibility witness.
private theorem two_not_missing : ¬ Missing 2 := by
  intro hm
  have hs3 : Seen 3 0 := ⟨6, by simp [tab], by norm_num⟩
  obtain ⟨hm3, B, hB⟩ := synchronized Nat.prime_three hs3 hm
  obtain ⟨k, hk, hf⟩ := hm3
  obtain ⟨C, hC⟩ := missing_not_eligible Nat.prime_three hf
  let D := max B C
  obtain ⟨q, J, hqD, hq, hqJ⟩ := unbounded_prime_divisors (max (tab D).sum 3)
  have hq3 : q ≠ 3 := ne_of_gt ((le_max_right _ _).trans_lt hqD)
  have hqOld : ¬ Seen q D := by
    rintro ⟨x, hx, hd⟩
    have hle := (Nat.le_of_dvd ((good_state D).1 _ hx) hd).trans (List.le_sum_of_mem hx)
    exact (not_lt_of_ge hle) ((le_max_left _ _).trans_lt hqD)
  obtain ⟨_, E, hE⟩ := synchronized hq hqJ hm
  obtain ⟨M, hM, hqM⟩ := prime_recurs hq E
  have htwoM := (hE M hM).mpr hqM
  have h0 (t : ℕ) (ht : t ∈ tab 0) (_ : 2 ∣ t) : ¬ q ∣ t :=
    fun hd => hqOld ⟨t, (tab_prefix (Nat.zero_le D)).subset ht, hd⟩
  obtain ⟨N, hfirst, htwo, hqN⟩ :=
    first_pair h0 ⟨last M, last_mem M, htwoM, hqM⟩
  have hDN : D ≤ N := by
    by_contra! hlt
    exact hqOld ⟨pick N, (tab_prefix (show N + 1 ≤ D by omega)).subset (pick_mem N), hqN⟩
  have hthree : 3 ∣ pick N := by
    rw [← last_step]
    exact (hB (N + 1) ((le_max_left B C).trans (hDN.trans (Nat.le_succ _)))).mp
      (by simpa only [last_step] using htwo)
  obtain ⟨t, ht, htl, r, hr, hrp, hrt⟩ := pick_prime_witness N
  have hc := (pick_good N).2.2.1
  have hr3 : r ≠ 3 := by
    rintro rfl
    exact hC N ((le_max_right B C).trans hDN)
      (eligible ((hc.coprime_dvd_right hrp).pow_right k) ht htl
        Nat.prime_three (dvd_pow_self 3 hk) hrt)
  -- Removing one factor of three preserves eligibility and the first joint occurrence.
  obtain ⟨y, he⟩ := hthree
  have hdvd : y ∣ pick N := he ▸ dvd_mul_left _ _
  have hy : 0 < y := by
    have hpos := (pick_good N).1
    rw [he] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  have strip {s : ℕ} (hs : Nat.Prime s) (hs3 : s ≠ 3) (hd : s ∣ pick N) : s ∣ y := by
    rw [he] at hd
    exact (hs.dvd_mul.mp hd).resolve_left (fun h =>
      hs3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp h))
  have hyfresh : y ∉ tab N := fun hym =>
    hfirst y hym (strip Nat.prime_two (by norm_num) htwo) (strip hq hq3 hqN)
  have hle := pick_le hy hyfresh
    (eligible (hc.coprime_dvd_right hdvd) ht htl hr (strip hr hr3 hrp) hrt)
  rw [he] at hle
  omega

private theorem prime_power_mem {p k : ℕ} (hp : Nat.Prime p) (hk : k ≠ 0) :
    ∃ N, p ^ k ∈ tab N := by
  by_contra! h
  exact two_not_missing (missing_implies_two hp ⟨k, hk, h⟩)

private theorem later_power {p : ℕ} (hp : Nat.Prime p) (B : ℕ) :
    ∃ N > B, ∃ k : ℕ, k ≠ 0 ∧ last N = p ^ k := by
  obtain ⟨k, hk, hlarge⟩ := power_above B p hp
  obtain ⟨K, hK⟩ := prime_power_mem hp hk
  obtain ⟨N, hN, he⟩ := later_last_of_mem
    (fun h => (not_lt_of_ge (List.le_sum_of_mem h)) hlarge) hK
  exact ⟨N, hN, k, hk, he⟩

private theorem force_of_link {p r m : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r)
    (hl : Linked p r) (hm : 0 < m) (hpm : p ∣ m) (hc : Nat.Coprime r m) :
    ∃ N, m ∈ tab N := by
  obtain ⟨J, t, ht, hpt, hrt⟩ := hl
  apply force_mem hm
  intro B
  obtain ⟨N, hN, k, hk, he⟩ := later_power hr (max B J)
  have hrN : r ∣ last N := he.symm ▸ dvd_pow_self r hk
  refine ⟨N, (le_max_left _ _).trans hN.le, ?_⟩
  exact eligible (he.symm ▸ hc.pow_left k)
    (witness_later ht ((le_max_right _ _).trans_lt hN))
    (gcd_gt_one hr hrt hrN ((good_state N).1 _ (last_mem N))) hp hpm hpt

private theorem prime_has_neighbor {p : ℕ} (hp : Nat.Prime p) :
    ∃ r, Nat.Prime r ∧ p ≠ r ∧ Linked p r := by
  obtain ⟨J, _, hJ⟩ := prime_recurs hp 0
  exact prime_induction (fun p => ∃ r, Nat.Prime r ∧ p ≠ r ∧ Linked p r)
    ⟨3, Nat.prime_three, by norm_num, link_two_three⟩
    ⟨2, Nat.prime_two, by norm_num, link_two_three.symm⟩
    (fun {_ q} _ hq hne hl _ => ⟨q, hq, hne, hl⟩) hp ⟨last J, last_mem J, hJ⟩

private theorem all_mem {m : ℕ} (hm : 1 ≤ m) : ∃ N, m ∈ tab N := by
  by_cases h1 : m = 1
  · subst m
    exact ⟨0, by simp [tab]⟩
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd h1
  obtain ⟨r, hr, hpr, hl⟩ := prime_has_neighbor hp
  obtain ⟨q, hqD, hq⟩ := Nat.exists_infinite_primes (max m r + 1)
  have hqr : r ≠ q := by have := le_max_right m r; omega
  obtain ⟨J, hJ⟩ := force_of_link hp hr hl (Nat.mul_pos hp.pos hq.pos)
    (dvd_mul_right p q) ((prime_coprime hr hp hpr.symm).mul_right (prime_coprime hr hq hqr))
  have hlq : Linked p q := ⟨J, p * q, hJ, dvd_mul_right p q, dvd_mul_left q p⟩
  apply force_of_link hp hq hlq hm hpm
  apply hq.coprime_iff_not_dvd.mpr
  intro hd
  have hle := Nat.le_of_dvd hm hd
  have := le_max_left m r
  omega

private theorem solution :
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) := by
  constructor
  · intro i j hi hj he
    let N := max (i - 1) (j - 1)
    have hi' : i - 1 < (tab N).length := by
      rw [tab_length]
      exact (le_max_left _ _ : i - 1 ≤ N).trans_lt (by omega)
    have hj' : j - 1 < (tab N).length := by
      rw [tab_length]
      exact (le_max_right _ _ : j - 1 ≤ N).trans_lt (by omega)
    rw [a_eq_getD hi', a_eq_getD hj', List.getD_eq_getElem _ _ hi',
      List.getD_eq_getElem _ _ hj'] at he
    have := (tab_nodup N).getElem_inj_iff.mp he
    omega
  · intro m hm
    obtain ⟨N, hN⟩ := all_mem hm
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hN
    refine ⟨i + 1, by omega, ?_⟩
    have hi' : i + 1 - 1 < (tab N).length := by simpa using hi
    rw [a_eq_getD hi', Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi, he]

end OMA.S_oeis_a374645

theorem OMA.solution : type_of% @OMA.S_oeis_a374645.main := by
  exact OMA.S_oeis_a374645.solution
