import OMAStatements.S_oeis_a253573

-- Credit: @masmt555
-- The prime replacement argument adapts Theorem 1(iii) of Applegate, Havermann, Selcoe,
-- Shevelev, Sloane and Zumkeller, The Yellowstone Permutation, J. Integer Sequences 18 (2015).
-- Parts (iv)-(vi) motivate the finite-alphabet pure-power and exact support arguments.
-- The OEIS entry A253573 records the exclusion of full primorial multiples.
-- A251541 gives the related two-step conjecture for primes in the unrestricted sequence.

namespace OMA.R_oeis_a253573_R1
open OMA.S_oeis_a253573 Filter

lemma next_least (ok : ℕ → Prop) (L : List ℕ)
    (hp : 1 < L.dropLast.getLastD 0) (ho : ok (L.dropLast.getLastD 0))
    (hc : Nat.Coprime (L.getLastD 0) (L.dropLast.getLastD 0))
    (hpow : ∀ u e, ok u → 0 < e → ok (u ^ e)) :
    IsLeast {m : ℕ | ok m ∧ m ∉ L ∧ Nat.gcd (L.getLastD 0) m = 1 ∧
      1 < Nat.gcd (L.dropLast.getLastD 0) m} (next ok L) := by
  let u := L.dropLast.getLastD 0
  let e := L.sum + 1
  have he : 0 < e := by dsimp [e]; omega
  have hbound : L.sum < u ^ e := by
    have h : e < 2 ^ e := Nat.lt_two_pow_self
    have h' := Nat.pow_le_pow_left (show 2 ≤ u by exact hp) e
    exact lt_trans (Nat.lt_succ_self L.sum) (h.trans_le h')
  have hset : ∃ m : ℕ, ok m ∧ m ∉ L ∧ Nat.gcd (L.getLastD 0) m = 1 ∧
      1 < Nat.gcd (L.dropLast.getLastD 0) m := by
    refine ⟨u ^ e, hpow u e ho he, fun h => (not_lt_of_ge (List.le_sum_of_mem h)) hbound,
      hc.pow_right _, ?_⟩
    change 1 < u.gcd (u ^ (L.sum + 1))
    simpa [pow_succ] using (show 1 < u from hp)
  exact ⟨Nat.sInf_mem hset, fun _ hm => Nat.sInf_le hm⟩

lemma last_invariants (ok : ℕ → Prop) (h₂ : ok 2) (h₃ : ok 3)
    (hpow : ∀ u e, ok u → 0 < e → ok (u ^ e)) (t : ℕ) :
    let L := rowList ok t
    1 < L.getLastD 0 ∧ 1 < L.dropLast.getLastD 0 ∧ ok (L.getLastD 0) ∧
      ok (L.dropLast.getLastD 0) ∧ Nat.Coprime (L.getLastD 0) (L.dropLast.getLastD 0) := by
  induction t with
  | zero => exact ⟨by change 1 < 3; decide, by change 1 < 2; decide, h₃, h₂, by change Nat.Coprime 3 2; decide⟩
  | succ t ih =>
    rcases ih with ⟨h₁,h₂',h₃',h₄,h₅⟩
    have h := (next_least ok (rowList ok t) h₂' h₄ h₅ hpow).1
    dsimp only at h₁ h₂' h₃' h₄ h₅ ⊢
    have hz : 0 < next ok (rowList ok t) := by
      by_contra! hzero
      have hcop := h.2.2.1
      rw [Nat.eq_zero_of_le_zero hzero, Nat.gcd_zero_right] at hcop
      omega
    have hl : (rowList ok t ++ [next ok (rowList ok t)]).getLastD 0 = next ok (rowList ok t) := by simp
    simp only [rowList, hl, List.dropLast_concat]
    exact ⟨lt_of_lt_of_le h.2.2.2 (Nat.le_of_dvd hz (Nat.gcd_dvd_right _ _)),h₁,h.1,h₃',Nat.Coprime.symm h.2.2.1⟩

lemma row_length (ok : ℕ → Prop) (t : ℕ) : (rowList ok t).length = t+3 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [rowList, ih]

lemma last_mem {L : List ℕ} (hL : 0 < L.length) : L.getLastD 0 ∈ L := by
  cases L with
  | nil => simp at hL
  | cons a l => rw [List.getLastD_cons]; exact List.getLastD_mem_cons

lemma smooth_mono {u v n : ℕ} (huv : u ≤ v) (h : Smooth u n) : Smooth v n :=
  ⟨h.1, fun q hq hd => (h.2 q hq hd).trans (Nat.nth_monotone Nat.infinite_setOfPred_prime huv)⟩

lemma unrestricted_least (t : ℕ) :
    let L := rowList (fun m => 0 < m) t
    IsLeast {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.gcd (L.getLastD 0) m = 1 ∧
      1 < Nat.gcd (L.dropLast.getLastD 0) m} (next (fun m => 0 < m) L) := by
  have H := last_invariants (fun m => 0 < m) (by decide) (by decide) (fun u e h _ => pow_pos h _) t
  exact next_least _ _ H.2.1 H.2.2.2.1 H.2.2.2.2 (fun u e h _ => pow_pos h _)

lemma fresh_bound {L : List ℕ} {r m : ℕ} (len : 2 ≤ L.length)
    (prev : ∀ v ∈ L, Smooth r v)
    (least : IsLeast {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.gcd (L.getLastD 0) m = 1 ∧
      1 < Nat.gcd (L.dropLast.getLastD 0) m} m) : Smooth (r+1) m := by
  let p := Nat.nth Nat.Prime (r+1)
  have hp : p.Prime := Nat.prime_nth_prime _
  have hpgt : Nat.nth Nat.Prime r < p := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : r < r+1)
  have hf : ∀ v ∈ L, ¬ p ∣ v := fun v hv hd => hpgt.not_ge ((prev v hv).2 _ hp hd)
  obtain ⟨hm,_,hc,hg⟩ := least.1
  obtain ⟨s,hs,hsg⟩ := Nat.exists_prime_and_dvd (show (L.dropLast.getLastD 0).gcd m ≠ 1 by omega)
  have hsp := hsg.trans (Nat.gcd_dvd_left _ _)
  have hsm := hsg.trans (Nat.gcd_dvd_right _ _)
  have hm₀ : L.getLastD 0 ∈ L := last_mem (by omega)
  have hm₁ : L.dropLast.getLastD 0 ∈ L := List.dropLast_subset _ (last_mem (by simp; omega))
  have hslt : s < p := lt_of_le_of_lt ((prev _ hm₁).2 _ hs hsp) hpgt
  refine ⟨hm, fun q hq hqm => ?_⟩
  change q ≤ p
  by_contra! hpq
  have hprod := ((Nat.coprime_primes hs hq).2 (by omega)).mul_dvd_of_dvd_of_dvd hsm hqm
  have hbound := Nat.le_of_dvd hm hprod
  have small : s*p < m := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hpq hs.pos) hbound
  apply small.not_ge
  apply least.2
  refine ⟨Nat.mul_pos hs.pos hp.pos, fun h => hf _ h (dvd_mul_left _ _), ?_, ?_⟩
  · exact Nat.Coprime.mul_right ((show Nat.Coprime (L.getLastD 0) m from hc).coprime_dvd_right hsm)
      (hp.coprime_iff_not_dvd.mpr (hf _ hm₀)).symm
  · have hd : s ∣ (L.dropLast.getLastD 0).gcd (s*p) := Nat.dvd_gcd hsp (dvd_mul_right _ _)
    exact hs.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.mul_pos hs.pos hp.pos)) hd)

lemma unrestricted_smooth (t : ℕ) : ∀ v ∈ rowList (fun m => 0 < m) t, Smooth (t+1) v := by
  induction t with
  | zero =>
    intro v hv
    change v ∈ [1,2,3] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl|rfl|rfl
    · exact ⟨by decide, fun p hp hd => (hp.not_dvd_one hd).elim⟩
    · exact ⟨by decide, fun p _ hd => (Nat.le_of_dvd (by decide : 0 < 2) hd).trans (le_trans (by decide : 2 ≤ 3) (Nat.add_two_le_nth_prime 1))⟩
    · exact ⟨by decide, fun p _ hd => (Nat.le_of_dvd (by decide : 0 < 3) hd).trans (Nat.add_two_le_nth_prime 1)⟩
  | succ t ih =>
    intro v hv
    simp only [rowList, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv|rfl
    · exact smooth_mono (by omega) (ih _ hv)
    · exact fresh_bound (by rw [row_length]; omega) ih (unrestricted_least t)

lemma prefix_stability (r t : ℕ) (hr : t+1 ≤ r) : rowList (Smooth r) t = rowList (fun m => 0 < m) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [rowList, ih (by omega)]
    congr 2
    let L := rowList (fun m => 0 < m) t
    let m := next (fun m => 0 < m) L
    have h := unrestricted_least t
    have hs : Smooth r m := smooth_mono hr (unrestricted_smooth (t+1) m (by simp [rowList, m, L]))
    change sInf {v : ℕ | Smooth r v ∧ v ∉ L ∧ (L.getLastD 0).gcd v = 1 ∧ 1 < (L.dropLast.getLastD 0).gcd v} = m
    have hm : m ∈ {v : ℕ | Smooth r v ∧ v ∉ L ∧ (L.getLastD 0).gcd v = 1 ∧ 1 < (L.dropLast.getLastD 0).gcd v} := ⟨hs,h.1.2⟩
    apply le_antisymm (Nat.sInf_le hm)
    apply h.2
    have hh := Nat.sInf_mem (Set.nonempty_of_mem hm)
    exact ⟨hh.1.1,hh.2⟩

lemma row_get_stable (ok : ℕ → Prop) (i t u : ℕ) (htu : t ≤ u) (hi : i < t+3) :
    (rowList ok u).getD i 0 = (rowList ok t).getD i 0 := by
  induction u, htu using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [rowList, List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < (rowList ok k).length by rw [row_length]; omega), ← List.getD_eq_getElem?_getD]
    exact ih

lemma initial_stability (r k : ℕ) (hk : 0 < k) (h : k-3+1 ≤ r) : A r k = Y k := by
  unfold A Y row
  rw [row_get_stable _ _ (k-3) k (by omega) (by omega), prefix_stability r (k-3) h,
    row_get_stable (fun m => 0 < m) _ (k-3) k (by omega) (by omega)]

lemma row_getD (ok : ℕ → Prop) (t i : ℕ) (hi : i < t+3) :
    (rowList ok t).getD i 0 = row ok (i+1) := by
  unfold row
  simp only [Nat.add_sub_cancel]
  obtain h|h := le_total t (i+1)
  · exact (row_get_stable ok i t (i+1) h hi).symm
  · exact row_get_stable ok i (i+1) t h (by omega)

lemma row_mem (ok : ℕ → Prop) (t v : ℕ) :
    v ∈ rowList ok t ↔ ∃ i < t+3, row ok (i+1) = v := by
  simp only [List.mem_iff_getElem]
  constructor
  · rintro ⟨i,hi,hv⟩
    have hi' : i < t+3 := by simpa [row_length] using hi
    refine ⟨i,hi',?_⟩
    simpa [← row_getD ok t i hi', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hv
  · rintro ⟨i,hi,hv⟩
    have hi' : i < (rowList ok t).length := by rwa [row_length]
    refine ⟨i,hi',?_⟩
    simpa [← row_getD ok t i hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] using hv

lemma row_last (ok : ℕ → Prop) (t : ℕ) :
    (rowList ok t).getLastD 0 = row ok (t+3) ∧
    (rowList ok t).dropLast.getLastD 0 = row ok (t+2) := by
  constructor
  · rw [← row_getD ok t (t+2) (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getLast?_eq_getElem?, row_length]
  · rw [← row_getD ok t (t+1) (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getLast?_dropLast, row_length]

lemma smooth_pow (r u e : ℕ) (h : Smooth r u) (_he : 0 < e) : Smooth r (u^e) :=
  ⟨pow_pos h.1 _, fun p hp hd => h.2 p hp (hp.dvd_of_dvd_pow hd)⟩

lemma row_law (r : ℕ) (hr : 1 ≤ r) (n : ℕ) :
    IsLeast {m : ℕ | Smooth r m ∧ (∀ j < n+3, A r (j+1) ≠ m) ∧
      Nat.Coprime (A r (n+3)) m ∧ 1 < Nat.gcd (A r (n+2)) m} (A r (n+4)) := by
  have hp := Nat.add_two_le_nth_prime r
  have h₂ : Smooth r 2 := ⟨by decide, fun p _ hd => (Nat.le_of_dvd (by decide : 0 < 2) hd).trans (by omega)⟩
  have h₃ : Smooth r 3 := ⟨by decide, fun p _ hd => (Nat.le_of_dvd (by decide : 0 < 3) hd).trans (by omega)⟩
  have inv := last_invariants (Smooth r) h₂ h₃ (smooth_pow r) n
  have h := next_least (Smooth r) (rowList (Smooth r) n) inv.2.1 inv.2.2.2.1 inv.2.2.2.2 (smooth_pow r)
  have hc : next (Smooth r) (rowList (Smooth r) n) = A r (n+4) := by
    have := (row_last (Smooth r) (n+1)).1
    simpa [rowList, A] using this
  rw [hc, (row_last _ _).1, (row_last _ _).2] at h
  simpa only [row_mem, not_exists, A, not_and, Nat.Coprime] using h

lemma row_injective' {f : ℕ → ℕ} (s0 : f 0=1) (s1 : f 1=2) (s2 : f 2=3)
    (hf : ∀ n, ∀ i < n+3, f i ≠ f (n+3)) : Function.Injective f := by
  suffices h : ∀ i j, i<j → f i ≠ f j by
    intro i j he
    rcases lt_trichotomy i j with h₁|h₁|h₁
    · exact False.elim (h _ _ h₁ he)
    · exact h₁
    · exact False.elim (h _ _ h₁ he.symm)
  intro i j hij
  by_cases hj : 3 ≤ j
  · simpa [Nat.sub_add_cancel hj] using hf (j-3) i (by omega)
  · interval_cases j <;> interval_cases i <;> omega

lemma occurs_of_opportunities {f : ℕ → ℕ} (inj : Function.Injective f)
    {m : ℕ} (h : ∀ n ≥ 1, (∀ j, f j ≠ m) → Nat.Coprime (f (n+1)) m →
      1 < (f n).gcd m → f (n+2) ≤ m)
    (freq : ∃ᶠ n : ℕ in atTop, Nat.Coprime (f (n+1)) m ∧ 1 < (f n).gcd m) :
    ∃ i, f i = m := by
  by_contra! miss
  obtain ⟨N,hN⟩ := eventually_atTop.mp (inj.nat_tendsto_atTop.eventually_gt_atTop m)
  obtain ⟨n,hn,hc,hg⟩ := frequently_atTop.mp freq (N+1)
  have := h n (by omega) miss hc hg
  have := hN (n+2) (by omega)
  omega

lemma smooth_mul {r u v : ℕ} (hu : Smooth r u) (hv : Smooth r v) : Smooth r (u*v) :=
  ⟨Nat.mul_pos hu.1 hv.1, fun p hp hd => (hp.dvd_mul.mp hd).elim (hu.2 p hp) (hv.2 p hp)⟩

lemma prime_smooth {p r : ℕ} (hp : p.Prime) (h : p ≤ Nat.nth Nat.Prime r) : Smooth r p :=
  ⟨hp.pos, fun _ _ hd => (Nat.le_of_dvd hp.pos hd).trans h⟩

lemma frequent_divisor {r : ℕ} {f : ℕ → ℕ}
    (hf : ∀ n ≥ 1, 1 < f n ∧ Smooth r (f n)) :
    ∃ p, p.Prime ∧ p ≤ Nat.nth Nat.Prime r ∧ ∃ᶠ n : ℕ in atTop, p ∣ f n := by
  let primes := (Finset.range (Nat.nth Nat.Prime r + 1)).filter Nat.Prime
  have h : ∃ᶠ n : ℕ in atTop, ∃ p ∈ primes, p ∣ f n := by
    apply Filter.Eventually.frequently
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨h₁,h₂⟩ := hf n hn
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h₁.ne'
    exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := h₂.2 p hp hd; omega),hp⟩,hd⟩
  obtain ⟨p,hp,hfreq⟩ := (Filter.frequently_exists_finset primes).mp h
  obtain ⟨hp₁,hp₂⟩ := Finset.mem_filter.mp hp
  exact ⟨p,hp₂,Nat.le_of_lt_succ (Finset.mem_range.mp hp₁),hfreq⟩

lemma all_prime_divisors_frequent {r : ℕ} {f : ℕ → ℕ}
    (inj : Function.Injective f) (hf : ∀ n ≥ 1, 1 < f n ∧ Smooth r (f n))
    (adj : ∀ n ≥ 1, Nat.Coprime (f (n+1)) (f n))
    (greedy : ∀ m, Smooth r m → ∀ n ≥ 1, (∀ j, f j ≠ m) → Nat.Coprime (f (n+1)) m →
      1 < (f n).gcd m → f (n+2) ≤ m) {p : ℕ} (hp : p.Prime) (hb : p ≤ Nat.nth Nat.Prime r) :
    ∃ᶠ n : ℕ in atTop, p ∣ f n := by
  obtain ⟨s,hs,hsb,hsfreq⟩ := frequent_divisor hf
  by_contra hfini
  obtain ⟨N,hN⟩ := eventually_atTop.mp (not_frequently.mp hfini)
  let e := (∑ i ∈ Finset.range N, f i) + 1
  let m := s*p^e
  have he : 0 < e := by dsimp [e]; omega
  have hm : Smooth r m := smooth_mul (prime_smooth hs hsb) (smooth_pow r _ _ (prime_smooth hp hb) he)
  have hpow : p ∣ m := (dvd_pow_self _ he.ne').trans (dvd_mul_left _ _)
  have hp' : (∑ i ∈ Finset.range N, f i) < m := by
    have ha : e < 2^e := Nat.lt_two_pow_self
    have hb' := Nat.pow_le_pow_left hp.two_le e
    have hc : p^e ≤ m := Nat.le_mul_of_pos_left _ hs.pos
    omega
  have hfs : ∃ᶠ n : ℕ in atTop, Nat.Coprime (f (n+1)) m ∧ 1 < (f n).gcd m := by
    apply frequently_atTop.mpr
    intro M
    obtain ⟨n,hn,hd⟩ := frequently_atTop.mp hsfreq (M+N+1)
    have hcop := (adj n (by omega)).coprime_dvd_right hd
    have hcp := (hp.coprime_iff_not_dvd.mpr (hN (n+1) (by omega))).symm
    refine ⟨n,by omega,hcop.mul_right (hcp.pow_right _),?_⟩
    exact hs.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hm.1) (Nat.dvd_gcd hd (dvd_mul_right _ _)))
  obtain ⟨i,hi⟩ := occurs_of_opportunities inj (greedy m hm) hfs
  by_cases h : N ≤ i
  · exact hN i h (hi ▸ hpow)
  · have hle : f i ≤ ∑ j ∈ Finset.range N, f j := Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (Finset.mem_range.mpr (by omega))
    omega

lemma pure_powers_occur {r : ℕ} {f : ℕ → ℕ} (inj : Function.Injective f)
    (adj : ∀ n ≥ 1, Nat.Coprime (f (n+1)) (f n))
    (greedy : ∀ m, Smooth r m → ∀ n ≥ 1, (∀ j, f j ≠ m) → Nat.Coprime (f (n+1)) m →
      1 < (f n).gcd m → f (n+2) ≤ m)
    {p : ℕ} (hp : p.Prime) (hb : p ≤ Nat.nth Nat.Prime r) (hfr : ∃ᶠ n : ℕ in atTop, p ∣ f n)
    (e : ℕ) (he : 0 < e) : ∃ i, f i = p^e := by
  have hpos : 0 < p^e := pow_pos hp.pos _
  apply occurs_of_opportunities inj (greedy _ (smooth_pow _ _ _ (prime_smooth hp hb) he))
  apply frequently_atTop.mpr
  intro N
  obtain ⟨n,hn,hd⟩ := frequently_atTop.mp hfr (N+1)
  refine ⟨n,by omega,((adj n (by omega)).coprime_dvd_right hd).pow_right _,?_⟩
  exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hpos)
    (Nat.dvd_gcd hd (dvd_pow_self _ he.ne')))

lemma often_coprime {f : ℕ → ℕ} {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m)
    (powers : ∀ e : ℕ, 0 < e → ∃ i, f i = p^e) : ∃ᶠ n : ℕ in atTop, (f n).Coprime m := by
  apply frequently_atTop.mpr
  intro N
  let e := (∑ i ∈ Finset.range N, f i) + 1
  have he : 0 < e := by dsimp [e]; omega
  obtain ⟨i,hi⟩ := powers e he
  refine ⟨i,?_,hi ▸ (hp.coprime_iff_not_dvd.mpr hpm).pow_left e⟩
  by_contra! hlt
  have hbound : f i ≤ ∑ j ∈ Finset.range N, f j := Finset.single_le_sum (fun j _ => Nat.zero_le (f j)) (Finset.mem_range.mpr hlt)
  have ha : e < 2^e := Nat.lt_two_pow_self
  have hb := Nat.pow_le_pow_left hp.two_le e
  omega

lemma proper_support_occurs {r : ℕ} {f : ℕ → ℕ}
    (inj : Function.Injective f) (hf : ∀ n ≥ 1, 1 < f n ∧ Smooth r (f n))
    (adj : ∀ n ≥ 1, Nat.Coprime (f (n+1)) (f n))
    (greedy : ∀ m, Smooth r m → ∀ n ≥ 1, (∀ j, f j ≠ m) → Nat.Coprime (f (n+1)) m →
      1 < (f n).gcd m → f (n+2) ≤ m)
    {m : ℕ} (hm : 1 < m) (sm : Smooth r m) {q : ℕ} (hq : q.Prime)
    (hq' : q ≤ Nat.nth Nat.Prime r) (hqm : ¬ q ∣ m) : ∃ i, f i = m := by
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd hm.ne'
  have pf := all_prime_divisors_frequent inj hf adj greedy hp (sm.2 _ hp hpm)
  have qf := all_prime_divisors_frequent inj hf adj greedy hq hq'
  have qc := often_coprime hq hqm (pure_powers_occur inj adj greedy hq hq' qf)
  by_contra! miss
  obtain ⟨N,hN⟩ := eventually_atTop.mp (inj.nat_tendsto_atTop.eventually_gt_atTop m)
  obtain ⟨n,hn,hd⟩ := frequently_atTop.mp pf (N+1)
  have hbase : 1 < (f n).gcd m := hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ sm.1) (Nat.dvd_gcd hd hpm))
  have keep : ∀ t ≥ n, 1 < (f t).gcd m := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hbase
    | succ k hk ih =>
      by_contra! hsmall
      have hpos := Nat.gcd_pos_of_pos_right (f (k+1)) sm.1
      have hcop : Nat.Coprime (f (k+1)) m := by unfold Nat.Coprime; omega
      have := greedy m sm k (by omega) miss hcop ih
      have := hN (k+2) (by omega)
      omega
  obtain ⟨k,hk,hcop⟩ := frequently_atTop.mp qc n
  exact (keep k hk).ne' hcop

lemma smooth_seeds (r : ℕ) : A r 1=1 ∧ A r 2=2 ∧ A r 3=3 := by
  exact ⟨(row_getD (Smooth r) 0 0 (by decide)).symm, (row_getD (Smooth r) 0 1 (by decide)).symm,
    (row_getD (Smooth r) 0 2 (by decide)).symm⟩

lemma smooth_image (r : ℕ) (hr : 1 ≤ r) (m : ℕ) :
    (∃ i, 1 ≤ i ∧ A r i = m) ↔ Smooth r m ∧ ∃ q, q.Prime ∧ q ≤ Nat.nth Nat.Prime r ∧ ¬ q ∣ m := by
  let f := fun n => A r (n+1)
  obtain ⟨s0,s1,s2⟩ := smooth_seeds r
  have law := row_law r hr
  have inj : Function.Injective f := row_injective' s0 s1 s2 (fun n => (law n).1.2.1)
  have pr := Nat.add_two_le_nth_prime r
  have hf : ∀ n ≥ 1, 1 < f n ∧ Smooth r (f n) := by
    intro n hn
    by_cases h : n < 3
    · interval_cases n
      · change 1 < A r 2 ∧ Smooth r (A r 2); rw [s1]; exact ⟨by decide,prime_smooth Nat.prime_two (by omega)⟩
      · change 1 < A r 3 ∧ Smooth r (A r 3); rw [s2]; exact ⟨by decide,prime_smooth Nat.prime_three (by omega)⟩
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
      have eq : n = k + 3 := by omega
      rw [eq]
      have hh := (law k).1
      exact ⟨hh.2.2.2.trans_le (Nat.le_of_dvd hh.1.1 (Nat.gcd_dvd_right _ _)), hh.1⟩
  have adj : ∀ n ≥ 1, Nat.Coprime (f (n+1)) (f n) := by
    intro n hn
    by_cases h : n = 1
    · subst n; change Nat.Coprime (A r 3) (A r 2); rw [s1,s2]; decide
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
      rw [show n=k+2 by omega]
      exact (law k).1.2.2.1.symm
  have greedy : ∀ v, Smooth r v → ∀ n ≥ 1, (∀ j, f j ≠ v) → Nat.Coprime (f (n+1)) v →
      1 < (f n).gcd v → f (n+2) ≤ v := by
    intro v hv n hn hmiss hc hg
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
    rw [show n=k+1 by omega] at hc hg ⊢
    exact (law k).2 ⟨hv,fun j _ => hmiss j,hc,hg⟩
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases h : i = 1
    · subst i; rw [s0]
      exact ⟨⟨by decide,fun p hp hd => (hp.not_dvd_one hd).elim⟩,2,Nat.prime_two,by omega,by decide⟩
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
      have eq : i = (k+1)+1 := by omega
      rw [eq]
      refine ⟨(hf (k+1) (by omega)).2,?_⟩
      by_cases hz : k = 0
      · subst k; change ∃ _, _; rw [show A r (0+1+1)=2 from s1]; exact ⟨3,Nat.prime_three,by omega,by decide⟩
      · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (hf k (by omega)).1.ne'
        refine ⟨p,hp,(hf k (by omega)).2.2 _ hp hd,?_⟩
        exact hp.coprime_iff_not_dvd.mp ((adj k (by omega)).coprime_dvd_right hd).symm
  · rintro ⟨hm,q,hq,hq',hqm⟩
    by_cases h : m=1
    · exact ⟨1,by decide,h ▸ s0⟩
    · obtain ⟨i,hi⟩ := proper_support_occurs inj hf adj greedy (by have := hm.1; omega) hm hq hq' hqm
      exact ⟨i+1,by omega,hi⟩

lemma reference_prefix (r t : ℕ) (h : ∀ m ∈ rowList (fun v => 0 < v) t, Smooth r m) :
    rowList (Smooth r) t = rowList (fun v => 0 < v) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have prev := ih (fun m hm => h m (by simp [rowList,hm]))
    simp only [rowList, prev]
    congr 2
    let L := rowList (fun v => 0 < v) t
    let m := next (fun v => 0 < v) L
    have big := unrestricted_least t
    have sm : Smooth r m := h m (by simp [rowList,m,L])
    change sInf {v : ℕ | Smooth r v ∧ v ∉ L ∧ (L.getLastD 0).gcd v = 1 ∧ 1 < (L.dropLast.getLastD 0).gcd v} = m
    have hm : m ∈ {v : ℕ | Smooth r v ∧ v ∉ L ∧ (L.getLastD 0).gcd v = 1 ∧ 1 < (L.dropLast.getLastD 0).gcd v} := ⟨sm,big.1.2⟩
    apply le_antisymm (Nat.sInf_le hm)
    apply big.2
    have hh := Nat.sInf_mem (Set.nonempty_of_mem hm)
    exact ⟨hh.1.1,hh.2⟩

lemma reference_column (r k : ℕ) (hk : 0 < k) (h : ∀ i ≥ 1, i ≤ k → Smooth r (Y i)) : A r k = Y k := by
  by_cases small : k < 3
  · interval_cases k <;> exact (row_getD (Smooth r) 0 _ (by decide)).symm.trans (row_getD (fun v => 0 < v) 0 _ (by decide))
  have same := reference_prefix r (k-3) (by
    intro m hm
    obtain ⟨i,hi,rfl⟩ := (row_mem _ _ _).mp hm
    exact h (i+1) (by omega) (by omega))
  have he := congrArg (fun l : List ℕ => l.getD (k-1) 0) same
  rw [row_getD _ _ _ (by omega),row_getD _ _ _ (by omega),Nat.sub_add_cancel (by omega : 1 ≤ k)] at he
  exact he

lemma checked_row (b : ℕ → Bool) (ok : ℕ → Prop) (hb : ∀ v, b v = true ↔ ok v)
    (xs : List ℕ) (seed : xs.take 3 = [1,2,3]) (hn : 3 ≤ xs.length)
    (cert : ∀ i : Fin (xs.length-3),
      let L := xs.take (i.val+3)
      let m := xs.getD (i.val+3) 0
      let good := fun v => b v && !(L.contains v) && (L.getLastD 0).gcd v == 1 && decide (1 < (L.dropLast.getLastD 0).gcd v)
      good m = true ∧ (List.range m).all (fun v => !good v) = true) :
    ∀ t ≤ xs.length-3, rowList ok t = xs.take (t+3) := by
  intro t ht
  induction t with
  | zero => exact seed.symm
  | succ t ih =>
    let L := xs.take (t+3)
    let m := xs.getD (t+3) 0
    have hh := cert ⟨t,by omega⟩
    have hgood : ok m ∧ m ∉ L ∧ (L.getLastD 0).gcd m = 1 ∧ 1 < (L.dropLast.getLastD 0).gcd m := by
      simpa [L,m, Bool.and_eq_true, and_assoc,hb] using hh.1
    have hmin : IsLeast {v : ℕ | ok v ∧ v ∉ L ∧ (L.getLastD 0).gcd v = 1 ∧ 1 < (L.dropLast.getLastD 0).gcd v} m := by
      refine ⟨hgood,fun v hv => ?_⟩
      by_contra! hvlt
      have bad := List.all_eq_true.mp hh.2 v (List.mem_range.mpr hvlt)
      have good : (b v && !(L.contains v) && ((L.getLastD 0).gcd v == 1) && decide (1 < (L.dropLast.getLastD 0).gcd v)) = true := by
        simpa [Bool.and_eq_true, and_assoc, hb] using hv
      change (!(b v && !(L.contains v) && ((L.getLastD 0).gcd v == 1) && decide (1 < (L.dropLast.getLastD 0).gcd v))) = true at bad
      rw [good] at bad
      contradiction
    have eq : next ok L = m := le_antisymm (Nat.sInf_le hmin.1) (hmin.2 (Nat.sInf_mem (Set.nonempty_of_mem hmin.1)))
    have hi : t+3 < xs.length := by omega
    rw [rowList,ih (by omega),eq,show t+1+3=t+3+1 by omega, List.take_succ_eq_append_getElem hi]
    simp [m,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]


lemma bool_smooth (p r : ℕ) (hp : Nat.nth Nat.Prime r = p) (v : ℕ) :
    (decide (0 < v) && v.primeFactorsList.all (fun q => decide (q ≤ p))) = true ↔ Smooth r v := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  rw [Smooth, hp]
  constructor
  · rintro ⟨hv,hs⟩; exact ⟨hv,fun q hq hd => hs q ((Nat.mem_primeFactorsList hv.ne').2 ⟨hq,hd⟩)⟩
  · rintro ⟨hv,hs⟩; exact ⟨hv,fun q hq => let hh := (Nat.mem_primeFactorsList hv.ne').1 hq; hs q hh.1 hh.2⟩

lemma values_checked (b : ℕ → Bool) (ok : ℕ → Prop) (hb : ∀ v, b v = true ↔ ok v)
    (xs : List ℕ) (seed : xs.take 3 = [1,2,3]) (hn : 3 ≤ xs.length)
    (cert : ∀ i : Fin (xs.length-3),
      let L := xs.take (i.val+3)
      let m := xs.getD (i.val+3) 0
      let good := fun v => b v && !(L.contains v) && (L.getLastD 0).gcd v == 1 && decide (1 < (L.dropLast.getLastD 0).gcd v)
      good m = true ∧ (List.range m).all (fun v => !good v) = true) :
    ∀ i < xs.length, row ok (i+1) = xs.getD i 0 := by
  have hc := checked_row b ok hb xs seed hn cert (xs.length-3) le_rfl
  rw [Nat.sub_add_cancel hn, List.take_length] at hc
  intro i hi
  have h := row_getD ok (xs.length-3) i (by omega)
  rw [hc] at h
  exact h.symm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma small_data : ∃ pos : Fin 14 → ℕ, StrictMono pos ∧ (∀ j, 1 ≤ pos j ∧ Y (pos j) = Nat.nth Nat.Prime j) ∧
    ∀ (j : Fin 14) r, 1 ≤ r → j.val ≤ r → A r (pos j) = Nat.nth Nat.Prime j := by
  let xs : List ℕ := [1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 25, 12, 35, 16, 7, 10, 21, 20, 27, 22, 39, 11, 13, 33, 26, 45, 28, 51, 32, 17, 18, 85, 24, 55, 34, 65, 36, 91, 30, 49, 38, 63, 19, 42, 95, 44, 57, 40, 69, 50, 23, 48, 115, 52, 75, 46, 81, 56, 87, 62, 29, 31, 58, 93, 64, 99, 68, 77, 54, 119, 60, 133, 66, 161, 72, 175, 74, 105, 37, 70, 111, 76, 117, 80, 123, 86, 41, 43]
  let ps : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
  let cols : List ℕ := [2, 3, 9, 15, 22, 23, 30, 43, 51, 61, 62, 79, 87, 88]
  let pos := fun j : Fin 14 => cols.getD j 0
  let p := fun j : Fin 14 => ps.getD j 0
  have counts : ∀ j : Fin 14, (p j).Prime ∧ Nat.count Nat.Prime (p j) = j.val := by decide +kernel
  have pn (j : Fin 14) : Nat.nth Nat.Prime j = p j := ((congrArg (Nat.nth Nat.Prime) (counts j).2.symm).trans (Nat.nth_count (counts j).1))
  have relevant : ∀ j : Fin 14, 0 < pos j ∧ pos j ≤ xs.length ∧ xs.getD (pos j-1) 0 = p j := by decide +kernel
  have ycert := values_checked (fun v => decide (0 < v)) (fun v => 0 < v) (by simp) xs (by decide) (by decide) (by decide +kernel)
  have yval (j : Fin 14) : Y (pos j) = Nat.nth Nat.Prime j := by
    rw [pn j]
    have h := ycert (pos j-1) (by have := relevant j; omega)
    rw [Nat.sub_add_cancel (relevant j).1] at h
    exact h.trans (relevant j).2.2
  let bump := fun j : Fin 14 => if j.val ∈ ([2,4,9,12] : List ℕ) then j.val+1 else max 1 j.val
  have bnd : ∀ j : Fin 14, bump j < 14 := by decide +kernel
  have cover : ∀ j : Fin 14, ∀ t : Fin (pos j),
      let v := xs.getD t 0
      (decide (0 < v) && v.primeFactorsList.all (fun q => decide (q ≤ ps.getD (bump j) 0))) = true := by decide +kernel
  have smooth (j : Fin 14) (r : ℕ) (hr : bump j ≤ r) : A r (pos j) = Nat.nth Nat.Prime j := by
    refine (reference_column r (pos j) (relevant j).1 ?_).trans (yval j)
    intro i hi hk
    have c := cover j ⟨i-1,by have := (relevant j).1; omega⟩
    have h := ycert (i-1) (by have := (relevant j).2.1; omega)
    rw [Nat.sub_add_cancel hi] at h
    apply smooth_mono hr
    change Smooth (bump j) (row (fun v => 0 < v) i)
    rw [h]
    exact (bool_smooth _ _ (pn ⟨bump j,bnd j⟩) _).mp c
  refine ⟨pos,?_,fun j => ⟨(relevant j).1,yval j⟩,?_⟩
  · change ∀ ⦃a b : Fin 14⦄, a < b → pos a < pos b
    decide +kernel
  intro j r hr hj
  by_cases good : bump j ≤ r
  · exact smooth j r good
  have exc : j.val ∈ ([2,4,9,12] : List ℕ) := by
    by_contra hn
    apply good
    simp only [bump,if_neg hn]
    exact max_le hr hj
  have er : r = j.val := by simp only [bump,if_pos exc] at good; omega
  subst r
  simp only [List.mem_cons, List.not_mem_nil, or_false] at exc
  rcases exc with cj|cj|cj|cj
  · have ej : j = (2 : Fin 14) := Fin.ext cj
    subst j
    let rowvals : List ℕ := [1, 2, 3, 4, 9, 8, 15, 16, 5]
    have rc := values_checked (fun v : ℕ => decide (0 < v) && v.primeFactorsList.all (fun q => decide (q ≤ 5)))
      (Smooth 2) (bool_smooth 5 2 (pn (2 : Fin 14))) rowvals (by decide) (by decide) (by decide +kernel)
    rw [pn]
    exact (rc 8 (by decide)).trans (by decide)
  · have ej : j = (4 : Fin 14) := Fin.ext cj
    subst j
    let rowvals : List ℕ := [1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 25, 12, 35, 16, 7, 10, 21, 20, 27, 22, 45, 11]
    have rc := values_checked (fun v : ℕ => decide (0 < v) && v.primeFactorsList.all (fun q => decide (q ≤ 11)))
      (Smooth 4) (bool_smooth 11 4 (pn (4 : Fin 14))) rowvals (by decide) (by decide) (by decide +kernel)
    rw [pn]
    exact (rc 21 (by decide)).trans (by decide)
  · have ej : j = (9 : Fin 14) := Fin.ext cj
    subst j
    let rowvals : List ℕ := [1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 25, 12, 35, 16, 7, 10, 21, 20, 27, 22, 39, 11, 13, 33, 26, 45, 28, 51, 32, 17, 18, 85, 24, 55, 34, 65, 36, 91, 30, 49, 38, 63, 19, 42, 95, 44, 57, 40, 69, 50, 23, 48, 115, 52, 75, 46, 81, 56, 87, 64, 29]
    have rc := values_checked (fun v : ℕ => decide (0 < v) && v.primeFactorsList.all (fun q => decide (q ≤ 29)))
      (Smooth 9) (bool_smooth 29 9 (pn (9 : Fin 14))) rowvals (by decide) (by decide) (by decide +kernel)
    rw [pn]
    exact (rc 60 (by decide)).trans (by decide)
  · have ej : j = (12 : Fin 14) := Fin.ext cj
    subst j
    let rowvals : List ℕ := [1, 2, 3, 4, 9, 8, 15, 14, 5, 6, 25, 12, 35, 16, 7, 10, 21, 20, 27, 22, 39, 11, 13, 33, 26, 45, 28, 51, 32, 17, 18, 85, 24, 55, 34, 65, 36, 91, 30, 49, 38, 63, 19, 42, 95, 44, 57, 40, 69, 50, 23, 48, 115, 52, 75, 46, 81, 56, 87, 62, 29, 31, 58, 93, 64, 99, 68, 77, 54, 119, 60, 133, 66, 161, 72, 175, 74, 105, 37, 70, 111, 76, 117, 80, 123, 88, 41]
    have rc := values_checked (fun v : ℕ => decide (0 < v) && v.primeFactorsList.all (fun q => decide (q ≤ 41)))
      (Smooth 12) (bool_smooth 41 12 (pn (12 : Fin 14))) rowvals (by decide) (by decide) (by decide +kernel)
    rw [pn]
    exact (rc 86 (by decide)).trans (by decide)

lemma no_skip (r t : ℕ) (hr : 1 ≤ r) (h : ∀ m ∈ rowList (fun v => 0 < v) t, ¬ Nat.nth Nat.Prime (r+1) ∣ m) :
    ∀ m ∈ rowList (fun v => 0 < v) t, Smooth r m := by
  induction t with
  | zero => exact fun m hm => smooth_mono hr (unrestricted_smooth 0 m hm)
  | succ t ih =>
    have prev := ih (fun m hm => h m (by simp [rowList,hm]))
    intro m hm
    have unm := h m hm
    simp only [rowList,List.mem_append,List.mem_singleton] at hm
    rcases hm with hm|rfl
    · exact prev _ hm
    have q := fresh_bound (by rw [row_length]; omega) prev (unrestricted_least t)
    refine ⟨q.1,fun p hp hd => ?_⟩
    have le := q.2 p hp hd
    have hne : p ≠ Nat.nth Nat.Prime (r+1) := by rintro rfl; exact unm hd
    have lt : Nat.nth Nat.Prime (Nat.count Nat.Prime p) < Nat.nth Nat.Prime (r+1) := by rw [Nat.nth_count hp]; omega
    have idx := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp lt
    rw [← Nat.nth_count hp]
    exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)

lemma before_column (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (h : ∀ i, 1 ≤ i → i ≤ k → ¬ Nat.nth Nat.Prime (r+1) ∣ Y i) : Smooth r (Y k) := by
  by_cases small : k < 3
  · interval_cases k
    · have eq : Y 1=1 := (row_getD (fun v => 0 < v) 0 0 (by decide)).symm
      rw [eq]; exact ⟨by decide,fun p hp hd => (hp.not_dvd_one hd).elim⟩
    · have eq : Y 2=2 := (row_getD (fun v => 0 < v) 0 1 (by decide)).symm
      rw [eq]; exact prime_smooth Nat.prime_two (by have := Nat.add_two_le_nth_prime r; omega)
  have hlist := no_skip r (k-3) hr (by
    intro m hm
    obtain ⟨i,hi,rfl⟩ := (row_mem _ _ _).mp hm
    exact h (i+1) (by omega) (by omega))
  apply hlist
  apply (row_mem _ _ _).mpr
  exact ⟨k-1,by omega,by rw [Nat.sub_add_cancel hk]; rfl⟩

lemma first_factor (j : ℕ) (hj : 2 ≤ j) : ∃ n ≥ 1, Nat.nth Nat.Prime j ∣ Y n ∧
    ∀ t, 1 ≤ t → t < n → ¬ Nat.nth Nat.Prime j ∣ Y t := by
  classical
  have hex : ∃ n, 1 ≤ n ∧ Nat.nth Nat.Prime j ∣ Y n := by
    by_contra! hn
    obtain ⟨i,hi,hm⟩ := (smooth_image j (by omega) (Nat.nth Nat.Prime j)).2
      ⟨prime_smooth (Nat.prime_nth_prime _) le_rfl,2,Nat.prime_two,by have := Nat.add_two_le_nth_prime j; omega,
        fun hd => by have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Nat.prime_nth_prime j)).mp hd; have := Nat.add_two_le_nth_prime j; omega⟩
    have roweq := reference_column j i hi (fun k hk _ => smooth_mono (by omega : j-1 ≤ j)
      (before_column (j-1) k (by omega) hk (fun t ht _ => by simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using hn t ht)))
    exact hn i hi ((roweq ▸ hm) ▸ dvd_refl _)
  refine ⟨Nat.find hex,(Nat.find_spec hex).1,(Nat.find_spec hex).2,?_⟩
  exact fun t ht hlt hd => (Nat.find_min hex hlt) ⟨ht,hd⟩

lemma first_entry_smooth (j n : ℕ) (hj : 2 ≤ j) (hn : 1 ≤ n)
    (first : ∀ t, 1 ≤ t → t < n → ¬ Nat.nth Nat.Prime j ∣ Y t) : Smooth j (Y n) := by
  by_cases h : n ≤ 3
  · have hmem : Y n ∈ rowList (fun v => 0 < v) 0 := (row_mem _ _ _).mpr ⟨n-1,by omega,by rw [Nat.sub_add_cancel hn]; rfl⟩
    exact smooth_mono (by omega) (unrestricted_smooth 0 _ hmem)
  have prev := no_skip (j-1) (n-4) (by omega) (by
    intro m hm
    obtain ⟨i,hi,rfl⟩ := (row_mem _ _ _).mp hm
    simpa [Y,Nat.sub_add_cancel (by omega : 1 ≤ j)] using first (i+1) (by omega) (by omega))
  have b := fresh_bound (by rw [row_length]; omega) prev (unrestricted_least (n-4))
  have he := (row_last (fun v => 0 < v) (n-4+1)).1
  simp only [rowList] at he
  have eq : next (fun v => 0 < v) (rowList (fun v => 0 < v) (n-4)) = Y n := by
    simpa [show n-4+1+3=n by omega,Y] using he
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ j),eq] using b

lemma y_unique {i j p : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : Y i = p) (h' : Y j = p) : i=j := by
  let r := max i j
  obtain ⟨s0,s1,s2⟩ := smooth_seeds r
  have hr : 1 ≤ r := by dsimp [r]; omega
  have inj : Function.Injective (fun n => A r (n+1)) := row_injective' s0 s1 s2 (fun n => (row_law r hr n).1.2.1)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  apply congrArg Nat.succ
  apply inj
  change A r (i+1) = A r (j+1)
  rw [initial_stability r _ hi (by dsimp [r]; omega),initial_stability r _ hj (by dsimp [r]; omega),h,h']

/-- In the unrestricted Yellowstone sequence the prime itself appears within two steps of its first multiple. This is the portion of OEIS A251541 needed here. -/
def H1 : Prop := ∀ j n : ℕ, 13 ≤ j → 1 ≤ n → Nat.nth Nat.Prime j ∣ Y n →
    (∀ t, 1 ≤ t → t < n → ¬ Nat.nth Nat.Prime j ∣ Y t) →
    ∃ k, n ≤ k ∧ k ≤ n+2 ∧ Y k = Nat.nth Nat.Prime j

/-- The term immediately following the first multiple introduces no larger prime factor. -/
def H2 : Prop := ∀ j n : ℕ, 13 ≤ j → 1 ≤ n → Nat.nth Nat.Prime j ∣ Y n →
    (∀ t, 1 ≤ t → t < n → ¬ Nat.nth Nat.Prime j ∣ Y t) →
    Smooth j (Y (n+1))

lemma large_marker (lag : H1) (gap : H2) (j : ℕ) (hj : 13 ≤ j) :
    ∃ k ≥ 1, Y k = Nat.nth Nat.Prime j ∧ ∀ t, 1 ≤ t → t ≤ k → Smooth j (Y t) := by
  obtain ⟨n,hn,divides,first⟩ := first_factor j (by omega)
  obtain ⟨k,hlo,hhi,hit⟩ := lag j n hj hn divides first
  refine ⟨k,by omega,hit,?_⟩
  intro t ht htk
  by_cases h : t < n
  · apply smooth_mono (by omega : j-1 ≤ j)
    apply before_column (j-1) t (by omega) ht
    intro i hi hit
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using first i hi (by omega)
  rcases (show t=n ∨ t=n+1 ∨ t=k by omega) with rfl|rfl|rfl
  · exact first_entry_smooth j t (by omega) hn first
  · exact gap j n hj hn divides first
  · rw [hit]; exact prime_smooth (Nat.prime_nth_prime _ ) le_rfl

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a253573.main := by
  intro lag gap
  classical
  obtain ⟨small,smallMono,smallY,smallA⟩ := small_data
  have allpos : ∀ j : ℕ, ∃ k ≥ 1, Y k = Nat.nth Nat.Prime j ∧
      (∀ r, 1 ≤ r → j ≤ r → A r k = Nat.nth Nat.Prime j) ∧
      (13 ≤ j → ∀ t, 1 ≤ t → t ≤ k → Smooth j (Y t)) := by
    intro j
    by_cases low : j < 13
    · let v : Fin 14 := ⟨j,by omega⟩
      exact ⟨small v,(smallY v).1,(smallY v).2,smallA v,by omega⟩
    · obtain ⟨k,hk,hit,smooth⟩ := large_marker lag gap j (by omega)
      exact ⟨k,hk,hit,fun r _ h => (reference_column r k hk (fun t ht ht' => smooth_mono h (smooth t ht ht'))).trans hit,fun _ => smooth⟩
  choose pos pospos posY posA posBound using allpos
  have mono : StrictMono pos := by
    apply strictMono_nat_of_lt_succ
    intro j
    by_cases low : j < 13
    · let a : Fin 14 := ⟨j,by omega⟩
      let b : Fin 14 := ⟨j+1,by omega⟩
      have s := smallMono (show a < b by dsimp [a,b]; exact Nat.lt_succ_self _)
      have e₁ : pos j = small a := y_unique (pospos j) (smallY a).1 (posY j) (smallY a).2
      have e₂ : pos (j+1) = small b := y_unique (pospos (j+1)) (smallY b).1 (posY (j+1)) (smallY b).2
      simpa [e₁,e₂] using s
    · by_contra! h
      have hh := posBound j (by omega) (pos (j+1)) (pospos _) h
      rw [posY] at hh
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self j)).not_ge (hh.2 _ (Nat.prime_nth_prime _) (dvd_refl _))
  refine ⟨fun k hk => ⟨k,fun r hr => initial_stability r k hk (by omega)⟩,
    fun r hr => initial_stability r r hr (by omega),?_,?_⟩
  · intro r hr i j hij hj
    exact ⟨pos i,pos j,pospos i,mono hij,posA i r hr (by omega),posA j r hr hj⟩
  · intro r hr j hj k hk mark
    have h := y_unique hk (pospos j) mark (posY j)
    exact h ▸ posA j r hr hj

end OMA.R_oeis_a253573_R1
