import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R2

/-!
# Forced small support for the 19-present repeated-257 branch

Proves H1 of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H3.R3.H2.R2`
using a telescoping root-product bound and a 16-leaf abundancy case split.
-/

namespace Erdos1052H1Support

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (B_step B_anti one_add_le_B path_bound tail_bound geom_bound fiber_bound two_mul_le
   two_pow_mul_pow_of_odd_primes_eq facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private def beta (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)

private def B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def tailConst : ℚ :=
  ((130001 : ℚ) / 129997) * ((130001 : ℚ) / 129997) * (66049 / 66046)

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]

private def hasSmallFactor (n : ℕ) : Bool :=
  smallPrimes.any fun p => decide (p < n) && decide (n % p = 0)

private def r0All : List ℕ := [3, 7, 31, 127, 4111, 8191, 16447]

private def checkR0 : Bool :=
  [0, 1].all fun v =>
    (List.range 17).all fun u =>
      if 1 ≤ u then
        let m := 2 ^ u * 257 ^ v
        if m - 1 < 130000 then
          if m - 1 ∈ r0All then true
          else decide (m - 1 < 2) || hasSmallFactor (m - 1)
        else true
      else true

private def checkCand (K F : List ℕ) (p_cut L m : ℕ) : Bool :=
  if m - 1 < L then
    if p_cut < m - 1 then
      if m - 1 ∈ K then true
      else if m - 1 ∈ F then true
      else decide (m - 1 < 2) || hasSmallFactor (m - 1)
    else true
  else true

private def checkAvail (K F : List ℕ) (p_cut : ℕ) (avail : List (ℕ × ℕ)) : Bool :=
  let qs := avail.map Prod.fst
  avail.all fun x =>
    decide (2 ≤ x.2 ∧ x.2 ≤ 130000) &&
    (qs.erase x.1).sublists.all fun sub =>
      let d := x.1 * sub.prod
      if 2 * d ≤ x.2 then
        [0, 1].all fun v =>
          (List.range 17).all fun u =>
            if 1 ≤ u then checkCand K F p_cut x.2 (2 ^ u * 257 ^ v * d)
            else true
      else true

private def checkLeafMeta (K F : List ℕ) (p_cut : ℕ) (avail : List (ℕ × ℕ)) (r0 : List ℕ) : Bool :=
  decide K.Nodup &&
  decide (0 < p_cut) &&
  decide (avail.map Prod.fst).Nodup &&
  decide r0.Nodup &&
  (K.all fun q =>
    if K.all fun p => decide (¬ q ∣ p + 1) then decide (q ∈ avail.map Prod.fst) else true) &&
  (avail.all fun x => decide (x.1 ∈ K ∧ 2 ≤ x.2)) &&
  (r0All.all fun r =>
    if p_cut < r then
      if r ∈ K then true else if r ∈ F then true else decide (r ∈ r0)
    else true) &&
  (r0.all fun r => decide (2 ≤ r)) &&
  checkAvail K F p_cut avail

private structure ValidP (P : Finset ℕ) : Prop where
  pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257
  closed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  uniq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, ∀ q ∈ P, c ∣ p + 1 → c ∣ q + 1 → p = q
  sq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  prod_lt : ∏ p ∈ P, beta p < 2
  prod_ge : (1999999 : ℚ) / 1000000 ≤ ∏ p ∈ P, beta p

private theorem beta_pos {p : ℕ} (hp : 0 < p) : (0 : ℚ) < beta p := by
  unfold beta
  have : (0 : ℚ) < p := by exact_mod_cast hp
  positivity

private theorem one_le_beta (p : ℕ) : (1 : ℚ) ≤ beta p := by
  unfold beta
  have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
  linarith

private theorem one_le_B {p : ℕ} (hp : 2 ≤ p) : (1 : ℚ) ≤ B p := by
  unfold B
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  rw [one_le_div (by linarith)]
  linarith

private theorem B_nonneg {p : ℕ} (hp : 2 ≤ p) : (0 : ℚ) ≤ B p :=
  le_trans zero_le_one (one_le_B hp)

private theorem finset_prod_toFinset {α : Type*} [DecidableEq α] (f : α → ℚ) :
    ∀ (L : List α), L.Nodup → ∏ x ∈ L.toFinset, f x = (L.map f).prod
  | [], _ => by simp
  | a :: t, h => by
    rw [List.nodup_cons] at h
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using h.1),
      List.map_cons, List.prod_cons, finset_prod_toFinset f t h.2]

private theorem not_prime_of_hasSmallFactor {r : ℕ} (h : hasSmallFactor r = true) : ¬ r.Prime := by
  intro hr
  rw [hasSmallFactor, List.any_eq_true] at h
  obtain ⟨p, hp, hlt⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
  have hp2 : 2 ≤ p := by
    have : ∀ x ∈ smallPrimes, 2 ≤ x := by decide
    exact this p hp
  have hdvd : p ∣ r := Nat.dvd_of_mod_eq_zero hlt.2
  rcases hr.eq_one_or_self_of_dvd p hdvd with rfl | rfl <;> omega

private theorem checkCand_sound {K F : List ℕ} {p_cut L r : ℕ}
    (h : checkCand K F p_cut L (r + 1) = true)
    (hr : r.Prime) (hL : r < L) (hcut : p_cut < r) (hK : r ∉ K) (hF : r ∉ F) : False := by
  unfold checkCand at h
  simp only [Nat.add_sub_cancel, if_pos hL, if_pos hcut, if_neg hK, if_neg hF,
    Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h2 | hsf
  · have := hr.two_le; omega
  · exact not_prime_of_hasSmallFactor hsf hr

private theorem r0_small_mem {r u v : ℕ} (hr : r.Prime) (hlt : r < 130000) (hu : 1 ≤ u)
    (heq : r + 1 = 2 ^ u * 257 ^ v) : r ∈ r0All := by
  have hv2 : v < 2 := by
    by_contra h
    have h1 : 2 ≤ 2 ^ u := by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hu
      simpa using this
    have h2 : 257 ^ 2 ≤ 257 ^ v := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 * 257 ^ 2 ≤ 2 ^ u * 257 ^ v := Nat.mul_le_mul h1 h2
    omega
  have hu17 : u < 17 := by
    by_contra h
    have h1 : 2 ^ 17 ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 1 ≤ 257 ^ v := Nat.one_le_pow v 257 (by norm_num)
    have h3 : 2 ^ 17 * 1 ≤ 2 ^ u * 257 ^ v := Nat.mul_le_mul h1 h2
    omega
  have hcheck : checkR0 = true := by decide
  rw [checkR0, List.all_eq_true] at hcheck
  have hvmem : v ∈ ([0, 1] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have h1 := hcheck v hvmem
  rw [List.all_eq_true] at h1
  have h2 := h1 u (List.mem_range.mpr hu17)
  simp only [if_pos hu, ← heq, Nat.add_sub_cancel, if_pos hlt] at h2
  by_contra hrnot
  simp only [if_neg hrnot, Bool.or_eq_true, decide_eq_true_eq] at h2
  rcases h2 with hlt2 | hsf
  · have := hr.two_le; omega
  · exact not_prime_of_hasSmallFactor hsf hr

private theorem fact_257_two_pow_mul {u v : ℕ} :
    (2 ^ u * 257 ^ v).factorization 257 = v := by
  have h257 : Nat.Prime 257 := by norm_num
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.prime_two.factorization_pow, h257.factorization_pow,
    Finsupp.single_apply, Finsupp.single_apply]
  simp

private theorem tail_fixed_mult {Q : Finset ℕ} {m : ℕ}
    (hlo : ∀ q ∈ Q, 130000 ≤ q)
    (hform : ∀ q ∈ Q, ∃ u, q + 1 = 2 ^ u * m) :
    ∏ q ∈ Q, B q ≤ (130001 : ℚ) / 129997 := by
  have htb := tail_bound Q.card Q 130000 rfl (by norm_num) hlo (fun q hq q' hq' hlt => by
    obtain ⟨u, hu⟩ := hform q hq
    obtain ⟨u', hu'⟩ := hform q' hq'
    have huu : u < u' := by
      by_contra hcon
      have hpow : 2 ^ u' ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := Nat.mul_le_mul_right m hpow
      omega
    have hpow : 2 ^ (u + 1) ≤ 2 ^ u' := Nat.pow_le_pow_right (by norm_num) huu
    have := Nat.mul_le_mul_right m hpow
    rw [pow_succ', mul_assoc] at this
    omega)
  refine htb.trans ?_
  norm_num

private theorem r0_big_bound {R0b : Finset ℕ}
    (hlo : ∀ r ∈ R0b, 130000 ≤ r)
    (hform : ∀ r ∈ R0b, ∃ u v, 1 ≤ u ∧ r + 1 = 2 ^ u * 257 ^ v) :
    ∏ r ∈ R0b, B r ≤ tailConst := by
  have hB0 : ∀ r ∈ R0b, (0 : ℚ) ≤ B r := fun r hr => B_nonneg (by have := hlo r hr; omega)
  let A0 := R0b.filter (fun r => (r + 1).factorization 257 = 0)
  let Arest := R0b.filter (fun r => ¬ (r + 1).factorization 257 = 0)
  let A1 := Arest.filter (fun r => (r + 1).factorization 257 = 1)
  let A2 := Arest.filter (fun r => ¬ (r + 1).factorization 257 = 1)
  have hsplit1 : ∏ r ∈ R0b, B r = (∏ r ∈ A0, B r) * (∏ r ∈ Arest, B r) :=
    (Finset.prod_filter_mul_prod_filter_not R0b _ B).symm
  have hsplit2 : ∏ r ∈ Arest, B r = (∏ r ∈ A1, B r) * (∏ r ∈ A2, B r) :=
    (Finset.prod_filter_mul_prod_filter_not Arest _ B).symm
  have hA0 : ∏ r ∈ A0, B r ≤ (130001 : ℚ) / 129997 := by
    apply tail_fixed_mult (m := 1)
    · intro r hr; exact hlo r (Finset.mem_filter.mp hr).1
    · intro r hr
      obtain ⟨hrR, hv0⟩ := Finset.mem_filter.mp hr
      obtain ⟨u, v, _, heq⟩ := hform r hrR
      have hv : v = 0 := by rw [heq, fact_257_two_pow_mul] at hv0; exact hv0
      subst hv
      exact ⟨u, by simpa using heq⟩
  have hA1 : ∏ r ∈ A1, B r ≤ (130001 : ℚ) / 129997 := by
    apply tail_fixed_mult (m := 257)
    · intro r hr; exact hlo r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
    · intro r hr
      obtain ⟨hrRest, hv1⟩ := Finset.mem_filter.mp hr
      obtain ⟨u, v, _, heq⟩ := hform r (Finset.mem_filter.mp hrRest).1
      have hv : v = 1 := by rw [heq, fact_257_two_pow_mul] at hv1; exact hv1
      subst hv
      exact ⟨u, by simpa using heq⟩
  have hA2 : ∏ r ∈ A2, B r ≤ (66049 : ℚ) / 66046 := by
    let g : ℕ → ℕ := fun r => (r + 1).factorization 257
    let T : Finset ℕ := A2.image g
    have hfib : ∏ r ∈ A2, B r = ∏ j ∈ T, ∏ r ∈ A2.filter (fun r => g r = j), B r :=
      (Finset.prod_fiberwise_of_maps_to (fun r hr => Finset.mem_image_of_mem g hr) B).symm
    rw [hfib]
    have hTge : ∀ j ∈ T, 2 ≤ j := by
      intro j hj
      obtain ⟨r, hrA2, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hrRest, hne1⟩ := Finset.mem_filter.mp hrA2
      obtain ⟨_, hne0⟩ := Finset.mem_filter.mp hrRest
      dsimp only [g]
      omega
    have hstep : ∏ j ∈ T, ∏ r ∈ A2.filter (fun r => g r = j), B r ≤
        ∏ j ∈ T, (((1 : ℕ) : ℚ) * (257 : ℚ) ^ j / (((1 : ℕ) : ℚ) * (257 : ℚ) ^ j - ((2 : ℕ) : ℚ))) := by
      apply Finset.prod_le_prod
      · intro j _
        exact Finset.prod_nonneg fun r hr =>
          hB0 r (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
      · intro j hj
        have hj2 : 2 ≤ j := hTge j hj
        have hu3 : 3 ≤ 257 ^ j := by
          have : 257 ^ 2 ≤ 257 ^ j := Nat.pow_le_pow_right (by norm_num) hj2
          omega
        have hfb := fiber_bound (u := 257 ^ j) hu3 (A2.filter (fun r => g r = j)) (fun r hr => by
          obtain ⟨hrA2, hgj⟩ := Finset.mem_filter.mp hr
          obtain ⟨u, v, hu1, heq⟩ := hform r (Finset.mem_filter.mp (Finset.mem_filter.mp hrA2).1).1
          have hv : v = j := by dsimp only [g] at hgj; rw [heq, fact_257_two_pow_mul] at hgj; exact hgj
          subst hv
          exact ⟨u, hu1, heq⟩)
        refine hfb.trans (le_of_eq ?_)
        push_cast
        ring
    have hgb := geom_bound (z := 257) (c := 2) (v := 1) (by norm_num) T.card T 2 rfl
      (by norm_num) hTge
    refine (hstep.trans hgb).trans ?_
    norm_num
  have hA1nn : 0 ≤ ∏ r ∈ A1, B r :=
    Finset.prod_nonneg fun r hr => hB0 r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
  have hA2nn : 0 ≤ ∏ r ∈ A2, B r :=
    Finset.prod_nonneg fun r hr => hB0 r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
  have hArest : ∏ r ∈ Arest, B r ≤ ((130001 : ℚ) / 129997) * (66049 / 66046) := by
    rw [hsplit2]
    exact mul_le_mul hA1 hA2 hA2nn (by norm_num)
  have hArestnn : 0 ≤ ∏ r ∈ Arest, B r :=
    Finset.prod_nonneg fun r hr => hB0 r (Finset.mem_filter.mp hr).1
  rw [hsplit1, tailConst, mul_assoc]
  exact mul_le_mul hA0 hArest hArestnn (by norm_num)

private theorem prod_dvd_of_nodup_prime {m : ℕ} :
    ∀ (l : List ℕ), l.Nodup → (∀ c ∈ l, c.Prime) → (∀ c ∈ l, c ∣ m) → l.prod ∣ m
  | [], _, _, _ => one_dvd m
  | a :: t, hnd, hpr, hdvd => by
    rw [List.nodup_cons] at hnd
    rw [List.prod_cons]
    have ha : a.Prime := hpr a (List.mem_cons_self ..)
    have hcop : Nat.Coprime a t.prod := Nat.coprime_list_prod_right_iff.mpr fun b hb => by
      have hne : a ≠ b := fun h => hnd.1 (h ▸ hb)
      exact (Nat.coprime_primes ha (hpr b (List.mem_cons_of_mem a hb))).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (List.mem_cons_self ..))
      (prod_dvd_of_nodup_prime t hnd.2
        (fun c hc => hpr c (List.mem_cons_of_mem a hc))
        (fun c hc => hdvd c (List.mem_cons_of_mem a hc)))

private theorem root_product_bound {P K : Finset ℕ} (hV : ValidP P) :
    ∏ p ∈ P \ K, beta p ≤
      ∏ r ∈ (P \ K).filter (fun r => ∀ q ∈ P \ K, ¬ q ∣ r + 1), B r := by
  classical
  let P' := P \ K
  have hP' : ∀ p ∈ P', p.Prime ∧ p ≠ 2 ∧ p ≠ 257 :=
    fun p hp => hV.pr p (Finset.mem_sdiff.mp hp).1
  let g : ℕ → ℕ := fun q => if h : ∃ r ∈ P', r ∣ q + 1 then Classical.choose h else 0
  have spec {q : ℕ} (h : ∃ r ∈ P', r ∣ q + 1) : g q ∈ P' ∧ g q ∣ q + 1 := by
    simpa only [g, dif_pos h] using Classical.choose_spec h
  have edge {q : ℕ} (hg : g q ∈ P') : g q ∣ q + 1 := by
    by_cases h : ∃ r ∈ P', r ∣ q + 1
    · exact (spec h).2
    · have hz : 0 ∈ P' := by simpa only [g, dif_neg h] using hg
      exact (Nat.not_prime_zero (hP' 0 hz).1).elim
  have grow {p : ℕ} (hp : p ∈ P') (hg : g p ∈ P') : 2 * g p ≤ p + 1 :=
    two_mul_le (hP' _ hg).1 (hP' _ hg).2.1 (hP' _ hp).1 (hP' _ hp).2.1 (edge hg)
  have hr := path_bound g B P'.card P' rfl
    (fun p hp => (hP' p hp).1.pos)
    (fun p hp hg => by have := grow hp hg; have := (hP' _ hg).1.two_le; omega)
    (fun p hp q hq hg he => by
      have hc := hP' (g p) hg
      exact hV.uniq (g p) hc.1 hc.2.1 hc.2.2
        p (Finset.mem_sdiff.mp hp).1 q (Finset.mem_sdiff.mp hq).1
        (edge hg) (by rw [he]; exact edge (he ▸ hg)))
    (fun p hp => one_add_le_B (hP' p hp).1.two_le)
    (fun p hp hg => B_step (hP' _ hg).1.two_le (grow hp hg))
  have hset : P'.filter (fun q => g q ∉ P') = P'.filter (fun r => ∀ q ∈ P', ¬ q ∣ r + 1) := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hq, hg⟩
      exact ⟨hq, fun r hr hd => hg (spec ⟨r, hr, hd⟩).1⟩
    · rintro ⟨hq, hg⟩
      exact ⟨hq, fun he => hg (g q) he (edge he)⟩
  rw [hset] at hr
  exact hr

private theorem cutoff_gt {P K : Finset ℕ} (hV : ValidP P) (hKP : K ⊆ P)
    {p_cut : ℕ} (hcut : 0 < p_cut) (hbound : (2 : ℚ) ≤ (∏ q ∈ K, beta q) * beta p_cut)
    {p : ℕ} (hp : p ∈ P \ K) : p_cut < p := by
  by_contra hle
  have hpp : p ≤ p_cut := by omega
  have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
  have hpK : p ∉ K := (Finset.mem_sdiff.mp hp).2
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (hV.pr p hpP).1.pos
  have hcut0 : (0 : ℚ) < p_cut := by exact_mod_cast hcut
  have hbeta_le : beta p_cut ≤ beta p := by
    unfold beta
    have : 1 / (p_cut : ℚ) ≤ 1 / (p : ℚ) :=
      one_div_le_one_div_of_le hp0 (by exact_mod_cast hpp)
    linarith
  have hKnn : 0 ≤ ∏ q ∈ K, beta q := Finset.prod_nonneg fun q _ => le_trans zero_le_one (one_le_beta q)
  have hins : insert p K ⊆ P := Finset.insert_subset hpP hKP
  have hsub := Finset.prod_le_prod_of_subset_of_one_le (f := beta) hins
    (fun q _ => le_trans zero_le_one (one_le_beta q))
    (fun q _ _ => one_le_beta q)
  rw [Finset.prod_insert hpK, mul_comm] at hsub
  have h2 : (2 : ℚ) ≤ ∏ q ∈ P, beta q :=
    hbound.trans ((mul_le_mul_of_nonneg_left hbeta_le hKnn).trans hsub)
  linarith [hV.prod_lt]

private theorem reject_leaf {P : Finset ℕ} (hV : ValidP P)
    (K F : List ℕ) (p_cut : ℕ) (avail : List (ℕ × ℕ)) (r0 : List ℕ)
    (hK_sub : ∀ p ∈ K, p ∈ P)
    (hF_disj : ∀ p ∈ F, p ∉ P)
    (hmeta : checkLeafMeta K F p_cut avail r0 = true)
    (hcut_bound : (2 : ℚ) ≤ (K.map beta).prod * beta p_cut)
    (hub : (K.map beta).prod * (r0.map B).prod * tailConst *
      (avail.map (fun x => B x.2)).prod < (1999999 : ℚ) / 1000000) : False := by
  -- Unpack checkLeafMeta
  unfold checkLeafMeta at hmeta
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmeta
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hK_nd, hpcut_pos⟩, hqs_nd⟩, hr0_nd⟩, havail_cov⟩, havail_sub⟩, hr0_cov⟩, hr0_ge2⟩,
    hcheck_av⟩ := hmeta
  let qs : List ℕ := avail.map Prod.fst
  have hK_fin : K.toFinset ⊆ P := fun p hp => hK_sub p (List.mem_toFinset.mp hp)
  have hK_prod : ∏ p ∈ K.toFinset, beta p = (K.map beta).prod :=
    finset_prod_toFinset beta K hK_nd
  have hcut_all : ∀ p ∈ P \ K.toFinset, p_cut < p := fun p hp =>
    cutoff_gt hV hK_fin hpcut_pos (by rwa [hK_prod]) hp
  let P' := P \ K.toFinset
  let R := P'.filter (fun r => ∀ q ∈ P', ¬ q ∣ r + 1)
  have hP_split : ∏ p ∈ P, beta p = (∏ p ∈ K.toFinset, beta p) * (∏ p ∈ P', beta p) := by
    have hdisj : Disjoint K.toFinset P' := disjoint_sdiff_self_right
    have hunion : K.toFinset ∪ P' = P := Finset.union_sdiff_of_subset hK_fin
    rw [← Finset.prod_union hdisj, hunion]
  have hP'_le : ∏ p ∈ P', beta p ≤ ∏ r ∈ R, B r := root_product_bound hV
  -- Any odd prime != 257 dividing r + 1 for r in R lies in qs
  have hroot_fac : ∀ r ∈ R, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 257 → c ∣ r + 1 → c ∈ qs := by
    intro r hr c hc hc2 hc257 hd
    obtain ⟨hrP', hrR⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrP, hrnK⟩ := Finset.mem_sdiff.mp hrP'
    have hcP : c ∈ P := hV.closed c hc hc2 hc257 r hrP hd
    have hcnP' : c ∉ P' := fun h => hrR c h hd
    have hcK : c ∈ K := by
      have : c ∈ K.toFinset := by
        by_contra h
        exact hcnP' (Finset.mem_sdiff.mpr ⟨hcP, h⟩)
      exact List.mem_toFinset.mp this
    have hnoK : ∀ p ∈ K, ¬ c ∣ p + 1 := by
      intro p hp hd'
      have heq := hV.uniq c hc hc2 hc257 p (hK_sub p hp) r hrP hd' hd
      exact hrnK (List.mem_toFinset.mpr (heq ▸ hp))
    rw [List.all_eq_true] at havail_cov
    have h1 := havail_cov c hcK
    have hall : (K.all fun p => decide (¬ c ∣ p + 1)) = true :=
      List.all_eq_true.mpr fun p hp => decide_eq_true (hnoK p hp)
    rw [if_pos hall, decide_eq_true_eq] at h1
    exact h1
  -- Split R into R0 and R1
  let R0 := R.filter (fun r => ∀ q ∈ qs, ¬ q ∣ r + 1)
  let R1 := R.filter (fun r => ¬ ∀ q ∈ qs, ¬ q ∣ r + 1)
  have hR_split : ∏ r ∈ R, B r = (∏ r ∈ R0, B r) * (∏ r ∈ R1, B r) :=
    (Finset.prod_filter_mul_prod_filter_not R _ B).symm
  -- Form of every r in R0
  have hR0_form : ∀ r ∈ R0, ∃ u v, 1 ≤ u ∧ r + 1 = 2 ^ u * 257 ^ v := by
    intro r hr0
    obtain ⟨hrR, hnoq⟩ := Finset.mem_filter.mp hr0
    have hrP : r ∈ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hrR).1).1
    have hodd : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ r + 1 → c = 257 := by
      intro c hc hc2 hd
      by_contra hc257
      exact hnoq c (hroot_fac r hrR c hc hc2 hc257 hd) hd
    obtain ⟨u, v, heq⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega : r + 1 ≠ 0) hodd
    have hu1 : 1 ≤ u := by
      by_contra hu0
      have hu : u = 0 := by omega
      subst hu
      have h2r : 2 ∣ r + 1 := by
        rcases (hV.pr r hrP).1.eq_two_or_odd with h | h
        · exact absurd h (hV.pr r hrP).2.1
        · omega
      rw [heq, pow_zero, one_mul] at h2r
      have := Nat.prime_two.dvd_of_dvd_pow h2r
      omega
    exact ⟨u, v, hu1, heq⟩
  -- Bound R0 = R0_small * R0_big
  let R0s := R0.filter (fun r => r < 130000)
  let R0b := R0.filter (fun r => ¬ r < 130000)
  have hR0_split : ∏ r ∈ R0, B r = (∏ r ∈ R0s, B r) * (∏ r ∈ R0b, B r) :=
    (Finset.prod_filter_mul_prod_filter_not R0 _ B).symm
  have hR0s_sub : R0s ⊆ r0.toFinset := by
    intro r hr
    obtain ⟨hr0, hlt⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrR, _⟩ := Finset.mem_filter.mp hr0
    obtain ⟨hrP', _⟩ := Finset.mem_filter.mp hrR
    obtain ⟨hrP, hrnK⟩ := Finset.mem_sdiff.mp hrP'
    obtain ⟨u, v, hu1, heq⟩ := hR0_form r hr0
    have hmemAll : r ∈ r0All := r0_small_mem (hV.pr r hrP).1 hlt hu1 heq
    have hrK : r ∉ K := fun h => hrnK (List.mem_toFinset.mpr h)
    have hrF : r ∉ F := fun h => hF_disj r h hrP
    have hrcut : p_cut < r := hcut_all r hrP'
    rw [List.all_eq_true] at hr0_cov
    have h1 := hr0_cov r hmemAll
    rw [if_pos hrcut, if_neg hrK, if_neg hrF, decide_eq_true_eq] at h1
    exact List.mem_toFinset.mpr h1
  have hr0_ge2' : ∀ r ∈ r0.toFinset, 2 ≤ r := by
    intro r hr
    rw [List.all_eq_true] at hr0_ge2
    exact decide_eq_true_eq.mp (hr0_ge2 r (List.mem_toFinset.mp hr))
  have hR0s_le : ∏ r ∈ R0s, B r ≤ (r0.map B).prod := by
    rw [← finset_prod_toFinset B r0 hr0_nd]
    exact Finset.prod_le_prod_of_subset_of_one_le hR0s_sub
      (fun r hr => B_nonneg (hr0_ge2' r (hR0s_sub hr)))
      (fun r hr _ => one_le_B (hr0_ge2' r hr))
  have hR0b_le : ∏ r ∈ R0b, B r ≤ tailConst :=
    r0_big_bound
      (fun r hr => by have := (Finset.mem_filter.mp hr).2; omega)
      (fun r hr => hR0_form r (Finset.mem_filter.mp hr).1)
  have hR0b_nn : 0 ≤ ∏ r ∈ R0b, B r :=
    Finset.prod_nonneg fun r hr => B_nonneg (by have := (Finset.mem_filter.mp hr).2; omega)
  have hr0_nn : 0 ≤ (r0.map B).prod := by
    rw [← finset_prod_toFinset B r0 hr0_nd]
    exact Finset.prod_nonneg fun r hr => B_nonneg (hr0_ge2' r hr)
  have hR0_le : ∏ r ∈ R0, B r ≤ (r0.map B).prod * tailConst := by
    rw [hR0_split]
    exact mul_le_mul hR0s_le hR0b_le hR0b_nn hr0_nn
  -- Bound R1 via injective donor map into avail
  have havail_sub' : ∀ x ∈ avail, x.1 ∈ K ∧ 2 ≤ x.2 := fun x hx =>
    decide_eq_true_eq.mp ((List.all_eq_true.mp havail_sub) x hx)
  have hqs_P : ∀ c ∈ qs, c ∈ P := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    exact hK_sub x.1 (havail_sub' x hx).1
  have havail_lb : ∀ r ∈ R, ∀ x ∈ avail, x.1 ∣ r + 1 → x.2 ≤ r := by
    intro r hrR x hx hdq
    by_contra hltL
    have hrL : r < x.2 := by omega
    obtain ⟨hrP', _⟩ := Finset.mem_filter.mp hrR
    obtain ⟨hrP, hrnK⟩ := Finset.mem_sdiff.mp hrP'
    have hrK : r ∉ K := fun h => hrnK (List.mem_toFinset.mpr h)
    have hrF : r ∉ F := fun h => hF_disj r h hrP
    have hrcut : p_cut < r := hcut_all r hrP'
    -- Unpack checkAvail at x
    have hca := List.all_eq_true.mp hcheck_av x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hca
    obtain ⟨⟨hL2, hL130⟩, hsub_all⟩ := hca
    let sub := (qs.erase x.1).filter (fun c => decide (c ∣ r + 1))
    have hsub_mem : sub ∈ (qs.erase x.1).sublists :=
      List.mem_sublists.mpr (List.filter_sublist)
    have hq_mem_qs : x.1 ∈ qs := List.mem_map.mpr ⟨x, hx, rfl⟩
    have hq_notin_erase : x.1 ∉ qs.erase x.1 := List.Nodup.not_mem_erase hqs_nd
    have hq_notin_sub : x.1 ∉ sub := fun h => hq_notin_erase (List.mem_of_mem_filter h)
    have hsub_nd : sub.Nodup := (hqs_nd.erase x.1).filter _
    have hlist_nd : (x.1 :: sub).Nodup := List.nodup_cons.mpr ⟨hq_notin_sub, hsub_nd⟩
    have hlist_mem_qs : ∀ c ∈ x.1 :: sub, c ∈ qs := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hcs
      · exact hq_mem_qs
      · exact List.mem_of_mem_erase (List.mem_of_mem_filter hcs)
    have hlist_pr : ∀ c ∈ x.1 :: sub, c.Prime ∧ c ≠ 2 ∧ c ≠ 257 :=
      fun c hc => hV.pr c (hqs_P c (hlist_mem_qs c hc))
    have hlist_dvd : ∀ c ∈ x.1 :: sub, c ∣ r + 1 := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hcs
      · exact hdq
      · exact decide_eq_true_eq.mp (List.mem_filter.mp hcs).2
    let d := x.1 * sub.prod
    have hd_eq : d = (x.1 :: sub).prod := (List.prod_cons).symm
    have hd_dvd : d ∣ r + 1 := by
      rw [hd_eq]
      exact prod_dvd_of_nodup_prime (x.1 :: sub) hlist_nd (fun c hc => (hlist_pr c hc).1) hlist_dvd
    have hd_pos : 0 < d := by
      rw [hd_eq]
      exact List.prod_pos fun c hc => (hlist_pr c hc).1.pos
    have hq_pos : 0 < (r + 1) / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
    have hquot_odd : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ (r + 1) / d → c = 257 := by
      intro c hc hc2 hcd
      by_contra hc257
      have hcr : c ∣ r + 1 := hcd.trans (Nat.div_dvd_of_dvd hd_dvd)
      have hcqs : c ∈ qs := hroot_fac r hrR c hc hc2 hc257 hcr
      have hclist : c ∈ x.1 :: sub := by
        by_cases hcx : c = x.1
        · exact hcx ▸ List.mem_cons_self ..
        · apply List.mem_cons_of_mem
          exact List.mem_filter.mpr ⟨(List.mem_erase_of_ne hcx).mpr hcqs, decide_eq_true hcr⟩
      have hcd1 : c ∣ d := by
        rw [hd_eq]
        exact List.dvd_prod hclist
      have hcsq : c * c ∣ r + 1 := by
        have h1 := mul_dvd_mul hcd1 hcd
        rwa [Nat.mul_div_cancel' hd_dvd] at h1
      exact hV.sq c hc hc2 hc257 r hrP hcsq
    obtain ⟨u, v, hquot_eq⟩ := two_pow_mul_pow_of_odd_primes_eq hq_pos.ne' hquot_odd
    have hmul_eq : r + 1 = 2 ^ u * 257 ^ v * d := by
      calc r + 1 = ((r + 1) / d) * d := (Nat.div_mul_cancel hd_dvd).symm
        _ = 2 ^ u * 257 ^ v * d := by rw [hquot_eq]
    have hu1 : 1 ≤ u := by
      by_contra hu0
      have hu : u = 0 := by omega
      subst hu
      have h2r : 2 ∣ r + 1 := by
        rcases (hV.pr r hrP).1.eq_two_or_odd with h | h
        · exact absurd h (hV.pr r hrP).2.1
        · omega
      rw [hmul_eq, pow_zero, one_mul] at h2r
      rcases Nat.prime_two.dvd_mul.mp h2r with h257 | h2d
      · have := Nat.prime_two.dvd_of_dvd_pow h257; omega
      · rw [hd_eq] at h2d
        obtain ⟨c, hc, h2c⟩ := (Prime.dvd_prod_iff Nat.prime_two.prime).mp h2d
        have hce := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hlist_pr c hc).1).mp h2c
        exact (hlist_pr c hc).2.1 hce.symm
    have h2d : 2 * d ≤ x.2 := by
      have h1 : 2 ≤ 2 ^ u := by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hu1
        simpa using this
      have h2 : 1 ≤ 257 ^ v := Nat.one_le_pow v 257 (by norm_num)
      have h3 : 2 * 1 ≤ 2 ^ u * 257 ^ v := Nat.mul_le_mul h1 h2
      have h4 : 2 * d ≤ 2 ^ u * 257 ^ v * d := by
        simpa using Nat.mul_le_mul_right d h3
      omega
    have hv2 : v < 2 := by
      by_contra h
      have h1 : 2 ≤ 2 ^ u := by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hu1
        simpa using this
      have h2 : 257 ^ 2 ≤ 257 ^ v := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 * 257 ^ 2 ≤ 2 ^ u * 257 ^ v := Nat.mul_le_mul h1 h2
      have h4 : 2 * 257 ^ 2 * 1 ≤ 2 ^ u * 257 ^ v * d := Nat.mul_le_mul h3 hd_pos
      omega
    have hu17 : u < 17 := by
      by_contra h
      have h1 : 2 ^ 17 ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 1 ≤ 257 ^ v := Nat.one_le_pow v 257 (by norm_num)
      have h3 : 2 ^ 17 * 1 ≤ 2 ^ u * 257 ^ v := Nat.mul_le_mul h1 h2
      have h4 : 2 ^ 17 * 1 ≤ 2 ^ u * 257 ^ v * d := Nat.mul_le_mul h3 hd_pos
      omega
    have h1 := List.all_eq_true.mp hsub_all sub hsub_mem
    have h2d' : 2 * (x.1 * sub.prod) ≤ x.2 := h2d
    simp only [if_pos h2d'] at h1
    have hvmem : v ∈ ([0, 1] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have h2 := List.all_eq_true.mp h1 v hvmem
    have h3 := List.all_eq_true.mp h2 u (List.mem_range.mpr hu17)
    have hmul_eq' : 2 ^ u * 257 ^ v * (x.1 * sub.prod) = r + 1 := hmul_eq.symm
    simp only [if_pos hu1, hmul_eq'] at h3
    exact checkCand_sound h3 (hV.pr r hrP).1 hrL hrcut hrK hrF
  let donor : ℕ → ℕ × ℕ := fun r =>
    if h : ∃ x ∈ avail, x.1 ∣ r + 1 then Classical.choose h else (0, 0)
  have hR1_ex : ∀ r ∈ R1, ∃ x ∈ avail, x.1 ∣ r + 1 := by
    intro r hr1
    obtain ⟨_, hex⟩ := Finset.mem_filter.mp hr1
    push Not at hex
    obtain ⟨q, hq, hd⟩ := hex
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    exact ⟨x, hx, hd⟩
  have hdonor_spec : ∀ r ∈ R1, donor r ∈ avail ∧ (donor r).1 ∣ r + 1 := fun r hr1 => by
    have h := hR1_ex r hr1
    simpa only [donor, dif_pos h] using Classical.choose_spec h
  have hdonor_inj : Set.InjOn donor (R1 : Set ℕ) := by
    intro r hr r' hr' heq
    have h1 := hdonor_spec r hr
    have h2 := hdonor_spec r' hr'
    rw [heq] at h1
    have hxP : (donor r').1 ∈ P := hK_sub _ (havail_sub' _ h2.1).1
    have hc := hV.pr _ hxP
    have hrP : r ∈ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
    have hr'P : r' ∈ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr').1).1).1
    exact hV.uniq _ hc.1 hc.2.1 hc.2.2 r hrP r' hr'P h1.2 h2.2
  have havail_nd : avail.Nodup := List.Nodup.of_map Prod.fst hqs_nd
  have hR1_le : ∏ r ∈ R1, B r ≤ (avail.map (fun x => B x.2)).prod := by
    have h1 : ∏ r ∈ R1, B r ≤ ∏ r ∈ R1, B (donor r).2 := by
      apply Finset.prod_le_prod
      · intro r hr
        have hrP : r ∈ P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
        exact B_nonneg (hV.pr r hrP).1.two_le
      · intro r hr
        have hs := hdonor_spec r hr
        have hle := havail_lb r (Finset.mem_filter.mp hr).1 (donor r) hs.1 hs.2
        exact B_anti (havail_sub' _ hs.1).2 hle
    have h2 : ∏ r ∈ R1, B (donor r).2 = ∏ x ∈ R1.image donor, B x.2 :=
      (Finset.prod_image (f := fun x : ℕ × ℕ => B x.2) hdonor_inj).symm
    have himg_sub : R1.image donor ⊆ avail.toFinset := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      exact List.mem_toFinset.mpr (hdonor_spec r hr).1
    have h3 : ∏ x ∈ R1.image donor, B x.2 ≤ ∏ x ∈ avail.toFinset, B x.2 :=
      Finset.prod_le_prod_of_subset_of_one_le himg_sub
        (fun x hx => B_nonneg (havail_sub' x (List.mem_toFinset.mp (himg_sub hx))).2)
        (fun x hx _ => one_le_B (havail_sub' x (List.mem_toFinset.mp hx)).2)
    have h4 : ∏ x ∈ avail.toFinset, B x.2 = (avail.map (fun x => B x.2)).prod :=
      finset_prod_toFinset (fun x => B x.2) avail havail_nd
    exact h1.trans (h2.le.trans (h3.trans h4.le))
  -- Combine all bounds
  have hR1_nn : 0 ≤ ∏ r ∈ R1, B r :=
    Finset.prod_nonneg fun r hr =>
      B_nonneg (hV.pr r (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1).1.two_le
  have hR0_nn : 0 ≤ (r0.map B).prod * tailConst := mul_nonneg hr0_nn (by unfold tailConst; positivity)
  have hR_le : ∏ r ∈ R, B r ≤ (r0.map B).prod * tailConst * (avail.map (fun x => B x.2)).prod := by
    rw [hR_split]
    exact mul_le_mul hR0_le hR1_le hR1_nn hR0_nn
  have hK_nn : 0 ≤ (K.map beta).prod := by
    rw [← hK_prod]
    exact Finset.prod_nonneg fun p _ => le_trans zero_le_one (one_le_beta p)
  have hfinal : ∏ p ∈ P, beta p ≤
      (K.map beta).prod * (r0.map B).prod * tailConst * (avail.map (fun x => B x.2)).prod := by
    rw [hP_split, hK_prod]
    have := mul_le_mul_of_nonneg_left (hP'_le.trans hR_le) hK_nn
    linarith
  linarith [hV.prod_ge, hfinal, hub]

private theorem validP_of_case {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (he32 : n.factorization 257 % 32 = 0)
    (ha24 : 24 ≤ padicValNat 2 n) :
    ValidP ((n.primeFactors.erase 2).filter fun r => ¬ r ∈ ({257} : Finset ℕ)) := by
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨h257n, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have h257pf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, h257n, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h257pf (by decide) hsimple
  let P := (n.primeFactors.erase 2).filter fun r => ¬ r ∈ ({257} : Finset ℕ)
  let a := n.factorization 2
  let e := n.factorization 257
  have ha_ge : 24 ≤ a := by
    dsimp only [a]
    rwa [Nat.factorization_def n Nat.prime_two]
  have he_pos : 0 < e := hz.factorization_pos_of_dvd hn.2.ne' h257n
  have he_ge : 4 ≤ e := by omega
  have hCore : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨S1, -, S3, -, -, S6, -, -⟩ := facts hP hCore E
  have hEq : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) * ∏ p ∈ P, beta p = 2 := by
    have hpos : ∀ p ∈ P, (0 : ℚ) < p := fun p hp => by exact_mod_cast (hP p hp).1.pos
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos hpos
    have eP : ∏ p ∈ P, beta p = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := hpos p hp
      unfold beta
      field_simp
    have hcast : ((2 : ℚ) ^ a + 1) * (1 + (257 : ℚ) ^ e) * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (a + 1) * (257 : ℚ) ^ e * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have h2a : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
    have h257e : (0 : ℚ) < (257 : ℚ) ^ e := by positivity
    rw [eP]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hXpos : 0 < ∏ p ∈ P, beta p := Finset.prod_pos fun p hp => beta_pos (hP p hp).1.pos
  have hf1 : (1 : ℚ) < 1 + 1 / (2 : ℚ) ^ a := by
    have : (0 : ℚ) < 1 / (2 : ℚ) ^ a := by positivity
    linarith
  have hf2 : (1 : ℚ) < 1 + 1 / (257 : ℚ) ^ e := by
    have : (0 : ℚ) < 1 / (257 : ℚ) ^ e := by positivity
    linarith
  have hprod_lt : ∏ p ∈ P, beta p < 2 := by
    have h1 : (1 : ℚ) < (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) := by
      calc (1 : ℚ) < 1 + 1 / (2 : ℚ) ^ a := hf1
        _ = (1 + 1 / (2 : ℚ) ^ a) * 1 := (mul_one _).symm
        _ < (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) :=
          mul_lt_mul_of_pos_left hf2 (by positivity)
    calc ∏ p ∈ P, beta p = 1 * ∏ p ∈ P, beta p := (one_mul _).symm
      _ < (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) * ∏ p ∈ P, beta p :=
        mul_lt_mul_of_pos_right h1 hXpos
      _ = 2 := hEq
  have hprod_ge : (1999999 : ℚ) / 1000000 ≤ ∏ p ∈ P, beta p := by
    have h2pow : (2 : ℚ) ^ 24 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha_ge
    have h257pow : (257 : ℚ) ^ 4 ≤ (257 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he_ge
    have h1 : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 24 := by
      have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (2 : ℚ) ^ 24) h2pow
      linarith
    have h2 : 1 + 1 / (257 : ℚ) ^ e ≤ 1 + 1 / (257 : ℚ) ^ 4 := by
      have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (257 : ℚ) ^ 4) h257pow
      linarith
    have h12 : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) ≤
        (1 + 1 / (2 : ℚ) ^ 24) * (1 + 1 / (257 : ℚ) ^ 4) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have hnum : (1 + 1 / (2 : ℚ) ^ 24) * (1 + 1 / (257 : ℚ) ^ 4) *
        ((1999999 : ℚ) / 1000000) ≤ 2 := by norm_num
    by_contra hlt
    push Not at hlt
    have hmul : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) * (∏ p ∈ P, beta p) <
        (1 + 1 / (2 : ℚ) ^ 24) * (1 + 1 / (257 : ℚ) ^ 4) * ((1999999 : ℚ) / 1000000) := by
      have hposF : (0 : ℚ) < (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) := by positivity
      calc (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) * (∏ p ∈ P, beta p)
          < (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (257 : ℚ) ^ e) * ((1999999 : ℚ) / 1000000) :=
            mul_lt_mul_of_pos_left hlt hposF
        _ ≤ (1 + 1 / (2 : ℚ) ^ 24) * (1 + 1 / (257 : ℚ) ^ 4) * ((1999999 : ℚ) / 1000000) :=
            mul_le_mul_of_nonneg_right h12 (by norm_num)
    linarith
  refine ⟨fun p hp => ⟨(hP p hp).1, (hP p hp).2, fun h => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton.mpr h)⟩,
    fun c hc hc2 hc257 p hp hd => S1 c hc hc2 (fun h => hc257 (Finset.mem_singleton.mp h)) p hp hd,
    fun c hc hc2 hc257 p hp q hq hd1 hd2 => S3 c hc hc2 (fun h => hc257 (Finset.mem_singleton.mp h)) p hp q hq hd1 hd2,
    fun c hc hc2 hc257 p hp => S6 c hc hc2 (fun h => hc257 (Finset.mem_singleton.mp h)) p hp,
    hprod_lt, hprod_ge⟩

private theorem mem_P_of_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h2 : p ≠ 2) (h257 : p ≠ 257)
    (hd : p ∣ n) : p ∈ (n.primeFactors.erase 2).filter fun r => ¬ r ∈ ({257} : Finset ℕ) :=
  Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩⟩,
    fun h => h257 (Finset.mem_singleton.mp h)⟩

private theorem dvd_of_mem_P {n p : ℕ}
    (hp : p ∈ (n.primeFactors.erase 2).filter fun r => ¬ r ∈ ({257} : Finset ℕ)) : p ∣ n :=
  Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)

private theorem force_31 {P : Finset ℕ} (hV : ValidP P)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∉ P) (h19 : 19 ∈ P) : 31 ∈ P := by
  by_contra h31
  by_cases h37 : 37 ∈ P
  · by_cases h127 : 127 ∈ P
    · exact reject_leaf hV [3, 5, 7, 19, 37, 127] [13, 31] 262
        [(7, 1777), (37, 8287), (127, 1777)] [4111, 8191, 16447]
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> assumption)
        (by decide)
        (by simp only [List.map, List.prod_cons, List.prod_nil, beta]; norm_num)
        (by simp only [List.map, List.prod_cons, List.prod_nil, beta, B, tailConst]; norm_num)
    · exact reject_leaf hV [3, 5, 7, 19, 37] [13, 31, 127] 85
        [(7, 223), (37, 8287)] [4111, 8191, 16447]
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> assumption)
        (by decide)
        (by simp only [List.map, List.prod_cons, List.prod_nil, beta]; norm_num)
        (by simp only [List.map, List.prod_cons, List.prod_nil, beta, B, tailConst]; norm_num)
  · by_cases h127 : 127 ∈ P
    · exact reject_leaf hV [3, 5, 7, 19, 127] [13, 31, 37] 32
        [(7, 223), (19, 151), (127, 1777)] [4111, 8191, 16447]
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> assumption)
        (by decide)
        (by simp only [List.map, List.prod_cons, List.prod_nil, beta]; norm_num)
        (by simp only [List.map, List.prod_cons, List.prod_nil, beta, B, tailConst]; norm_num)
    · exact reject_leaf hV [3, 5, 7, 19] [13, 31, 37, 127] 25
        [(7, 223), (19, 151)] [4111, 8191, 16447]
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> assumption)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> assumption)
        (by decide)
        (by simp only [List.map, List.prod_cons, List.prod_nil, beta]; norm_num)
        (by simp only [List.map, List.prod_cons, List.prod_nil, beta, B, tailConst]; norm_num)

private theorem force_223 {P : Finset ℕ} (hV : ValidP P)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∉ P) (h19 : 19 ∈ P) (h31 : 31 ∈ P) :
    223 ∈ P := by
  by_contra h223
  by_cases h433 : 433 ∈ P
  · by_cases h607 : 607 ∈ P
    · by_cases h1213 : 1213 ∈ P
      · exact reject_leaf hV [3, 5, 7, 19, 31, 433, 607, 1213] [13, 223] 557
          [(433, 3463), (1213, 130000)] [4111, 8191, 16447]
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl <;> assumption)
          (by decide)
          (by simp only [List.map, List.prod_cons, List.prod_nil, beta]; norm_num)
          (by simp only [List.map, List.prod_cons, List.prod_nil, beta, B, tailConst]; norm_num)
      · exact reject_leaf hV [3, 5, 7, 19, 31, 433, 607] [13, 223, 1213] 381
          [(433, 3463), (607, 19423)] [4111, 8191, 16447]
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl <;> assumption)
          (by decide)
          (by simp only [List.map, List.prod_cons, List.prod_nil, beta]; norm_num)
          (by simp only [List.map, List.prod_cons, List.prod_nil, beta, B, tailConst]; norm_num)
    · exact reject_leaf hV [3, 5, 7, 19, 31, 433] [13, 223, 607] 234
        [(19, 16453), (433, 3463)] [4111, 8191, 16447]
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> assumption)
        (by decide)
        (by simp only [List.map, List.prod_cons, List.prod_nil, beta]; norm_num)
        (by simp only [List.map, List.prod_cons, List.prod_nil, beta, B, tailConst]; norm_num)
  · by_cases h607 : 607 ∈ P
    · by_cases h991 : 991 ∈ P
      · exact reject_leaf hV [3, 5, 7, 19, 31, 607, 991] [13, 223, 433] 254
          [(7, 3583), (607, 1213), (991, 7927)] [4111, 8191, 16447]
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl <;> assumption)
          (by decide)
          (by simp only [List.map, List.prod_cons, List.prod_nil, beta]; norm_num)
          (by simp only [List.map, List.prod_cons, List.prod_nil, beta, B, tailConst]; norm_num)
      · exact reject_leaf hV [3, 5, 7, 19, 31, 607] [13, 223, 433, 991] 202
          [(7, 3583), (31, 3967), (607, 1213)] [4111, 8191, 16447]
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl <;> assumption)
          (by decide)
          (by simp only [List.map, List.prod_cons, List.prod_nil, beta]; norm_num)
          (by simp only [List.map, List.prod_cons, List.prod_nil, beta, B, tailConst]; norm_num)
    · by_cases h991 : 991 ∈ P
      · exact reject_leaf hV [3, 5, 7, 19, 31, 991] [13, 223, 433, 607] 179
          [(7, 1063), (19, 1063), (991, 7927)] [4111, 8191, 16447]
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl <;> assumption)
          (by decide)
          (by simp only [List.map, List.prod_cons, List.prod_nil, beta]; norm_num)
          (by simp only [List.map, List.prod_cons, List.prod_nil, beta, B, tailConst]; norm_num)
      · exact reject_leaf hV [3, 5, 7, 19, 31] [13, 223, 433, 607, 991] 151
          [(7, 1063), (19, 1063), (31, 3967)] [4111, 8191, 16447]
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by decide)
          (by simp only [List.map, List.prod_cons, List.prod_nil, beta]; norm_num)
          (by simp only [List.map, List.prod_cons, List.prod_nil, beta, B, tailConst]; norm_num)

private theorem force_607_or_991 {P : Finset ℕ} (hV : ValidP P)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∉ P) (h19 : 19 ∈ P)
    (h31 : 31 ∈ P) (h223 : 223 ∈ P) : 607 ∈ P ∨ 991 ∈ P := by
  by_contra h
  push Not at h
  obtain ⟨h607, h991⟩ := h
  by_cases h1783 : 1783 ∈ P
  · by_cases h3967 : 3967 ∈ P
    · by_cases h4111 : 4111 ∈ P
      · by_cases h7933 : 7933 ∈ P
        · exact reject_leaf hV [3, 5, 7, 19, 31, 223, 1783, 3967, 4111, 7933] [13, 607, 991] 1093
            [(19, 19531), (1783, 130000), (4111, 8221), (7933, 63463)] [8191, 16447]
            (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
            (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl | rfl <;> assumption)
            (by decide)
            (by simp only [List.map, List.prod_cons, List.prod_nil, beta]; norm_num)
            (by simp only [List.map, List.prod_cons, List.prod_nil, beta, B, tailConst]; norm_num)
        · exact reject_leaf hV [3, 5, 7, 19, 31, 223, 1783, 3967, 4111] [13, 607, 991, 7933] 961
            [(19, 19531), (1783, 130000), (3967, 126943), (4111, 8221)] [8191, 16447]
            (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
            (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl | rfl | rfl <;> assumption)
            (by decide)
            (by simp only [List.map, List.prod_cons, List.prod_nil, beta]; norm_num)
            (by simp only [List.map, List.prod_cons, List.prod_nil, beta, B, tailConst]; norm_num)
      · exact reject_leaf hV [3, 5, 7, 19, 31, 223, 1783, 3967] [13, 607, 991, 4111] 778
          [(19, 19531), (1783, 130000), (3967, 7933)] [8191, 16447]
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
          (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl | rfl <;> assumption)
          (by decide)
          (by simp only [List.map, List.prod_cons, List.prod_nil, beta]; norm_num)
          (by simp only [List.map, List.prod_cons, List.prod_nil, beta, B, tailConst]; norm_num)
    · exact reject_leaf hV [3, 5, 7, 19, 31, 223, 1783] [13, 607, 991, 3967] 650
        [(19, 19531), (31, 63487), (1783, 130000)] [4111, 8191, 16447]
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> assumption)
        (by decide)
        (by simp only [List.map, List.prod_cons, List.prod_nil, beta]; norm_num)
        (by simp only [List.map, List.prod_cons, List.prod_nil, beta, B, tailConst]; norm_num)
  · exact reject_leaf hV [3, 5, 7, 19, 31, 223] [13, 607, 991, 1783] 476
      [(19, 19531), (31, 3967), (223, 130000)] [4111, 8191, 16447]
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> assumption)
      (by decide)
      (by simp only [List.map, List.prod_cons, List.prod_nil, beta]; norm_num)
      (by simp only [List.map, List.prod_cons, List.prod_nil, beta, B, tailConst]; norm_num)

end Erdos1052H1Support

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R2.H1 := by
  intro n ⟨hn, hs, he32, _ha16, ha24, h3, h5, h7, h13, h19⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have hV := Erdos1052H1Support.validP_of_case hn hs he32 ha24
  have h3P := Erdos1052H1Support.mem_P_of_dvd hn0 (by norm_num) (by decide) (by decide) h3
  have h5P := Erdos1052H1Support.mem_P_of_dvd hn0 (by norm_num) (by decide) (by decide) h5
  have h7P := Erdos1052H1Support.mem_P_of_dvd hn0 (by norm_num) (by decide) (by decide) h7
  have h19P := Erdos1052H1Support.mem_P_of_dvd hn0 (by norm_num) (by decide) (by decide) h19
  have h13P : 13 ∉ (n.primeFactors.erase 2).filter fun r => ¬ r ∈ ({257} : Finset ℕ) :=
    fun h => h13 (Erdos1052H1Support.dvd_of_mem_P h)
  have h31P := Erdos1052H1Support.force_31 hV h3P h5P h7P h13P h19P
  have h223P := Erdos1052H1Support.force_223 hV h3P h5P h7P h13P h19P h31P
  have h607_991 := Erdos1052H1Support.force_607_or_991 hV h3P h5P h7P h13P h19P h31P h223P
  refine ⟨Erdos1052H1Support.dvd_of_mem_P h31P, Erdos1052H1Support.dvd_of_mem_P h223P, ?_⟩
  rcases h607_991 with h607P | h991P
  · exact Or.inl (Erdos1052H1Support.dvd_of_mem_P h607P)
  · exact Or.inr (Erdos1052H1Support.dvd_of_mem_P h991P)
