import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2


/-!
# Bounded prime odd parts in the thick repeated-prime branch of Erdős 1052

When 3967 is absent from the simple primes, a simple prime whose successor has
prime odd part must occur below two million.
The new tail estimate separates prime odd parts (at most 44 fibers, each with
fourfold growth) from composite odd parts (a quadratic reciprocal estimate).

The path weights and the small-core comparisons adapt the argument in the merged
`Erdos1052C11.masterU` and `Erdos1052C16.node607_thin` of PR #6451.
The admissibility estimates are reused from the neighboring thick-kernel work
(PRs #42429 and #42857). The composite smooth-number bound is due to our
companion formalization of the least-prime-factor decomposition.
-/


namespace OMA.H2Leaf

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private theorem nonunit_smooth_sum (S V : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 2622 ≤ p)
    (hrec : ∑ p ∈ S, 1 / (p : ℚ) ≤ 1 / 3000)
    (hV : ∀ v ∈ V, v ≠ 0 ∧ v ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ v → p ∈ S) :
    ∑ v ∈ V, 1 / (v : ℚ) ≤ 1 / 2000 := by
  have hminus : ∀ p ∈ S, 0 < (p : ℚ) - 1 := by
    intro p hp
    have hp' : (2622 : ℚ) ≤ p := by exact_mod_cast (hS p hp).2
    linarith
  let x : ℕ → ℚ := fun p => 1 / ((p : ℚ) - 1)
  have hx : ∀ p ∈ S, 0 ≤ x p := fun p hp => div_nonneg zero_le_one (hminus p hp).le
  have hsum : ∑ p ∈ S, x p ≤ 1 / 2250 := by
    calc
      ∑ p ∈ S, x p ≤ ∑ p ∈ S, (4 / 3 : ℚ) * (1 / (p : ℚ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp' : (2622 : ℚ) ≤ p := by exact_mod_cast (hS p hp).2
        rw [← mul_div_assoc, mul_one]
        exact (div_le_div_iff₀ (hminus p hp) (by linarith)).2 (by linarith)
      _ = (4 / 3 : ℚ) * ∑ p ∈ S, 1 / (p : ℚ) := by rw [Finset.mul_sum]
      _ ≤ 1 / 2250 := by linarith
  have hprod : ∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1) ≤ 2001 / 2000 := by
    have hfactor : ∀ p ∈ S, (p : ℚ) / ((p : ℚ) - 1) = 1 + x p := by
      intro p hp
      dsimp [x]
      field_simp [(hminus p hp).ne']
      ring
    rw [Finset.prod_congr rfl hfactor]
    have hprod_nonneg : 0 ≤ ∏ p ∈ S, (1 + x p) :=
      Finset.prod_nonneg fun p hp => add_nonneg zero_le_one (hx p hp)
    have hmul : (2249 / 2250 : ℚ) * ∏ p ∈ S, (1 + x p) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by linarith : (2249 / 2250 : ℚ) ≤
        1 - ∑ p ∈ S, x p) hprod_nonneg).trans (one_sub_sum_mul_prod_le S x hx)
    calc
      ∏ p ∈ S, (1 + x p) ≤ 1 / (2249 / 2250 : ℚ) := by
        apply (le_div_iff₀ (by norm_num)).2
        rw [mul_comm]
        exact hmul
      _ ≤ 2001 / 2000 := by norm_num
  have hVone : 1 ∉ V := fun h => (hV 1 h).2.1 rfl
  have hE := smooth_recip S (fun p hp => (hS p hp).1) (insert 1 V) (by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · refine ⟨by decide, fun p hp hd => ?_⟩
      exact (hp.ne_one (Nat.dvd_one.mp hd)).elim
    · exact ⟨(hV v hv).1, (hV v hv).2.2⟩)
  rw [Finset.sum_insert hVone] at hE
  simp only [Nat.cast_one, div_one] at hE
  linarith

/-- Composite smooth numbers inject into the product of their allowed primes and the
finite set of nonunit quotients obtained by dividing by their least prime factor. -/
theorem composite_smooth_sum (S U : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ 2622 ≤ p)
    (hrec : ∑ p ∈ S, 1 / (p : ℚ) ≤ 1 / 3000)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ¬ u.Prime ∧
      ∀ p : ℕ, p.Prime → p ∣ u → p ∈ S) :
    ∑ u ∈ U, 1 / (u : ℚ) ≤ 1 / 6000000 := by
  let q : ℕ → ℕ := fun u => u / u.minFac
  let V := U.image q
  let f : ℕ → ℕ × ℕ := fun u => (u.minFac, q u)
  have hfac (u : ℕ) : q u * u.minFac = u := Nat.div_mul_cancel (Nat.minFac_dvd u)
  have hV : ∀ v ∈ V, v ≠ 0 ∧ v ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ v → p ∈ S := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hu0, hu1, hcomp, hsmooth⟩ := hU u hu
    refine ⟨?_, ?_, fun p hp hd => hsmooth p hp (hd.trans ?_)⟩
    · intro e
      have h := hfac u
      rw [e, zero_mul] at h
      exact hu0 h.symm
    · intro e
      have h := hfac u
      rw [e, one_mul] at h
      exact hcomp (h ▸ Nat.minFac_prime hu1)
    · exact Nat.div_dvd_of_dvd (Nat.minFac_dvd u)
  have hsub : U.image f ⊆ S ×ˢ V := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_image_of_mem q hu⟩
    exact (hU u hu).2.2.2 _ (Nat.minFac_prime (hU u hu).2.1) (Nat.minFac_dvd u)
  have hf : Function.Injective f := by
    intro u w he
    calc
      u = q u * u.minFac := (hfac u).symm
      _ = q w * w.minFac := congrArg (fun a : ℕ × ℕ => a.2 * a.1) he
      _ = w := hfac w
  calc
    ∑ u ∈ U, 1 / (u : ℚ) =
        ∑ a ∈ U.image f, (1 / (a.1 : ℚ)) * (1 / (a.2 : ℚ)) := by
      rw [Finset.sum_image hf.injOn]
      refine Finset.sum_congr rfl fun u _ => ?_
      change 1 / (u : ℚ) = (1 / (u.minFac : ℚ)) * (1 / (q u : ℚ))
      rw [one_div_mul_one_div, ← Nat.cast_mul, mul_comm, hfac]
    _ ≤ ∑ a ∈ S ×ˢ V, (1 / (a.1 : ℚ)) * (1 / (a.2 : ℚ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = (∑ p ∈ S, 1 / (p : ℚ)) * (∑ v ∈ V, 1 / (v : ℚ)) := by
      rw [Finset.sum_product, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ ≤ 1 / 6000000 := by
      calc
        _ ≤ (1 / 3000 : ℚ) * (1 / 2000 : ℚ) :=
          mul_le_mul hrec (nonunit_smooth_sum S V hS hrec hV)
            (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
        _ = _ := by norm_num

end OMA.H2Leaf


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R2


open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.H2Leaf (composite_smooth_sum)

private theorem primePartLeafTail {S L : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ 2622 ≤ p)
    (h44 : S.card ≤ 44) (hrec : ∑ p ∈ S, 1 / (p : ℚ) ≤ 1 / 3000)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧
      (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ q + 1 → p ∈ S)
    (hNoSmall : ∀ q ∈ L, q < 2000000 → ∀ p ∈ S, ∀ d : ℕ, 1 ≤ d →
      q + 1 ≠ 2 ^ d * p) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - 1 / 16000) := by
  let part : ℕ → ℕ := fun q => (q + 1) / 2 ^ (q + 1).factorization 2
  let U := L.image part
  let fiber : ℕ → Finset ℕ := fun u => L.filter (fun q => part q = u)
  let weight : ℕ → ℚ := fun u => if u.Prime then 8 / 5999992 else 2 / (u : ℚ)
  have hpart (q : ℕ) (hq : q ∈ L) :
      0 < part q ∧ ¬ 2 ∣ part q ∧ part q ≠ 1 ∧ 1 ≤ (q + 1).factorization 2 ∧
        q + 1 = 2 ^ (q + 1).factorization 2 * part q := by
    refine ⟨Nat.ordCompl_pos 2 (by omega), Nat.not_dvd_ordCompl Nat.prime_two (by omega),
      (hL q hq).2.2.1, Nat.prime_two.factorization_pos_of_dvd (by omega) (hL q hq).1, ?_⟩
    exact (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm
  have hU (u : ℕ) (hu : u ∈ U) : u ≠ 0 ∧ u ≠ 1 ∧
      (∀ p : ℕ, p.Prime → p ∣ u → p ∈ S) ∧ 2622 ≤ u ∧ u % 3 ≠ 0 := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨h0, hodd, h1, _, _⟩ := hpart q hq
    have hs (p : ℕ) (hp : p.Prime) (hd : p ∣ part q) : p ∈ S :=
      (hL q hq).2.2.2 p hp (fun e => hodd (e ▸ hd)) (hd.trans (Nat.ordCompl_dvd (q + 1) 2))
    have hlo := (hS _ (hs _ (Nat.minFac_prime h1) (Nat.minFac_dvd _))).2
    refine ⟨h0.ne', h1, hs, hlo.trans (Nat.minFac_le h0), ?_⟩
    intro h3
    have := (hS 3 (hs 3 (by decide) (Nat.dvd_of_mod_eq_zero h3))).2
    omega
  have hfiber (u : ℕ) (q : ℕ) (hq : q ∈ fiber u) :
      (q + 1) % 3 = 2 ∧ ∃ d, 1 ≤ d ∧ q + 1 = 2 ^ d * u := by
    obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
    obtain ⟨_, _, _, hd, he⟩ := hpart q hqL
    exact ⟨(hL q hqL).2.1, _, hd, hqu ▸ he⟩
  have hweight (u : ℕ) (hu : u ∈ U) :
      ∏ q ∈ fiber u, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 + weight u := by
    obtain ⟨hu0, hu1, hus, hulo, hu3⟩ := hU u hu
    by_cases hp : u.Prime
    · have huS := hus u hp dvd_rfl
      have hlower : ∀ q ∈ fiber u, 2000000 ≤ q + 1 := by
        intro q hq
        obtain ⟨_, d, hd, he⟩ := hfiber u q hq
        have hqL := (Finset.mem_filter.mp hq).1
        by_contra! hsmall
        exact hNoSmall q hqL (by omega) u huS d hd he
      have hquad : ∀ q ∈ fiber u, ∀ q' ∈ fiber u, q < q' → 4 * (q + 1) ≤ q' + 1 := by
        intro q hq q' hq' hlt
        obtain ⟨h3, d, _, he⟩ := hfiber u q hq
        obtain ⟨h3', d', _, he'⟩ := hfiber u q' hq'
        have hdd : d < d' := by
          by_contra! h
          have hle := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) h)
          omega
        have hskip : d + 2 ≤ d' := by
          by_contra! h
          have e : d' = d + 1 := by omega
          rw [e, pow_succ] at he'
          have heq : q' + 1 = 2 * (q + 1) := by rw [he', he]; ring
          omega
        have hle := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hskip)
        rw [show 2 ^ (d + 2) * u = 4 * (2 ^ d * u) by ring] at hle
        omega
      simpa [weight, hp] using
        (quad_tail (fiber u).card (fiber u) 2000000 rfl (by decide) hlower hquad).trans
          (show (3 : ℚ) * (2000000 : ℕ) / (3 * (2000000 : ℕ) - 8) ≤ 1 + 8 / 5999992 by norm_num)
    · have hb := fiber3 (by omega : 3 ≤ u) hu3 (fiber u) (hfiber u)
      have hx := xw_le (c := 2622) (by decide) hulo
      have he : (4 / 3 * (3 * (2622 : ℚ) / (3 * (2622 : ℚ) - 4)) : ℚ) ≤ 2 := by norm_num
      have hx' := hx.trans (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1 / (u : ℚ)))
      exact hb.trans (by simpa [weight, hp, div_eq_mul_inv] using add_le_add_left hx' 1)
  have hnonneg (u : ℕ) (_ : u ∈ U) : 0 ≤ weight u := by
    dsimp [weight]
    split_ifs <;> positivity
  have hsum : ∑ u ∈ U, weight u ≤ 1 / 16000 := by
    classical
    have hsub : U.filter Nat.Prime ⊆ S := by
      intro u hu
      obtain ⟨hu, hp⟩ := Finset.mem_filter.mp hu
      exact (hU u hu).2.2.1 u hp dvd_rfl
    have hc : ((U.filter Nat.Prime).card : ℚ) ≤ 44 := by
      exact_mod_cast (Finset.card_le_card hsub).trans h44
    have hcomp := composite_smooth_sum S (U.filter fun u => ¬ u.Prime) hS hrec (by
      intro u h
      obtain ⟨hu, hn⟩ := Finset.mem_filter.mp h
      obtain ⟨h0, h1, hsm, _, _⟩ := hU u hu
      exact ⟨h0, h1, hn, hsm⟩)
    rw [← Finset.sum_filter_add_sum_filter_not U Nat.Prime weight]
    have hpEq : ∑ u ∈ U.filter Nat.Prime, weight u =
        ((U.filter Nat.Prime).card : ℚ) * (8 / 5999992) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun u hu => by simp [weight, (Finset.mem_filter.mp hu).2]
    have hnEq : ∑ u ∈ U.filter (fun a => ¬ a.Prime), weight u =
        2 * ∑ u ∈ U.filter (fun a => ¬ a.Prime), 1 / (u : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      simp only [weight, if_neg (Finset.mem_filter.mp hu).2]
      ring
    rw [hpEq, hnEq]
    linarith
  have hfactor :
      (∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1))) =
        ∏ u ∈ U, ∏ q ∈ fiber u, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
    exact (Finset.prod_fiberwise_of_maps_to (g := part) (t := U)
      (fun q hq => Finset.mem_image_of_mem part hq) _).symm
  rw [hfactor]
  refine (Finset.prod_le_prod (g := fun u => 1 + weight u) (fun u _ => ?_) hweight).trans ?_
  · refine Finset.prod_nonneg fun q hq => ?_
    have hqL := (Finset.mem_filter.mp hq).1
    have : 1 ≤ q := by have := (hL q hqL).1; omega
    have hqrat : (1 : ℚ) ≤ q := by exact_mod_cast this
    exact div_nonneg (by linarith) (by linarith)
  · have h := one_sub_sum_mul_prod_le U weight hnonneg
    have hnon : 0 ≤ ∏ u ∈ U, (1 + weight u) :=
      Finset.prod_nonneg fun u hu => by linarith [hnonneg u hu]
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℚ) - 1 / 16000 ≤
      1 - ∑ u ∈ U, weight u by linarith) hnon]

private theorem one_add_sum_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℚ)
    (ha : ∀ x ∈ s, 0 ≤ a x) :
    1 + ∑ x ∈ s, a x ≤ ∏ x ∈ s, (1 + a x) := by
  induction s using Finset.induction with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.sum_insert hxt, Finset.prod_insert hxt]
    have hx : 0 ≤ a x := ha x (Finset.mem_insert_self x t)
    have ht : 0 ≤ ∑ y ∈ t, a y := Finset.sum_nonneg fun y hy => ha y (Finset.mem_insert_of_mem hy)
    have iht := ih (fun y hy => ha y (Finset.mem_insert_of_mem hy))
    nlinarith


private theorem sum_inv_le_of_adm {N : Finset ℕ}
    (hadm1 : ∀ z ∈ N, 128 ≤ z ∧ N.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097) :
    ((N.card : ℚ) + 3) * ∑ z ∈ N, (1 / (z : ℚ)) ≤ 4 / 2097 := by
  have hle : ∏ z ∈ N, (1 + ((N.card : ℚ) + 3) / (z : ℚ)) ≤
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
    refine Finset.prod_le_prod (fun z _ => by positivity) fun z hz => ?_
    have hz1 : (128 : ℚ) ≤ z := by exact_mod_cast (hadm1 z hz).1
    have hzk : (N.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    have hk0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
    have hden : (0 : ℚ) < (z : ℚ) - 2 - (N.card : ℚ) := by linarith
    have hzpos : (0 : ℚ) < z := by linarith
    rw [show 1 + ((N.card : ℚ) + 3) / (z : ℚ) = ((z : ℚ) + (N.card : ℚ) + 3) / (z : ℚ) by
      field_simp; ring]
    rw [div_le_div_iff₀ hzpos hden]
    nlinarith
  have h1 := one_add_sum_le_prod N (fun z => ((N.card : ℚ) + 3) / (z : ℚ))
    (fun z _ => by positivity)
  have h2 : ∑ z ∈ N, (((N.card : ℚ) + 3) / (z : ℚ)) =
      ((N.card : ℚ) + 3) * ∑ z ∈ N, (1 / (z : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  linarith


private lemma card_le_44 {S : Finset ℕ}
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    S.card ≤ 44 := by
  by_contra hlt
  have hk45 : 45 ≤ S.card := by omega
  have h48 : ∏ z ∈ S, (1 + 48 / (z : ℚ)) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    refine Finset.prod_le_prod (fun z _ => by positivity) fun z hz => ?_
    have hz2 := (hadm1 z hz).2
    have hzq : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast hz2
    have hk45q : (45 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hk45
    have hden1 : (0 : ℚ) < (z : ℚ) := by linarith
    have hden2 : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ) := by linarith
    rw [le_div_iff₀ hden2]
    have hmul : (1 + 48 / (z : ℚ)) * ((z : ℚ) - 2 - (S.card : ℚ)) =
        (z : ℚ) + 46 - (S.card : ℚ) - 48 * (2 + (S.card : ℚ)) / (z : ℚ) := by
      field_simp
      ring
    rw [hmul]
    have h48z : 0 ≤ 48 * (2 + (S.card : ℚ)) / (z : ℚ) := by positivity
    linarith
  have hprod48 : ∏ z ∈ S, (1 + 48 / (z : ℚ)) ≤ 2101 / 2097 := h48.trans hadm2
  have hscale := prod_one_add_mul_le S (fun z => 48 / (z : ℚ)) (5 / 48)
    (by norm_num) (by norm_num) (fun z _ => by positivity)
  have heq : ∏ z ∈ S, (1 + (5 : ℚ) / 48 * (48 / (z : ℚ))) = ∏ z ∈ S, (1 + 5 / (z : ℚ)) := by
    refine Finset.prod_congr rfl fun z _ => ?_
    ring
  rw [heq] at hscale
  have hbound : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 1 + 5 / 48 * (2101 / 2097 - 1) := by
    linarith [hscale, hprod48]
  linarith

/-- With `S.card ≤ 44` and `∏ (1 + 5/z) > 5001/5000`, some kernel prime is at most `1100220`. -/
private theorem masterWithLeafTail {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2622 ≤ z)
    (h44 : N.card ≤ 44) (hrec : ∑ z ∈ N, 1 / (z : ℚ) ≤ 1 / 3000)
    (hNoSmall : ∀ q ∈ P, q < 2000000 → ∀ z ∈ N, ∀ d : ℕ, 1 ≤ d →
      q + 1 ≠ 2 ^ d * z)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - 1 / 16000))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - 1 / 16000) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine primePartLeafTail (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) h44 hrec
      (fun q hq => ?_) (fun q hq => hNoSmall q (hLP q (Finset.mem_filter.mp hq).1))
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
    refine mersenne_bound11 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - 1 / 16000) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - 1 / 16000)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - 1 / 16000)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - 1 / 16000))) := by ring
  rw [hEq, e2] at hC
  linarith
private theorem core607WithLeafTail {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2622 ≤ z)
    (h44 : N.card ≤ 44) (hrec : ∑ z ∈ N, 1 / (z : ℚ) ≤ 1 / 3000)
    (hNoSmall : ∀ q ∈ P, q < 2000000 → ∀ z ∈ N, ∀ d : ℕ, 1 ≤ d →
      q + 1 ≠ 2 ^ d * z)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∉ P) :
    False := by
  have hN2100 (z : ℕ) (hz : z ∈ N) : 2100 ≤ z := (by decide : 2100 ≤ 2622).trans (hNb z hz)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hN2100 (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hN2100 (by norm_num)) p hp 607 h607 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h607
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → q ≠ 607 → 2223 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223 e607
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), (p + 1) = 16735272960 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), p = 8371401045 := by decide
    rw [e1, e2] at h
    omega
  -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ 2223 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hN2100 r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223 e607)))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422)))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422))) else
      if p = 19 then 20 / 19 * (608 / 607 * (19424 / 19422)) else
      if p = 607 then 608 / 607 * (19424 / 19422) else
      if p = 7 then 8 / 7 * (224 / 223 * (213634 / 213632)) else
      if p = 223 then 224 / 223 * (213634 / 213632) else
      if p = 31 then 32 / 31 * (37634 / 37632) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (19424 / 19422)) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (19424 / 19422) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (213634 / 213632)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (213634 / 213632) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (37634 / 37632) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e223, if_neg e31, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607
    · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hN2100 r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine masterWithLeafTail hP hN hK hKr hNb h44 hrec hNoSmall E hm T3 β hB ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      obtain rfl : p = 607 := T19 p hp hd
      rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 19423 ≤ p := T607c (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hN2100 (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
        (fun h => by
          have := gap 1213 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          omega)
      rw [b607]
      exact step_ge (t := 19423) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 213633 ≤ p := T223y (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hN2100 (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          omega)
      rw [b223]
      exact step_ge (t := 213633) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      have hge : 37633 ≤ p := T31c (hP p hp).1 hd
        (S4b 31 (by norm_num) (by norm_num) (big_notMem hN2100 (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => by
          have := hs 61 (h ▸ hp) (by norm_num)
          omega)
        (fun h => by
          have := gap 991 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          omega)
        (fun h => h3967 (h ▸ hp))
      rw [b31]
      exact step_ge (t := 37633) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]; norm_num


set_option maxHeartbeats 800000 in
/-- The odd part of the successor of a bounded simple prime is a repeated prime. -/
theorem bounded_prime_part_leaf {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hcap : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n)
    (h31 : 31 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (hsmall : ∀ q, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607)
    (ha : 20 ≤ padicValNat 2 n)
    (hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hc : 3 ≤ S.card)
    (h3967 : ¬ (3967 ∣ n ∧ 3967 ∉ S)) :
    ∃ q z d : ℕ, q.Prime ∧ q ∣ n ∧ n.factorization q = 1 ∧
      q < 2000000 ∧ z ∈ S ∧ 1 ≤ d ∧ d ≤ 9 ∧ q + 1 = 2 ^ d * z ∧ q % 3 = 1 := by
  have hN (z : ℕ) (hz : z ∈ S) : z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    ⟨((hS z).mp hz).1, hadm z hz⟩
  have hY := adm_hY5 hN (by omega) hcap
  have hNb : ∀ z ∈ S, 2622 ≤ z :=
    ge_2622 (fun z hz => (hN z hz).1.ne_zero) hY
  have hrec : ∑ z ∈ S, (1 / (z : ℚ)) ≤ 1 / 3000 := by
    have h := sum_inv_le_of_adm hadm hcap
    have hcq : (3 : ℚ) ≤ S.card := by exact_mod_cast hc
    have hnon : 0 ≤ ∑ z ∈ S, 1 / (z : ℚ) := Finset.sum_nonneg fun _ _ => by positivity
    have hmul := mul_le_mul_of_nonneg_right
      (show (6 : ℚ) ≤ (S.card : ℚ) + 3 by linarith) hnon
    linarith
  have h44 := card_le_44 hadm hcap hthick
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 20).trans ha)
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, mem⟩ := setup7 hn hS h2
  have hN2100 (z : ℕ) (hz : z ∈ S) : 2100 ≤ z := (by decide : 2100 ≤ 2622).trans (hNb z hz)
  have hm (q : ℕ) (hq : q.Prime) (hneq : q ≠ 2) (hd : q ∣ n) (hqlt : q < 2100) :
      q ∈ P := (mem q).mpr ⟨hq, hneq, hd, big_notMem hN2100 hqlt⟩
  have m3 := hm 3 (by decide) (by decide) h3 (by decide)
  have m5 := hm 5 (by decide) (by decide) h5 (by decide)
  have m7 := hm 7 (by decide) (by decide) h7 (by decide)
  have m19 := hm 19 (by decide) (by decide) h19 (by decide)
  have m31 := hm 31 (by decide) (by decide) h31 (by decide)
  have m223 := hm 223 (by norm_num) (by decide) h223 (by decide)
  have m607 := hm 607 (by norm_num) (by decide) h607 (by decide)
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) :=
    hKr0.trans (kk_bound subset_rfl hN2100 (adm_hY hN hcap))
  have uniq := (facts hP hK E).2.2.1
  have T3 (p : ℕ) (hp : p ∈ P) (hd : 3 ∣ p + 1) : p = 5 :=
    uniq 3 (by decide) (by decide) (small_notMem hN (by decide)) p hp 5 m5 hd (by decide)
  have T5 (p : ℕ) (hp : p ∈ P) (hd : 5 ∣ p + 1) : p = 19 :=
    uniq 5 (by decide) (by decide) (small_notMem hN (by decide)) p hp 19 m19 hd (by decide)
  have hs (q : ℕ) (hq : q ∈ P) (hqlt : q < 152) :
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    obtain ⟨hp, hne, hd, _⟩ := (mem q).mp hq
    have h := hsmall q hp hd (hqlt.trans (by decide : 152 < 2100))
    clear * - h hne hqlt
    omega
  have no3967 : 3967 ∉ P := fun hq => h3967 ((mem 3967).mp hq).2.2
  by_contra h
  apply core607WithLeafTail hP hN hK hKr hKK1 hNb h44 hrec ?_ E ha T3 T5 hs
    m3 m5 m7 m19 m31 m223 m607 no3967
  intro q hq hqlt z hz d hd hEq
  apply h
  obtain ⟨hqP, hq2, hqd, hqS⟩ := (mem q).mp hq
  have hzlo := hNb z hz
  have hd9 : d ≤ 9 := by
    by_contra! hg
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hg)
    have hprod := Nat.mul_le_mul hpow hzlo
    change 2684928 ≤ 2 ^ d * z at hprod
    clear * - hprod hEq hqlt
    omega
  have hqlo : 2622 ≤ q + 1 := by
    rw [hEq]
    simpa only [one_mul] using Nat.mul_le_mul (Nat.one_le_two_pow (n := d)) hzlo
  have hq3 : q % 3 = 1 := by
    have hqNe3 : q ≠ 3 := by
      clear * - hqlo
      omega
    have h3q : ¬ 3 ∣ q := fun h3q =>
      hqNe3 ((Nat.prime_dvd_prime_iff_eq (by decide) hqP).mp h3q).symm
    have h3q1 : ¬ 3 ∣ q + 1 := fun h3q1 => by
      have hq5 := T3 q hq h3q1
      clear * - hq5 hqlo
      omega
    clear * - h3q h3q1
    omega
  have he : n.factorization q = 1 := by
    have hpos := hqP.factorization_pos_of_dvd hn.2.ne' hqd
    have hle : ¬ 2 ≤ n.factorization q := fun he =>
      hqS ((hS q).mpr ⟨hqP, hq2, (hqP.pow_dvd_iff_le_factorization hn.2.ne').mpr he⟩)
    clear * - hpos hle
    omega
  exact ⟨q, z, d, hqP, hqd, he, hqlt, hz, hd, hd9, hEq, hq3⟩

def H1 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ N : Finset ℕ, S ⊆ N → (∀ p ∈ N, p.Prime ∧ 128 ≤ p ∧ N.card + 3 ≤ p) →
      (∏ p ∈ N, (((p : ℚ) + 1) / ((p : ℚ) - 2 - N.card))) ≤ 2101 / 2097 →
      (∃ p ∈ N, p ∣ 2^a + 1 ∧ p % 3 = 2) ∧ ∀ p ∈ N, p % 3 = 2 → Even (n.factorization p)) →
    48 ≤ a → 5001 / 5000 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
    128 ∣ a → 3 ≤ S.card → (a % 4096 = 2048 → 4 ≤ S.card) → (a % 8192 = 4096 → 6 ≤ S.card) →
    (3967 ∣ n ∧ 3967 ∉ S) → a ≤ A
def H2 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ N : Finset ℕ, S ⊆ N → (∀ p ∈ N, p.Prime ∧ 128 ≤ p ∧ N.card + 3 ≤ p) →
      (∏ p ∈ N, (((p : ℚ) + 1) / ((p : ℚ) - 2 - N.card))) ≤ 2101 / 2097 →
      (∃ p ∈ N, p ∣ 2^a + 1 ∧ p % 3 = 2) ∧ ∀ p ∈ N, p % 3 = 2 → Even (n.factorization p)) →
    48 ≤ a → 5001 / 5000 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
    128 ∣ a → 3 ≤ S.card → (a % 4096 = 2048 → 4 ≤ S.card) → (a % 8192 = 4096 → 6 ≤ S.card) →
    ¬ (3967 ∣ n ∧ 3967 ∉ S) →
    (∃ q z d : ℕ, q.Prime ∧ q ∣ n ∧ n.factorization q = 1 ∧
      q < 2000000 ∧ z ∈ S ∧ 1 ≤ d ∧ d ≤ 9 ∧ q + 1 = 2 ^ d * z ∧
      q % 3 = 1 ∧ z % 3 = 1) → a ≤ A
def H3 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ N : Finset ℕ, S ⊆ N → (∀ p ∈ N, p.Prime ∧ 128 ≤ p ∧ N.card + 3 ≤ p) →
      (∏ p ∈ N, (((p : ℚ) + 1) / ((p : ℚ) - 2 - N.card))) ≤ 2101 / 2097 →
      (∃ p ∈ N, p ∣ 2^a + 1 ∧ p % 3 = 2) ∧ ∀ p ∈ N, p % 3 = 2 → Even (n.factorization p)) →
    48 ≤ a → 5001 / 5000 < ∏ p ∈ S, (1 + 5 / (p : ℚ)) →
    128 ∣ a → 3 ≤ S.card → (a % 4096 = 2048 → 4 ≤ S.card) → (a % 8192 = 4096 → 6 ≤ S.card) →
    ¬ (3967 ∣ n ∧ 3967 ∉ S) →
    (∃ q z d : ℕ, q.Prime ∧ q ∣ n ∧ n.factorization q = 1 ∧
      q < 2000000 ∧ z ∈ S ∧ 1 ≤ d ∧ d ≤ 9 ∧ q + 1 = 2 ^ d * z ∧
      q % 3 = 1 ∧ z % 3 = 2) → a ≤ A
set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n S
  dsimp only
  intro hn hsq hS hadm hcap h3 h5 h7 h19 h31 h223 h607 hsmall hres ha ht h128 hc h11 h12
  by_cases hs : 3967 ∣ n ∧ 3967 ∉ S
  · exact (hA n S hn hsq hS hadm hcap h3 h5 h7 h19 h31 h223 h607 hsmall hres ha ht h128 hc h11 h12 hs).trans
      (le_max_left _ _)
  · obtain ⟨q,z,d,hqP,hqd,hq1,hql,hz,hd,hd9,he,hq3⟩ :=
      bounded_prime_part_leaf hn hS hadm hcap h3 h5 h7 h19 h31 h223 h607 hsmall ((by decide : 20 ≤ 48).trans ha) ht hc hs
    have hzNe3 : z ≠ 3 := ne_of_gt (lt_of_lt_of_le (by decide : 3 < 128) (hadm z hz).1)
    have hz0 : z % 3 ≠ 0 := by
      intro h
      exact hzNe3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3)
        ((hS z).mp hz).1).mp (Nat.dvd_of_mod_eq_zero h)).symm
    by_cases hz1 : z % 3 = 1
    · have v := hB n S hn hsq hS hadm hcap h3 h5 h7 h19 h31 h223 h607 hsmall hres ha ht h128 hc h11 h12 hs
        ⟨q,z,d,hqP,hqd,hq1,hql,hz,hd,hd9,he,hq3,hz1⟩
      exact v.trans ((le_max_left B C).trans (le_max_right A _))
    · have hz2 : z % 3 = 2 := by
        clear * - hz0 hz1
        omega
      have v := hC n S hn hsq hS hadm hcap h3 h5 h7 h19 h31 h223 h607 hsmall hres ha ht h128 hc h11 h12 hs
        ⟨q,z,d,hqP,hqd,hq1,hql,hz,hd,hd9,he,hq3,hz2⟩
      exact v.trans ((le_max_right B C).trans (le_max_right A _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R2
