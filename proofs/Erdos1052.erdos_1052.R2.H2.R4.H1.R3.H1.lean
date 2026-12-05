import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3
import Mathlib

/-!
# Step Erdos1052.erdos_1052.R2.H2.R4.H1.R3.H1

Using the well-founded prime-expansion monoid homomorphism `T : ℕ →* ℕ` with `T 2 = 2` and
`T p = p * T (1 + p)` for odd primes `p`, we construct the dyadic-part homomorphism
`F n = 2 ^ (T n).factorization 2` and, for each label `r`, the multiplicity homomorphism
`G r n = 2 ^ (ordCompl[2] (T n)).factorization r`. Applying the hypotheses to `F` and `G r`
bounds `F n / 2 ^ a ≤ 4 * F c` and shows that after removing one copy of each prime in
`S = (ordCompl[2] (T n)).primeFactors`, the remaining quotient divides `ordCompl[2] (T c)`,
yielding bounded factors `P` and `Q` in `Icc 1 B` depending only on `c`.
-/

namespace R4H1R3H1Proof

open scoped BigOperators

private theorem half_eq {p : ℕ} (hp : Nat.Prime p) (h : 3 ≤ p) :
    1 + p = 2 * ((1 + p) / 2) := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  omega

private theorem forest_exists : ∃ T : ℕ →* ℕ, T 2 = 2 ∧
    (∀ n, n ≠ 0 → T n ≠ 0) ∧
    ∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1 + p) := by
  let step (p : ℕ) (child : ∀ q : ℕ, q < p → ℕ+) : ℕ+ :=
    if h : 3 ≤ p then
      ⟨p, by omega⟩ * 2 *
        (((1 + p) / 2).primeFactorsList.attach.map (fun q =>
          child q.val (by have := Nat.le_of_mem_primeFactorsList q.property; omega))).prod
    else 2
  let w : ℕ → ℕ+ := Nat.lt_wfRel.wf.fix step
  have hw (p : ℕ) : w p = step p (fun q _ => w q) :=
    WellFounded.fix_eq _ _ _
  let t (n : ℕ) : ℕ := if n = 0 then 0 else ((n.primeFactorsList.map w).prod : ℕ+)
  let T : ℕ →* ℕ := {
    toFun := t
    map_one' := by simp [t]
    map_mul' := by
      intro a b
      by_cases ha : a = 0
      · simp [t, ha]
      by_cases hb : b = 0
      · simp [t, hb]
      simp only [t, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
      rw [((Nat.perm_primeFactorsList_mul ha hb).map w).prod_eq]
      simp }
  have hprime (p : ℕ) (hp : Nat.Prime p) : T p = (w p : ℕ) := by
    change t p = _
    simp [t, hp.ne_zero, Nat.primeFactorsList_prime hp]
  have htwo : T 2 = 2 := by
    rw [hprime 2 Nat.prime_two, hw]
    rfl
  refine ⟨T, htwo, ?_, ?_⟩
  · intro n hn
    change t n ≠ 0
    simp [t, hn]
  · intro p hp h
    have hh : (1 + p) / 2 ≠ 0 := by omega
    conv_rhs => rw [half_eq hp h, map_mul, htwo]
    rw [hprime p hp, hw]
    simp only [step, dif_pos h, List.attach_map_val, PNat.mul_coe]
    change _ = p * (2 * t ((1 + p) / 2))
    simp only [t, if_neg hh]
    exact Nat.mul_assoc p 2 _

private theorem odd_ordCompl_prime {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    ordCompl[2] p = p :=
  (Nat.ordCompl_eq_self_iff_zero_or_not_dvd p Nat.prime_two).mpr <|
    Or.inr fun hd => (by omega : p ≠ 2) ((Nat.dvd_prime hp).mp hd |>.resolve_left (by decide)).symm

private theorem dominates (f : ℕ →* ℕ) (h2 : f 2 = 2)
    (hstep : ∀ p, Nat.Prime p → 3 ≤ p → f p = f (1 + p)) (n : ℕ) : n ≤ f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 2
    · interval_cases n <;> simp [h2]
    by_cases hp : Nat.Prime n
    · rw [hstep n hp (by omega), half_eq hp (by omega), map_mul, h2]
      have := ih ((1 + n) / 2) (by omega)
      omega
    · obtain ⟨d, hd, hd2, hdn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
      have he := Nat.mul_div_cancel' hd
      have hq := Nat.div_lt_self (show 0 < n by omega) (show 1 < d by omega)
      calc n = d * (n / d) := he.symm
           _ ≤ f d * f (n / d) := Nat.mul_le_mul (ih _ hdn) (ih _ hq)
           _ = f n := by rw [← map_mul, he]

private def shiftProd (m : ℕ) : ℕ :=
  (m.primeFactorsList.map (fun p => 1 + p)).prod

private theorem shiftProd_one : shiftProd 1 = 1 := by
  simp [shiftProd]

private theorem shiftProd_pos (m : ℕ) : 0 < shiftProd m := by
  unfold shiftProd
  apply List.prod_pos
  intro x hx
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hx
  omega

private theorem shiftProd_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    shiftProd (a * b) = shiftProd a * shiftProd b := by
  unfold shiftProd
  rw [((Nat.perm_primeFactorsList_mul ha hb).map (fun p => 1 + p)).prod_eq,
    List.map_append, List.prod_append]

private theorem shiftProd_prime {p : ℕ} (hp : Nat.Prime p) : shiftProd p = 1 + p := by
  simp [shiftProd, Nat.primeFactorsList_prime hp]

private theorem shiftProd_finset_prod {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) :
    shiftProd (∏ p ∈ S, p) = ∏ p ∈ S, (1 + p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [shiftProd_one]
  | @insert p T hpT ih =>
    have hpr : Nat.Prime p := hp p (Finset.mem_insert_self p T)
    have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hTnz : (∏ q ∈ T, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hT q hq).ne_zero
    rw [Finset.prod_insert hpT, shiftProd_mul hpr.ne_zero hTnz, shiftProd_prime hpr,
      ih hT, Finset.prod_insert hpT]

private theorem split_squarefree_part {d dc : ℕ} (hd : d ≠ 0) (hdc : dc ≠ 0)
    (hbound : ∀ r : ℕ, d.factorization r ≤ 1 + dc.factorization r) :
    ∃ e : ℕ, e ≠ 0 ∧ e ∣ dc ∧ d = (∏ p ∈ d.primeFactors, p) * e := by
  let s : ℕ := ∏ p ∈ d.primeFactors, p
  let e : ℕ := ∏ p ∈ d.primeFactors, p ^ (d.factorization p - 1)
  have hs : s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).ne_zero
  have he : e ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hmul : s * e = d := by
    dsimp [s, e]
    rw [← Finset.prod_mul_distrib]
    have hcongr : (∏ p ∈ d.primeFactors, (p * p ^ (d.factorization p - 1))) =
        ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      have hpos : 0 < d.factorization p :=
        (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hd
          (Nat.dvd_of_mem_primeFactors hp)
      rw [← pow_succ']
      congr 1
      omega
    rw [hcongr, ← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self hd
  have hdvd : e ∣ dc := by
    rw [← Nat.factorization_le_iff_dvd he hdc, Finsupp.le_def]
    intro r
    have hadd : s.factorization r + e.factorization r = d.factorization r := by
      rw [← Finsupp.add_apply, ← Nat.factorization_mul hs he, hmul]
    by_cases hr : r ∈ d.primeFactors
    · have hrp : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
      have hrs : r ∣ s := Finset.dvd_prod_of_mem _ hr
      have hpos : 0 < s.factorization r := hrp.factorization_pos_of_dvd hs hrs
      have hb := hbound r
      omega
    · by_cases hrp : Nat.Prime r
      · have hnd : ¬ r ∣ d := fun hdvd_r => hr (Nat.mem_primeFactors.mpr ⟨hrp, hdvd_r, hd⟩)
        have hz : d.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hnd
        omega
      · rw [Nat.factorization_eq_zero_of_not_prime e hrp]
        exact Nat.zero_le _
  exact ⟨e, he, hdvd, hmul.symm⟩

end R4H1R3H1Proof

open R4H1R3H1Proof
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R3.H1 := by
  obtain ⟨T, hT2, hTnz, hTstep⟩ := forest_exists
  let f (n : ℕ) : ℕ := if n = 0 then 0 else 2 ^ (T n).factorization 2
  let F : ℕ →* ℕ := {
    toFun := f
    map_one' := by simp [f]
    map_mul' := by
      intro a b
      by_cases ha : a = 0
      · simp [f, ha]
      by_cases hb : b = 0
      · simp [f, hb]
      simp [f, ha, hb, mul_ne_zero ha hb, Nat.factorization_mul (hTnz a ha) (hTnz b hb), pow_add] }
  have hF_apply {n : ℕ} (hn : n ≠ 0) : F n = 2 ^ (T n).factorization 2 := if_neg hn
  have hF2 : F 2 = 2 := by
    rw [hF_apply (by decide), hT2, Nat.prime_two.factorization_self, pow_one]
  have hFstep (p : ℕ) (hp : Nat.Prime p) (h3 : 3 ≤ p) : F p = F (1 + p) := by
    rw [hF_apply hp.ne_zero, hF_apply (by omega), hTstep p hp h3,
      Nat.factorization_mul hp.ne_zero (hTnz (1 + p) (by omega)), Finsupp.add_apply]
    simp [hp.factorization, show p ≠ 2 by omega]
  have hFdom (n : ℕ) : n ≤ F n := dominates F hF2 hFstep n
  let D (n : ℕ) : ℕ := ordCompl[2] (T n)
  have hDnz {n : ℕ} (hn : n ≠ 0) : D n ≠ 0 := (Nat.ordCompl_pos 2 (hTnz n hn)).ne'
  have hD1 : D 1 = 1 := by
    dsimp [D]
    rw [map_one]
    simp
  have hD2 : D 2 = 1 := by
    dsimp [D]
    rw [hT2]
    simp [Nat.prime_two.factorization_self]
  have hDmul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : D (a * b) = D a * D b := by
    dsimp [D]
    rw [map_mul, Nat.ordCompl_mul]
  have hDstep {p : ℕ} (hp : Nat.Prime p) (h3 : 3 ≤ p) : D p = p * D (1 + p) := by
    dsimp [D]
    rw [hTstep p hp h3, Nat.ordCompl_mul, odd_ordCompl_prime hp h3]
  let g (r n : ℕ) : ℕ := if n = 0 then 0 else 2 ^ (D n).factorization r
  let G (r : ℕ) : ℕ →* ℕ := {
    toFun := g r
    map_one' := by simp [g, hD1]
    map_mul' := by
      intro a b
      by_cases ha : a = 0
      · simp [g, ha]
      by_cases hb : b = 0
      · simp [g, hb]
      simp only [g, if_neg ha, if_neg hb, if_neg (mul_ne_zero ha hb)]
      rw [hDmul ha hb, Nat.factorization_mul (hDnz ha) (hDnz hb), Finsupp.add_apply, pow_add] }
  have hG_apply (r : ℕ) {n : ℕ} (hn : n ≠ 0) :
      G r n = 2 ^ (D n).factorization r := if_neg hn
  have hG2 (r : ℕ) : G r 2 = 1 := by
    rw [hG_apply r (by decide), hD2]
    simp
  have hGpos (r n : ℕ) (hn : 0 < n) : 0 < G r n := by
    rw [hG_apply r hn.ne']
    positivity
  have hGstep (r p : ℕ) (hp : Nat.Prime p) (h3 : 3 ≤ p) :
      G r p = (if p = r then 2 else 1) * G r (1 + p) := by
    rw [hG_apply r hp.ne_zero, hG_apply r (by omega), hDstep hp h3,
      Nat.factorization_mul hp.ne_zero (hDnz (by omega)), Finsupp.add_apply,
      hp.factorization, pow_add]
    by_cases hpr : p = r
    · subst hpr; simp
    · simp [hpr]
  let M (n : ℕ) : ℕ := shiftProd (D n)
  have hM1 : M 1 = 1 := by simp [M, hD1, shiftProd_one]
  have hM2 : M 2 = 1 := by simp [M, hD2, shiftProd_one]
  have hMmul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : M (a * b) = M a * M b := by
    dsimp [M]
    rw [hDmul ha hb, shiftProd_mul (hDnz ha) (hDnz hb)]
  have hMstep {p : ℕ} (hp : Nat.Prime p) (h3 : 3 ≤ p) : M p = (1 + p) * M (1 + p) := by
    dsimp [M]
    rw [hDstep hp h3, shiftProd_mul hp.ne_zero (hDnz (by omega)), shiftProd_prime hp]
  have hexpand : ∀ n : ℕ, 0 < n → n * M n = T n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hle2 : n ≤ 2
      · interval_cases n
        · simp [hM1]
        · simp [hM2, hT2]
      by_cases hp : Nat.Prime n
      · have h3 : 3 ≤ n := by omega
        let q := (1 + n) / 2
        have hq_pos : 0 < q := by dsimp [q]; omega
        have hq_lt : q < n := by dsimp [q]; omega
        have h1n : 1 + n = 2 * q := half_eq hp h3
        have ihq := ih q hq_lt hq_pos
        rw [hMstep hp h3, h1n, hMmul (by decide) hq_pos.ne', hM2, one_mul,
          hTstep n hp h3, h1n, map_mul, hT2]
        calc
          n * ((2 * q) * M q) = n * (2 * (q * M q)) := by ring
          _ = n * (2 * T q) := by rw [ihq]
      · obtain ⟨d, hd_dvd, hd_ge2, hd_lt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
        have hdiv_lt : n / d < n := Nat.div_lt_self hn (by omega)
        have hdiv_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd_dvd) (by omega)
        have ih1 := ih d hd_lt (by omega)
        have ih2 := ih (n / d) hdiv_lt hdiv_pos
        calc
          n * M n = (d * (n / d)) * M (d * (n / d)) := by rw [hmul]
          _ = (d * M d) * ((n / d) * M (n / d)) := by
            rw [hMmul (by omega) hdiv_pos.ne']
            ring
          _ = T d * T (n / d) := by rw [ih1, ih2]
          _ = T n := by rw [← map_mul, hmul]
  intro c hc
  have hc_pos : 0 < c := hc.pos
  have hdc : D c ≠ 0 := hDnz hc_pos.ne'
  have hFc_pos : 0 < F c := by
    rw [hF_apply hc_pos.ne']
    positivity
  let B : ℕ := max (M c) (4 * F c * D c)
  refine ⟨B, ?_⟩
  intro a n hn hlo hhi hf hg
  have hn_pos : 0 < n := hn.pos
  have hdn : D n ≠ 0 := hDnz hn_pos.ne'
  let v := (T n).factorization 2
  have hFn : F n = 2 ^ v := hF_apply hn_pos.ne'
  have h2a_le : 2 ^ a ≤ 2 ^ v := hlo.trans (hFn ▸ hFdom n)
  have ha_le_v : a ≤ v := (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp h2a_le
  have hF_bound : F n ≤ 2 * F c * n :=
    hf F hF2 hFdom (fun p hp h3 => (hFstep p hp h3).le)
  have hv_bound : 2 ^ (v - a) * 2 ^ a ≤ (4 * F c) * 2 ^ a := by
    have hpow_split : 2 ^ (v - a) * 2 ^ a = 2 ^ v := by
      rw [← pow_add, Nat.sub_add_cancel ha_le_v]
    calc
      2 ^ (v - a) * 2 ^ a = F n := by rw [hpow_split, hFn]
      _ ≤ 2 * F c * n := hF_bound
      _ ≤ 2 * F c * (2 * 2 ^ a) := Nat.mul_le_mul_left _ hhi
      _ = (4 * F c) * 2 ^ a := by ring
  have hk_bound : 2 ^ (v - a) ≤ 4 * F c :=
    Nat.le_of_mul_le_mul_right hv_bound (Nat.two_pow_pos a)
  have hmult_bound : ∀ r : ℕ, (D n).factorization r ≤ 1 + (D c).factorization r := by
    intro r
    have hGr : G r n ≤ 2 * G r c :=
      hg r (G r) (hG2 r) (hGpos r) (fun p hp h3 => (hGstep r p hp h3).le)
    rw [hG_apply r hn_pos.ne', hG_apply r hc_pos.ne',
      show 2 * 2 ^ (D c).factorization r = 2 ^ (1 + (D c).factorization r) by
        rw [pow_add, pow_one]] at hGr
    exact (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hGr
  obtain ⟨e, he_nz, he_dvd, hD_split⟩ := split_squarefree_part hdn hdc hmult_bound
  let S : Finset ℕ := (D n).primeFactors
  have hS_primes : ∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p := by
    intro p hpS
    have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hpS
    have hdvd : p ∣ D n := Nat.dvd_of_mem_primeFactors hpS
    have hnot2 : ¬ 2 ∣ D n := Nat.not_dvd_ordCompl Nat.prime_two (hTnz n hn_pos.ne')
    have hp_ne2 : p ≠ 2 := fun h2 => hnot2 (h2 ▸ hdvd)
    have hp2 : 2 ≤ p := hp.two_le
    exact ⟨hp, by omega⟩
  have hS_prod_nz : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hpS => (hS_primes p hpS).1.ne_zero
  let P : ℕ := shiftProd e
  let Q : ℕ := 2 ^ (v - a) * e
  have hP_pos : 1 ≤ P := shiftProd_pos e
  have hP_le_Mc : P ≤ M c := by
    obtain ⟨k, hk⟩ := he_dvd
    have hk_nz : k ≠ 0 := fun h0 => hdc (by simp [hk, h0])
    dsimp [P, M]
    rw [hk, shiftProd_mul he_nz hk_nz]
    exact Nat.le_mul_of_pos_right _ (shiftProd_pos k)
  have hP_mem : P ∈ Finset.Icc 1 B :=
    Finset.mem_Icc.mpr ⟨hP_pos, hP_le_Mc.trans (le_max_left _ _)⟩
  have hQ_pos : 1 ≤ Q := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pos_of_ne_zero he_nz)
  have he_le_Dc : e ≤ D c := Nat.le_of_dvd (Nat.pos_of_ne_zero hdc) he_dvd
  have hQ_le : Q ≤ 4 * F c * D c := Nat.mul_le_mul hk_bound he_le_Dc
  have hQ_mem : Q ∈ Finset.Icc 1 B :=
    Finset.mem_Icc.mpr ⟨hQ_pos, hQ_le.trans (le_max_right _ _)⟩
  have hM_split : M n = (∏ p ∈ S, (1 + p)) * P := by
    dsimp [M, P]
    rw [hD_split, shiftProd_mul hS_prod_nz he_nz,
      shiftProd_finset_prod (fun p hpS => (hS_primes p hpS).1)]
  have hT_split : T n = 2 ^ v * D n :=
    (Nat.ordProj_mul_ordCompl_eq_self (T n) 2).symm
  have hexp_n := hexpand n hn_pos
  rw [hM_split, hT_split, hD_split,
    show 2 ^ v = 2 ^ (v - a) * 2 ^ a by rw [← pow_add, Nat.sub_add_cancel ha_le_v]] at hexp_n
  refine ⟨P, hP_mem, Q, hQ_mem, S, hS_primes, ?_⟩
  dsimp [Q]
  linear_combination hexp_n
