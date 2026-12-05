import OMAStatements.S_oeis_a137281

namespace Proof_S_oeis_a137281

open OMA.S_oeis_a137281 (T P a)
open Finset Filter
open scoped Topology

private def oblong (i : ℕ) : ℕ := i * (i + 1)

private lemma two_mul_tri (i : ℕ) : 2 * T i = oblong i := by
  unfold T oblong
  rw [Nat.mul_div_cancel']
  obtain ⟨c, hc⟩ := Nat.even_mul_succ_self i
  exact ⟨c, by omega⟩

private lemma tri_dvd_iff (i k : ℕ) : T i ∣ T k ↔ oblong i ∣ oblong k := by
  rw [← two_mul_tri, ← two_mul_tri, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]

private lemma tri_pos {i : ℕ} (hi : 0 < i) : 0 < T i := by
  have h := two_mul_tri i
  have hp : 0 < oblong i := by unfold oblong; positivity
  omega

private lemma tri_lt {i k : ℕ} (h : i < k) : T i < T k := by
  have h' : oblong i < oblong k := by
    unfold oblong
    exact Nat.mul_lt_mul_of_lt_of_lt h (by omega)
  have hi := two_mul_tri i
  have hk := two_mul_tri k
  omega

private def progression (W j : ℕ) : ℕ := 1 + W * j

private def roots (q : ℕ) : ℕ := 2 ^ q.primeFactors.card

private def rootSignature (q x : ℕ) : Finset ℕ :=
  q.primeFactors.filter (fun p => p ^ q.factorization p ∣ x)

private lemma signature_modEq {q x y : ℕ} (hq : q ≠ 0)
    (hx : q ∣ oblong x) (hy : q ∣ oblong y)
    (h : rootSignature q x = rootSignature q y) : x ≡ y [MOD q] := by
  rw [Nat.modEq_iff_dvd]
  let d := ((y : ℤ) - (x : ℤ)).natAbs
  suffices hd : q ∣ d by
    exact Int.natCast_dvd.mpr hd
  apply (Nat.dvd_iff_prime_pow_dvd_dvd d q).2
  intro p e hp he
  by_cases he0 : e = 0
  · simp [he0]
  have hpq : p ∣ q := (dvd_pow_self _ he0).trans he
  have hpF : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpq, hq⟩
  let v := p ^ q.factorization p
  have hev : p ^ e ∣ v :=
    pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hq).1 he)
  have hvq : v ∣ q := Nat.ordProj_dvd q p
  have hvpp : IsPrimePow v := by
    apply (isPrimePow_nat_iff _).2
    exact ⟨p, q.factorization p, hp, Nat.pos_of_ne_zero
      (fun hz => by simpa [hz, he0] using (hp.pow_dvd_iff_le_factorization hq).1 he), rfl⟩
  have hchoice (z : ℕ) (hz : q ∣ oblong z) : v ∣ z ∨ v ∣ z + 1 := by
    have hc : z.Coprime (z + 1) := by simp [Nat.coprime_self_add_right]
    exact (hc.isPrimePow_dvd_mul hvpp).1 (hvq.trans hz)
  have hsame : v ∣ x ↔ v ∣ y := by
    have hmem : p ∈ rootSignature q x ↔ p ∈ rootSignature q y := by rw [h]
    simpa [rootSignature, hpF, v] using hmem
  have hxy : x ≡ y [MOD v] := by
    by_cases hleft : v ∣ x
    · exact (Nat.modEq_zero_iff_dvd.mpr hleft).trans
        (Nat.modEq_zero_iff_dvd.mpr (hsame.mp hleft)).symm
    · have hx' := (hchoice x hx).resolve_left hleft
      have hy' := (hchoice y hy).resolve_left (hsame.not.mp hleft)
      exact Nat.ModEq.add_right_cancel' 1 ((Nat.modEq_zero_iff_dvd.mpr hx').trans
        (Nat.modEq_zero_iff_dvd.mpr hy').symm)
  exact hev.trans (Int.natCast_dvd.mp hxy.dvd)

private def strikes (W M i : ℕ) : Finset ℕ :=
  (range M).filter (fun j => T i ∣ T (progression W j))

private lemma card_strikes {W M i : ℕ} (hi : 0 < i) (hc : (T i).Coprime W) :
    (strikes W M i).card ≤ (M / T i + 1) * roots (T i) := by
  let q := T i
  have hq : q ≠ 0 := (tri_pos hi).ne'
  have hc' : q.gcd W = 1 := hc
  let f (j : ℕ) := (j / q, rootSignature q (progression W j))
  have hf := @Finset.card_le_card_of_injOn _ _ (strikes W M i)
    ((range (M / q + 1)) ×ˢ q.primeFactors.powerset) f
  rw [Finset.card_product, Finset.card_range, Finset.card_powerset] at hf
  refine hf (fun j hj => ?_) (fun x hx y hy hxy => ?_)
  · change j ∈ (range M).filter _ at hj
    have hjM := mem_range.mp (mem_filter.mp hj).1
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hjM.le)),
      mem_powerset.mpr (filter_subset _ _)⟩
  · have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    have hroot (j : ℕ) (hj : q ∣ T (progression W j)) : q ∣ oblong (progression W j) := by
      rw [← two_mul_tri]
      exact hj.trans (dvd_mul_left _ _)
    have hmod := signature_modEq hq (hroot x hx') (hroot y hy') (congrArg Prod.snd hxy)
    have hmod' := Nat.ModEq.add_left_cancel' 1 hmod
    exact (Nat.modEq_iff_eq_of_div_eq (congrArg Prod.fst hxy)).mp
      (Nat.ModEq.cancel_left_of_coprime hc' hmod')

private lemma coprime_tri_progression (B j : ℕ) (hB : 2 ≤ B) :
    (T (progression (2 * B.factorial) j)).Coprime (2 * B.factorial) := by
  have hfactor : 2 ∣ B.factorial := Nat.dvd_factorial (by decide) hB
  have hh : T (progression (2 * B.factorial) j) =
      (1 + 2 * B.factorial * j) * (1 + B.factorial * j) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [two_mul_tri]
    unfold oblong progression
    ring
  have h1 (c : ℕ) : B.factorial.Coprime (1 + B.factorial * c) := by
    rw [Nat.coprime_add_mul_left_right]
    exact Nat.coprime_one_right _
  have h2 : B.factorial.Coprime (1 + 2 * B.factorial * j) := by
    convert h1 (2 * j) using 1; ring
  have hf : (T (progression (2 * B.factorial) j)).Coprime B.factorial := by
    rw [hh]
    exact (h2.mul_right (h1 j)).symm
  exact (hf.of_dvd_right hfactor).mul_right hf

private lemma large_index_of_coprime {B i : ℕ} (hi : 1 < i)
    (hc : (T i).Coprime B.factorial) : B ≤ i := by
  by_contra! h
  have hdiv : oblong i ∣ B.factorial * B.factorial := by
    apply Nat.mul_dvd_mul
    · exact Nat.dvd_factorial (by omega) (by omega)
    · exact Nat.dvd_factorial (by omega) (by omega)
  have hdiv' : T i ∣ B.factorial * B.factorial := by
    rw [← two_mul_tri] at hdiv
    exact (dvd_mul_left _ _).trans hdiv
  have heq : T i = 1 := (hc.mul_right hc).eq_one_of_dvd hdiv'
  have ht := tri_lt (show 1 < i by omega)
  have hone : T 1 = 1 := by decide
  rw [hone] at ht
  omega

private lemma roots_pow_le {B q : ℕ} (hB : 2 ^ 32 ≤ B)
    (hq : 0 < q) (hc : q.Coprime B.factorial) : roots q ^ 32 ≤ q := by
  unfold roots
  rw [← pow_mul, mul_comm q.primeFactors.card, pow_mul, ← Finset.prod_const]
  refine (Finset.prod_le_prod' (fun p hp => ?_)).trans
    (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))
  obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
  by_contra! h
  have hpf := hpp.dvd_factorial.mpr ((le_of_lt h).trans hB)
  exact hpp.ne_one (Nat.eq_one_of_dvd_coprimes hc hpd hpf)


/- At fixed quotient, the points lie on a hyperbola. The determinant with
   its first point is integral, strictly increasing, and bounded. -/
private def pellPairs (X Y m : ℕ) : Finset (ℕ × ℕ) :=
  ((range (X + 1)) ×ˢ (range (X + 1))).filter
    (fun z => Y ≤ z.2 ∧ z.2 < z.1 ∧ oblong z.1 = m * oblong z.2)

private lemma mem_pellPairs {X Y m : ℕ} {z : ℕ × ℕ} :
    z ∈ pellPairs X Y m ↔
      z.1 ≤ X ∧ z.2 ≤ X ∧ Y ≤ z.2 ∧ z.2 < z.1 ∧ oblong z.1 = m * oblong z.2 := by
  simp [pellPairs, and_assoc]

private def oddCoord (i : ℕ) : ℕ := 2 * i + 1

private lemma pell_identity {k i m : ℕ} (h : oblong k = m * oblong i) :
    (oddCoord k : ℝ)^2 - (m : ℝ) * (oddCoord i : ℝ)^2 = 1 - (m : ℝ) := by
  simp only [oblong] at h
  have hr : (k : ℝ) * ((k : ℝ) + 1) = (m : ℝ) * ((i : ℝ) * ((i : ℝ) + 1)) := by
    exact_mod_cast h
  simp [oddCoord]
  linear_combination 4 * hr

private lemma oddCoord_mono {i k : ℕ} (h : i ≤ k) : oddCoord i ≤ oddCoord k := by
  unfold oddCoord
  omega

private lemma oddCoord_strict {i k : ℕ} (h : i < k) : oddCoord i < oddCoord k := by
  unfold oddCoord
  omega

private lemma oddCoord_pos (i : ℕ) : 0 < oddCoord i := by
  unfold oddCoord
  omega

private lemma cross_identity {m x y u v : ℝ}
    (h₁ : x^2 - m*y^2 = 1 - m) (h₂ : u^2 - m*v^2 = 1 - m) :
    (u*y-x*v)*(u*y+x*v) = (m-1)*(v^2-y^2) := by
  linear_combination y^2 * h₂ - v^2 * h₁

private lemma cross_lt {m x y u v : ℝ} (hm : 1 < m)
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : y < v)
    (h₁ : x^2 - m*y^2 = 1 - m) (h₂ : u^2 - m*v^2 = 1 - m) :
    x*v < u*y := by
  have hyy : 0 < v := hy.trans hv
  have hsq : 0 < v^2-y^2 := by nlinarith [mul_pos (sub_pos.mpr hv) (add_pos hyy hy)]
  have hp := mul_pos (sub_pos.mpr hm) hsq
  rw [← cross_identity h₁ h₂] at hp
  exact sub_pos.mp (pos_of_mul_pos_left hp (by positivity))

private lemma card_pellPairs {X Y m R : ℕ} (hm : 1 < m)
    (hR : oddCoord X ≤ oddCoord Y * R) :
    (pellPairs X Y m).card ≤ m * R + 1 := by
  classical
  by_cases hs : (pellPairs X Y m).Nonempty
  · obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image _ Prod.snd hs
    obtain ⟨_, _, hbY, hbk, hbe⟩ := mem_pellPairs.mp hb
    let det (z : ℕ × ℕ) :=
      oddCoord z.1 * oddCoord b.2 - oddCoord b.1 * oddCoord z.2
    have det_data (z : ℕ × ℕ) (hz : z ∈ pellPairs X Y m) :
        (det z : ℝ) =
        (oddCoord z.1 : ℝ) * (oddCoord b.2 : ℝ) -
          (oddCoord b.1 : ℝ) * (oddCoord z.2 : ℝ) := by
      obtain ⟨_, _, _, _, hze⟩ := mem_pellPairs.mp hz
      have hle := hbmin z hz
      have hcross : oddCoord b.1 * oddCoord z.2 ≤ oddCoord z.1 * oddCoord b.2 := by
        rcases hle.eq_or_lt with heq | hlt
        · have hk : b.1 = z.1 := by
            have he : oblong b.1 = oblong z.1 := by rw [hbe, hze, heq]
            apply le_antisymm <;> by_contra! hbad
            · have := tri_lt hbad
              rw [← two_mul_tri, ← two_mul_tri] at he
              omega
            · have := tri_lt hbad
              rw [← two_mul_tri, ← two_mul_tri] at he
              omega
          rw [hk, heq]
        · exact_mod_cast (cross_lt (by exact_mod_cast hm)
            (by exact_mod_cast oddCoord_pos b.1) (by exact_mod_cast oddCoord_pos b.2)
            (by exact_mod_cast oddCoord_pos z.1) (by exact_mod_cast oddCoord_strict hlt)
            (pell_identity hbe) (pell_identity hze)).le
      simp only [det, Nat.cast_sub hcross, Nat.cast_mul]
    rw [← card_range (m * R + 1)]
    refine Finset.card_le_card_of_injOn det (t := range (m * R + 1))
      (fun z hz => ?_) (fun z hz w hw he => ?_)
    · obtain ⟨_, hzX, _, hzk, hze⟩ := mem_pellPairs.mp hz
      let y : ℝ := oddCoord z.2
      let v : ℝ := oddCoord b.2
      let x : ℝ := oddCoord z.1
      let u : ℝ := oddCoord b.1
      have hy : 0 < y := by change 0 < (oddCoord z.2 : ℝ); exact_mod_cast oddCoord_pos z.2
      have hv : 0 < v := by change 0 < (oddCoord b.2 : ℝ); exact_mod_cast oddCoord_pos b.2
      have hx : y ≤ x := by dsimp [y, x]; exact_mod_cast oddCoord_mono hzk.le
      have hu : v ≤ u := by dsimp [v, u]; exact_mod_cast oddCoord_mono hbk.le
      have hd : (det z : ℝ) = x*v-u*y := det_data z hz
      have hprod : (det z : ℝ) * (x*v+u*y) =
          ((m : ℝ)-1)*(y^2-v^2) := by
        rw [hd]
        exact cross_identity (pell_identity hbe) (pell_identity hze)
      have hbnd : (det z : ℝ) * (y*v) ≤ (m : ℝ) * (y*y) := by
        calc
          _ ≤ (det z : ℝ) * (x*v+u*y) :=
            mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hx hv.le).trans
              (le_add_of_nonneg_right (mul_nonneg (hv.le.trans hu) hy.le))) (by positivity)
          _ = _ := hprod
          _ ≤ _ := by
            have hmR : 1 ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_of_lt hm
            nlinarith only [mul_nonneg (sub_nonneg.mpr hmR) (sq_nonneg v), sq_nonneg y]
      have hdet : (det z : ℝ) * v ≤ (m : ℝ) * y := by
        apply (mul_le_mul_iff_of_pos_right hy).mp
        simpa only [mul_assoc, mul_comm v y] using hbnd
      have hYR : oddCoord z.2 ≤ oddCoord b.2 * R :=
        (oddCoord_mono hzX).trans (hR.trans (Nat.mul_le_mul_right _ (oddCoord_mono hbY)))
      have hyr : y ≤ v * (R : ℝ) := by dsimp [y, v]; exact_mod_cast hYR
      have hlast : (det z : ℝ) ≤ (m : ℝ) * (R : ℝ) := by
        apply (mul_le_mul_iff_of_pos_right hv).mp
        calc
          _ ≤ (m : ℝ) * y := hdet
          _ ≤ (m : ℝ) * (v * (R : ℝ)) := mul_le_mul_of_nonneg_left hyr (by positivity)
          _ = _ := by ring
      exact mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hlast))
    · obtain ⟨_, _, _, _, hze⟩ := mem_pellPairs.mp hz
      obtain ⟨_, _, _, _, hwe⟩ := mem_pellPairs.mp hw
      have hcross (p q : ℕ × ℕ) (hp : p ∈ pellPairs X Y m) (hq : q ∈ pellPairs X Y m)
          (hlt : p.2 < q.2) : det p < det q := by
        let x : ℝ := oddCoord p.1
        let y : ℝ := oddCoord p.2
        let u : ℝ := oddCoord q.1
        let v : ℝ := oddCoord q.2
        let c : ℝ := oddCoord b.1
        let d : ℝ := oddCoord b.2
        have hy : 0 < y := by dsimp [y]; exact_mod_cast oddCoord_pos p.2
        have hyv : y < v := by dsimp [y, v]; exact_mod_cast oddCoord_strict hlt
        have hc : x*v < u*y := cross_lt (by exact_mod_cast hm)
          (by dsimp [x]; exact_mod_cast oddCoord_pos p.1) hy
          (by dsimp [u]; exact_mod_cast oddCoord_pos q.1) hyv
          (pell_identity (mem_pellPairs.mp hp).2.2.2.2)
          (pell_identity (mem_pellPairs.mp hq).2.2.2.2)
        have hdp : (det p : ℝ) = x*d-c*y := det_data p hp
        have hdq : (det q : ℝ) = u*d-c*v := det_data q hq
        have hdiff : (det p : ℝ)*v < (det q : ℝ)*y := by
          have hp' := mul_pos (show 0 < d by change 0 < (oddCoord b.2 : ℝ); exact_mod_cast oddCoord_pos b.2) (sub_pos.mpr hc)
          rw [hdp, hdq]
          nlinarith only [hp']
        have hf := (mul_le_mul_of_nonneg_left hyv.le (show 0 ≤ (det p : ℝ) by positivity)).trans_lt hdiff
        have hlt' : (det p : ℝ) < (det q : ℝ) := lt_of_mul_lt_mul_right hf hy.le
        exact_mod_cast hlt'
      have h2 : z.2 = w.2 := by
        rcases lt_trichotomy z.2 w.2 with h | h | h
        · exact False.elim ((hcross z w hz hw h).ne he)
        · exact h
        · exact False.elim ((hcross w z hw hz h).ne he.symm)
      apply Prod.ext ?_ h2
      have ht : oblong z.1 = oblong w.1 := by rw [hze, hwe, h2]
      rw [← two_mul_tri, ← two_mul_tri] at ht
      apply le_antisymm <;> by_contra! hbad
      · have := tri_lt hbad
        omega
      · have := tri_lt hbad
        omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, card_empty]
    exact Nat.zero_le _

private lemma pell_quotient_le {X Y R m : ℕ} {z : ℕ × ℕ} (hY : 1 ≤ Y)
    (hR : oddCoord X ≤ oddCoord Y * R) (hz : z ∈ pellPairs X Y m) : m ≤ 2 * R^2 := by
  obtain ⟨hk, _, hi, _, he⟩ := mem_pellPairs.mp hz
  let x : ℝ := oddCoord z.1
  let y : ℝ := oddCoord z.2
  have hx : 0 ≤ x := by positivity
  have hy : 0 < y := by change 0 < (oddCoord z.2 : ℝ); exact_mod_cast oddCoord_pos z.2
  have hyy : 2 ≤ y := by
    have hh : 2 ≤ oddCoord z.2 := by unfold oddCoord; omega
    dsimp [y]
    exact_mod_cast hh
  have hxy : x ≤ y * (R : ℝ) := by
    dsimp [x, y]
    exact_mod_cast (oddCoord_mono hk).trans (hR.trans (Nat.mul_le_mul_right _ (oddCoord_mono hi)))
  have hid : x^2 - (m : ℝ)*y^2 = 1 - (m : ℝ) := pell_identity he
  have hh : y^2 ≤ 2*(y^2-1) := by nlinarith [sq_nonneg (y-2)]
  have hsq : x^2 ≤ (y*(R : ℝ))^2 := by gcongr
  have hprod : (m : ℝ)*y^2 ≤ (2*(R : ℝ)^2)*y^2 := by
    have hp := mul_le_mul_of_nonneg_left hh (show 0 ≤ (m : ℝ) by positivity)
    nlinarith only [hp, hid, hsq]
  have hf : (m : ℝ) ≤ 2 * (R : ℝ)^2 := le_of_mul_le_mul_right hprod (sq_pos_of_pos hy)
  exact_mod_cast hf

private def largeStrikes (W M Y : ℕ) : Finset ℕ :=
  (range M).filter (fun j =>
    ((Ico Y (progression W j)).filter (fun i => T i ∣ T (progression W j))).Nonempty)

set_option maxHeartbeats 1000000 in
private lemma card_large {W M Y R : ℕ} (hW : 0 < W) (hY : 1 ≤ Y)
    (hR : oddCoord (progression W M) ≤ oddCoord Y * R) :
    (largeStrikes W M Y).card ≤ (2 * R^2 + 1) * (2 * R^2 * R + 1) := by
  classical
  let S := (range (2 * R^2 + 1)).filter (1 < ·)
  let X := progression W M
  have hex (j : ℕ) (hj : j ∈ largeStrikes W M Y) :
      ∃ i : ℕ, (progression W j, i) ∈ S.biUnion (pellPairs X Y) := by
    obtain ⟨hjM, i, his⟩ := mem_filter.mp hj
    obtain ⟨hi, hd⟩ := mem_filter.mp his
    obtain ⟨hiy, hik⟩ := mem_Ico.mp hi
    obtain ⟨m, hm0⟩ := (tri_dvd_iff _ _).mp hd
    have hm : oblong (progression W j) = m * oblong i := by simpa [mul_comm] using hm0
    have hk : progression W j ≤ X := by
      unfold X progression
      gcongr
      exact (mem_range.mp hjM).le
    have hz : (progression W j, i) ∈ pellPairs X Y m :=
      mem_pellPairs.mpr ⟨hk, hik.le.trans hk, hiy, hik, hm⟩
    have hm' : 1 < m := by
      have hlt := tri_lt hik
      rw [← two_mul_tri, ← two_mul_tri] at hm
      by_contra! hn
      have hh := Nat.mul_le_mul_left (2 * T i) hn
      simp only [mul_one] at hh
      rw [mul_comm m] at hm
      omega
    exact ⟨i, mem_biUnion.mpr ⟨m, mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (pell_quotient_le hY hR hz)), hm'⟩, hz⟩⟩
  let f (j : ℕ) := (progression W j,
    if hj : j ∈ largeStrikes W M Y then (hex j hj).choose else 0)
  calc
    _ ≤ (S.biUnion (pellPairs X Y)).card := by
      refine Finset.card_le_card_of_injOn f (fun j hj => ?_) (fun j _ k _ he => ?_)
      · have hj' : j ∈ largeStrikes W M Y := hj
        change f j ∈ S.biUnion (pellPairs X Y)
        simpa only [f, dif_pos hj'] using (hex j hj').choose_spec
      · have hh := congrArg Prod.fst he
        change 1 + W * j = 1 + W * k at hh
        exact Nat.eq_of_mul_eq_mul_left hW (Nat.add_left_cancel hh)
    _ ≤ ∑ m ∈ S, (pellPairs X Y m).card := Finset.card_biUnion_le
    _ ≤ ∑ _m ∈ S, (2 * R^2 * R + 1) := by
      refine Finset.sum_le_sum fun m hm => (card_pellPairs (mem_filter.mp hm).2 hR).trans ?_
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _
        (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hm).1))) _
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply Nat.mul_le_mul_right
      simpa [S] using (card_filter_le (s := range (2 * R^2 + 1)) (p := (1 < ·)))


private noncomputable def weight (i : ℕ) : ℝ := ((i : ℝ) / 2) ^ (-(3/2) : ℝ)

private lemma weight_nonneg (i : ℕ) : 0 ≤ weight i := by unfold weight; positivity

private lemma summable_weight : Summable weight := by
  have h : Summable (fun i : ℕ => (i : ℝ) ^ (-(3/2) : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have he : weight = fun i : ℕ => (i : ℝ) ^ (-(3/2) : ℝ) *
      ((2 : ℝ)⁻¹ ^ (-(3/2) : ℝ)) := by
    funext i
    unfold weight
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity)]
  rw [he]
  exact h.mul_right _

private lemma choose_wheel :
    ∃ B : ℕ, 2 ^ 32 ≤ B ∧
      ∀ Y : ℕ, ∑ i ∈ Ico B Y, weight i ≤ 1/8 := by
  let L : ℝ := ∑' i, weight i
  have hlim : Tendsto (fun B : ℕ => ∑ i ∈ range B, weight i) atTop (𝓝 L) :=
    summable_weight.hasSum.tendsto_sum_nat
  obtain ⟨B, hB, hcut⟩ := ((eventually_ge_atTop (2 ^ 32 : ℕ)).and
    (hlim.eventually (lt_mem_nhds (show L - 1/8 < L by linarith)))).exists
  refine ⟨B, hB, fun Y => ?_⟩
  change L - 1/8 < ∑ i ∈ range B, weight i at hcut
  by_cases hy : B ≤ Y
  · rw [Finset.sum_Ico_eq_sub _ hy]
    have hs : ∑ i ∈ range Y, weight i ≤ L :=
      summable_weight.sum_le_tsum _ (fun i _ => weight_nonneg i)
    linarith
  · simp [Finset.Ico_eq_empty_of_le (le_of_not_ge hy)]

private lemma root_density {B i : ℕ} (hB : 2 ^ 32 ≤ B) (hi : 0 < i)
    (hc : (T i).Coprime B.factorial) : (roots (T i) : ℝ) / (T i : ℝ) ≤ weight i := by
  let q := T i
  have hq := tri_pos hi
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have hiR : 0 < (i : ℝ) := by exact_mod_cast hi
  have hs : ((i : ℝ) / 2)^2 ≤ (q : ℝ) := by
    have h := two_mul_tri i
    have hr : 2 * (q : ℝ) = (i : ℝ) * ((i : ℝ) + 1) := by
      exact_mod_cast h
    nlinarith [sq_nonneg (i : ℝ)]
  have hrp : (roots q : ℝ) ≤ (q : ℝ) ^ (1/32 : ℝ) := by
    have hp : ((roots q : ℝ)^32) ≤ (q : ℝ) := by exact_mod_cast roots_pow_le hB hq hc
    have hh := Real.rpow_le_rpow (show 0 ≤ (roots q : ℝ)^32 by positivity) hp
      (show 0 ≤ (1/32 : ℝ) by norm_num)
    rw [← Real.rpow_natCast_mul (show 0 ≤ (roots q : ℝ) by positivity) 32] at hh
    norm_num at hh
    exact hh
  change (roots q : ℝ) / (q : ℝ) ≤ _
  calc
    _ ≤ (q : ℝ) ^ (1/32 : ℝ) / (q : ℝ) := div_le_div_of_nonneg_right hrp hqR.le
    _ = (q : ℝ) ^ ((1/32 : ℝ) - 1) := (Real.rpow_sub_one hqR.ne' _).symm
    _ ≤ (q : ℝ) ^ (-(3/4) : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
    _ ≤ (((i : ℝ) / 2)^2) ^ (-(3/4) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hs (by norm_num)
    _ = weight i := by
      unfold weight
      rw [← Real.rpow_natCast_mul (show 0 ≤ (i : ℝ) / 2 by positivity) 2]
      norm_num

private def smallIndices (B Y : ℕ) : Finset ℕ :=
  (Ico B Y).filter (fun i => (T i).Coprime (2 * B.factorial))

private def smallStrikes (B M Y : ℕ) : Finset ℕ :=
  (smallIndices B Y).biUnion (strikes (2 * B.factorial) M)

set_option maxHeartbeats 1000000 in
private lemma card_small {B N : ℕ} (hB : 2 ^ 32 ≤ B) (hN : 1 ≤ N)
    (htail : ∑ i ∈ Ico B (N^14), weight i ≤ 1/8) :
    ((smallStrikes B (N^16) (N^14)).card : ℝ) ≤ (N : ℝ)^16 / 8 + (N : ℝ)^15 := by
  let S := smallIndices B (N^14)
  let W := 2 * B.factorial
  let M := N^16
  have hbound (i : ℕ) (hi : i ∈ S) :
      ((strikes W M i).card : ℝ) ≤ (M : ℝ) * weight i + (N : ℝ) := by
    obtain ⟨hi', hcop⟩ := mem_filter.mp hi
    obtain ⟨hib, hin⟩ := mem_Ico.mp hi'
    have hip : 0 < i := by have h := (by decide : 0 < 2 ^ 32); omega
    have hq := tri_pos hip
    have hcop' : (T i).Coprime B.factorial := hcop.of_dvd_right (dvd_mul_left _ _)
    have hr : roots (T i) ≤ N := by
      have hN' : N^14 ≤ N^16 := pow_le_pow_right₀ hN (by decide)
      have hqN : T i ≤ N^32 := by
        have hh : oblong i ≤ N^16 * N^16 :=
          Nat.mul_le_mul (hin.le.trans hN') ((Nat.succ_le_of_lt hin).trans hN')
        rw [← pow_add] at hh
        change oblong i ≤ N^32 at hh
        have h := two_mul_tri i
        omega
      by_contra! hn
      have hp : N^32 < roots (T i)^32 := Nat.pow_lt_pow_left hn (by decide)
      exact (not_lt_of_ge ((roots_pow_le hB hq hcop').trans hqN)) hp
    have hdiv : ((M / T i : ℕ) : ℝ) ≤ (M : ℝ) / (T i : ℝ) := by
      apply (le_div_iff₀ (by exact_mod_cast hq)).2
      exact_mod_cast Nat.div_mul_le_self M (T i)
    have hcount : ((strikes W M i).card : ℝ) ≤
        (((M / T i : ℕ) : ℝ) + 1) * (roots (T i) : ℝ) := by
      exact_mod_cast card_strikes (W := W) (M := M) hip hcop
    calc
      _ ≤ _ := hcount
      _ ≤ ((M : ℝ) / (T i : ℝ) + 1) * (roots (T i) : ℝ) := by gcongr
      _ = (M : ℝ) * ((roots (T i) : ℝ) / (T i : ℝ)) + (roots (T i) : ℝ) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (root_density hB hip hcop')
        (Nat.cast_nonneg M)) (Nat.cast_le.mpr hr)
  have hS : S.card ≤ N^14 := by
    rw [← card_range (N^14)]
    exact card_le_card fun i hi => mem_range.mpr (mem_Ico.mp (mem_filter.mp hi).1).2
  have hsum : ∑ i ∈ S, weight i ≤ 1/8 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => weight_nonneg i)).trans htail
  calc
    _ ≤ ∑ i ∈ S, ((strikes W M i).card : ℝ) := by
      exact_mod_cast (card_biUnion_le (s := S) (t := strikes W M))
    _ ≤ ∑ i ∈ S, ((M : ℝ) * weight i + (N : ℝ)) := sum_le_sum hbound
    _ = (M : ℝ) * (∑ i ∈ S, weight i) + (S.card : ℝ) * (N : ℝ) := by
      rw [sum_add_distrib, mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) * (1/8) + (N : ℝ)^14 * (N : ℝ) := by
      gcongr
      exact_mod_cast hS
    _ = _ := by push_cast [M]; ring

private lemma progression_injective {W : ℕ} (hW : 0 < W) : Function.Injective (progression W) := by
  intro j k h
  exact Nat.eq_of_mul_eq_mul_left hW (Nat.add_left_cancel h)

open scoped Classical

set_option maxHeartbeats 1000000 in
private lemma count_lower {B : ℕ} (hB : 2 ^ 32 ≤ B)
    (htail : ∀ Y : ℕ, ∑ i ∈ Ico B Y, weight i ≤ 1/8) :
    ∀ᶠ N : ℕ in atTop,
      N^16 / 2 ≤ Nat.count P (progression (2 * B.factorial) (N^16) + 1) := by
  classical
  let W := 2 * B.factorial
  let L := 2 * W + 3
  let D := (2 * L^2 + 1) * (2 * L^2 * L + 1)
  have hW : 0 < W := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  have hB2 : 2 ≤ B := (by decide : 2 ≤ 2^32).trans hB
  filter_upwards [eventually_ge_atTop (8 * D + 8)] with N hN
  have hN8 : 8 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  let M := N^16
  let Y := N^14
  let R := L * N^2
  have hY : 1 ≤ Y := Nat.pow_pos (by omega)
  have hM : 8 ≤ M := hN8.trans (le_self_pow₀ hN1 (by decide))
  have hR : oddCoord (progression W M) ≤ oddCoord Y * R := by
    have hM1 : 1 ≤ M := by omega
    calc
      _ = 2 * W * M + 3 := by unfold oddCoord progression; ring
      _ ≤ L * M := by
        unfold L
        have h := Nat.mul_le_mul_left 3 hM1
        simp only [mul_one] at h
        rw [add_mul]
        omega
      _ = Y * R := by unfold M Y R; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold oddCoord; omega)
  have hsmall := card_small hB hN1 (htail Y)
  change ((smallStrikes B M Y).card : ℝ) ≤ (N : ℝ)^16 / 8 + (N : ℝ)^15 at hsmall
  have hs : 4 * (smallStrikes B M Y).card ≤ M := by
    have hnR : 8 ≤ (N : ℝ) := by exact_mod_cast hN8
    have hh : 8 * (N : ℝ)^15 ≤ (N : ℝ)^16 := by
      rw [show ((N : ℝ)^16) = (N : ℝ)^15 * (N : ℝ) by ring, mul_comm 8]
      exact mul_le_mul_of_nonneg_left hnR (by positivity)
    have hreal : 4 * ((smallStrikes B M Y).card : ℝ) ≤ (M : ℝ) := by
      push_cast [M]
      linarith
    exact_mod_cast hreal
  have hlarge : 8 * (largeStrikes W M Y).card ≤ M := by
    have hb := card_large hW hY hR
    have hN4 : 1 ≤ N^4 := Nat.pow_pos (by omega)
    have hN6 : 1 ≤ N^6 := Nat.pow_pos (by omega)
    have h1 : 2 * R^2 + 1 ≤ (2 * L^2 + 1) * N^4 := by
      have hEq : 2 * R^2 = 2 * L^2 * N^4 := by unfold R; ring
      rw [hEq, add_mul, one_mul]
      exact Nat.add_le_add_left hN4 _
    have h2 : 2 * R^2 * R + 1 ≤ (2 * L^2 * L + 1) * N^6 := by
      have hEq : 2 * R^2 * R = 2 * L^2 * L * N^6 := by unfold R; ring
      rw [hEq, add_mul, one_mul]
      exact Nat.add_le_add_left hN6 _
    calc
      _ ≤ 8 * ((2 * R^2 + 1) * (2 * R^2 * R + 1)) := Nat.mul_le_mul_left _ hb
      _ ≤ 8 * (((2 * L^2 + 1) * N^4) * ((2 * L^2 * L + 1) * N^6)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ = (8 * D) * N^10 := by unfold D; ring
      _ ≤ N^11 := by
        rw [show N^11 = N * N^10 by ring]
        exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ M := pow_le_pow_right₀ hN1 (by decide)
  let bad := ({0} : Finset ℕ) ∪ smallStrikes B M Y ∪ largeStrikes W M Y
  let good := range M \ bad
  have hbad : bad.card ≤ 1 + (smallStrikes B M Y).card + (largeStrikes W M Y).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans_eq (by simp)) _)
  have hgood : M / 2 ≤ good.card := by
    have h := le_card_sdiff bad (range M)
    rw [card_range] at h
    change M - bad.card ≤ good.card at h
    omega
  have hg (j : ℕ) (hj : j ∈ good) : progression W j < progression W M + 1 ∧ P (progression W j) := by
    obtain ⟨hjM, hjbad⟩ := mem_sdiff.mp hj
    have hj0 : j ≠ 0 := by
      intro he
      apply hjbad
      simp [bad, he]
    refine ⟨Nat.lt_succ_of_le ?_, ?_, ?_⟩
    · unfold progression
      gcongr
      exact (mem_range.mp hjM).le
    · have h := Nat.mul_pos hW (Nat.pos_of_ne_zero hj0)
      unfold progression
      omega
    · intro i hi hik hd
      have hc : (T i).Coprime W :=
        (coprime_tri_progression B j hB2).of_dvd_left hd
      have hib : B ≤ i := large_index_of_coprime hi (hc.of_dvd_right (dvd_mul_left _ _))
      apply hjbad
      by_cases hy : i < Y
      · apply mem_union_left
        apply mem_union_right
        exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_Ico.mpr ⟨hib, hy⟩, hc⟩,
          mem_filter.mpr ⟨hjM, hd⟩⟩
      · apply mem_union_right
        exact mem_filter.mpr ⟨hjM, i, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hik⟩, hd⟩⟩
  rw [Nat.count_eq_card_filter_range]
  exact hgood.trans (Finset.card_le_card_of_injOn (progression W)
    (fun j hj => mem_filter.mpr ⟨mem_range.mpr (hg j hj).1, (hg j hj).2⟩)
    (progression_injective hW).injOn)

private lemma linear_subsequence :
    ∃ K : ℕ, ∀ᶠ N : ℕ in atTop,
      a (N^16 / 2) ≤ K * (N^16 / 2) ∧ P (a (N^16 / 2)) := by
  obtain ⟨B, hB, htail⟩ := choose_wheel
  let W := 2 * B.factorial
  refine ⟨3 * W + 1, ?_⟩
  filter_upwards [count_lower hB htail, eventually_ge_atTop (2 : ℕ)] with N hc hn
  let n := N^16 / 2
  have hN : 2 ≤ N^16 := hn.trans (le_self_pow₀ (by omega) (by decide))
  have hn1 : 1 ≤ n := by unfold n; omega
  change n ≤ Nat.count P (progression W (N^16) + 1) at hc
  have hcnt : n - 1 < Nat.count P (progression W (N^16) + 1) := by omega
  have ha : a n < progression W (N^16) + 1 := Nat.nth_lt_of_lt_count hcnt
  refine ⟨?_, ?_⟩
  · have h3 : N^16 ≤ 3 * n := by unfold n at *; omega
    have hh := Nat.mul_le_mul_left W h3
    unfold progression at ha
    calc
      a n ≤ 1 + W * N^16 := by omega
      _ ≤ n + W * (3 * n) := Nat.add_le_add hn1 hh
      _ = _ := by ring
  · unfold a
    apply Nat.nth_mem
    intro hfin
    exact hcnt.trans_le (Nat.count_le_card hfin _)

private lemma no_asymptotic :
    ¬ ∃ C : ℝ, Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => C * (n : ℝ) * Real.log (n : ℝ)) := by
  rintro ⟨C, h⟩
  obtain ⟨K, hK⟩ := linear_subsequence
  have ht : Tendsto (fun N : ℕ => N^16 / 2) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (max 1 (b * 2))] with N hN
    exact (Nat.le_div_iff_mul_le (by decide)).2
      (((le_max_right _ _).trans hN).trans (le_self_pow₀ ((le_max_left _ _).trans hN) (by decide)))
  by_cases hz : C = 0
  · subst C
    obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp h.isBigO
    obtain ⟨N, hN, hbad⟩ := (hK.and (ht.eventually hc)).exists
    have hp := hN.2.1
    have ha0 : a (N^16 / 2) = 0 := by
      have hbad' : ‖(a (N^16 / 2) : ℝ)‖ ≤ 0 := by simpa using hbad
      exact_mod_cast (norm_le_zero_iff.mp hbad')
    omega
  · obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp h.isBigO_symm
    have hlog : Tendsto (fun N : ℕ => Real.log (↑(N^16 / 2 : ℕ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)
    have hC : 0 < |C| := abs_pos.mpr hz
    obtain ⟨N, hN, hb, hn, hl⟩ := (hK.and ((ht.eventually hc).and
      ((ht.eventually_ge_atTop 2).and
        (hlog.eventually_gt_atTop ((|c| * (K : ℝ)) / |C| + 1))))).exists
    let n := N^16 / 2
    change 2 ≤ n at hn
    change Real.log (n : ℝ) > _ at hl
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hl0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hkR : (a n : ℝ) ≤ (K : ℝ) * (n : ℝ) := by exact_mod_cast hN.1
    change ‖C * (n : ℝ) * Real.log (n : ℝ)‖ ≤ c * ‖(a n : ℝ)‖ at hb
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnR.le, abs_of_nonneg hl0,
      abs_of_nonneg (Nat.cast_nonneg (a n) : 0 ≤ (a n : ℝ))] at hb
    have hh : |C| * Real.log (n : ℝ) ≤ |c| * (K : ℝ) := by
      apply (mul_le_mul_iff_of_pos_right hnR).mp
      calc
        _ = |C| * (n : ℝ) * Real.log (n : ℝ) := by ring
        _ ≤ _ := hb
        _ ≤ |c| * (a n : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
        _ ≤ |c| * ((K : ℝ) * (n : ℝ)) := mul_le_mul_of_nonneg_left hkR (abs_nonneg c)
        _ = _ := by ring
    have hge : |c| * (K : ℝ) / |C| < Real.log (n : ℝ) := by linarith
    exact (not_lt_of_ge hh) (by simpa [mul_comm] using (div_lt_iff₀ hC).mp hge)

end Proof_S_oeis_a137281

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a137281.main) := by
  exact Proof_S_oeis_a137281.no_asymptotic
