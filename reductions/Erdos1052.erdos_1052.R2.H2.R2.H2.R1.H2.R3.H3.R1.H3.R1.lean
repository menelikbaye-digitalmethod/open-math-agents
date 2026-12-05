import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1

/-!
Remove the branching prime `q` from the balance, writing `T = S.erase q`.
Since `q ≡ 1 mod 4`, the half-shift `(1+q)/2` is odd. Its factors from
`S` occur once each. They form a set `D ⊆ T`; the remaining factor `d`
divides the fixed odd part `c`. Cancelling the entire half-shift leaves
`c/d` on the right and removes every prime in `D` from the right-hand product.

The two cases ask whether at most one prime in `D` can be large. In the
first the half-shift is squarefree and supported on `D`. In the second
it consumes a nontrivial divisor of `c`, so the residual factor is strictly
smaller than `c` and the bound may be proved for each divisor separately.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1

open scoped BigOperators

private lemma split_shift {a c q u : ℕ} {S : Finset ℕ}
    (hc : c ≠ 0) (hqS : q ∈ S) (hq4 : q % 4 = 1)
    (hlo : ∀ s ∈ S, 3 ≤ s) (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : u * (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s) :
    ∃ d ∈ c.divisors, ∃ D ⊆ S.erase q,
      (∀ s ∈ S, s ∣ 1 + q → s ∈ D) ∧ 1 + q = 2 * d * (∏ s ∈ D, s) ∧
      u * (∏ s ∈ S.erase q, (1 + s)) =
        2 ^ a * (c / d) * q * (∏ s ∈ S.erase q \ D, s) := by
  let m := (1 + q) / 2
  have hm : 1 + q = 2 * m := by dsimp [m]; omega
  have hmo : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have hm_dvd : m ∣ 1 + q := ⟨2, by omega⟩
  have hm_total := (hm_dvd.trans (Finset.dvd_prod_of_mem (fun s => 1 + s) hqS)).mul_left u
  rw [hbal] at hm_total
  have hm_oddpart : m ∣ c * (∏ s ∈ S, s) := by
    apply ((Nat.coprime_two_right.mpr hmo).pow_right (a + 1)).dvd_of_dvd_mul_left
    simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hm_total
  obtain ⟨d, v, hd, hv, hdv⟩ := Nat.dvd_mul.mp hm_oddpart
  have hshape : 1 + q = 2 * d * v := by rw [hm, ← hdv, mul_assoc]
  have hsquare : Squarefree v := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro l hl hll
    apply OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1.not_sq_dvd_prod_primes
      (fun s hs => (hS s hs).1) hl
    simpa only [pow_two] using hll.trans hv
  have hprod := Nat.prod_primeFactors_of_squarefree hsquare
  have hsub : v.primeFactors ⊆ S := by
    have hne : (∏ s ∈ S, s) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s hs => (hS s hs).1.ne_zero
    simpa only [Nat.primeFactors_prod (fun s hs => (hS s hs).1)] using Nat.primeFactors_mono hv hne
  have hqn : q ∉ v.primeFactors := by
    intro h
    have hqv := Nat.dvd_of_mem_primeFactors h
    have hqshift : q ∣ 1 + q := hshape ▸ dvd_mul_of_dvd_right hqv _
    exact (hS q hqS).1.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_left dvd_rfl).mp hqshift))
  have hD : v.primeFactors ⊆ S.erase q := fun s hs =>
    Finset.mem_erase.mpr ⟨fun e => hqn (e ▸ hs), hsub hs⟩
  refine ⟨d, Nat.mem_divisors.mpr ⟨hd, hc⟩, v.primeFactors, hD, ?_, by rwa [hprod], ?_⟩
  · intro s hs hsq
    obtain ⟨hsp, hsb⟩ := hS s hs
    have hn2 : ¬ s ∣ 2 := by
      intro h
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      have := hlo s hs
      omega
    have hnd : ¬ s ∣ d := fun h => hsb (dvd_mul_of_dvd_right (h.trans hd) _)
    rw [hshape] at hsq
    exact Nat.mem_primeFactors.mpr ⟨hsp,
      (hsp.dvd_mul.mp hsq).resolve_left (fun h => (hsp.dvd_mul.mp h).elim hn2 hnd), hsquare.ne_zero⟩
  · have hP : (∏ s ∈ S, s) = q * ((∏ s ∈ S.erase q \ v.primeFactors, s) * v) := by
      have hpart := Finset.prod_sdiff (f := fun s : ℕ => s) hD
      rw [hprod] at hpart
      rw [hpart, Finset.mul_prod_erase S (fun s => s) hqS]
    have hdpos := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hc)
    have hvpos := Nat.pos_of_ne_zero hsquare.ne_zero
    apply Nat.eq_of_mul_eq_mul_left (n := 2 * d * v) (by positivity)
    calc
      _ = u * ((1 + q) * ∏ s ∈ S.erase q, (1 + s)) := by rw [hshape]; ring
      _ = (2 * (2 ^ a * c)) * ∏ s ∈ S, s := by
        rw [Finset.mul_prod_erase S (fun s => 1 + s) hqS, hbal]
      _ = _ := by
        rw [hP]
        conv_lhs => rw [← Nat.mul_div_cancel' hd]
        ring

private lemma lt_of_shift {x y : ℕ} (hx : Odd x) (hy : Odd y) (hne : x ≠ y)
    (h : x ∣ 1 + y) : x < y := by
  have hle := Nat.le_of_dvd (by omega : 0 < 1 + y) h
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  omega

private lemma min_le_of_filter {D : Finset ℕ} {B p r : ℕ} (hp : p ∈ D) (hr : r ∈ D)
    (hne : p ≠ r) (h : (D.filter fun s => B < s).card ≤ 1) : min p r ≤ B := by
  by_contra! hlarge
  exact hne (Finset.card_le_one.mp h p (Finset.mem_filter.mpr ⟨hp, lt_min_iff.mp hlarge |>.1⟩)
    r (Finset.mem_filter.mpr ⟨hr, lt_min_iff.mp hlarge |>.2⟩))

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ l ∈ c.primeFactors, 2 ≤ c.factorization l) →
    ∃ B : ℕ, ∀ a q : ℕ, ∀ T D : Finset ℕ,
      let u := (1 + 2 ^ a) * ∏ l ∈ c.primeFactors, (1 + l ^ c.factorization l)
      5 ≤ a → q ∉ T → D ⊆ T → 3 ≤ D.card →
      insert q T ⊆ Finset.Icc 3 u →
      (∀ s ∈ insert q T, s.Prime ∧ ¬ s ∣ 2 ^ a * c) →
      1 + q = 2 * (∏ s ∈ D, s) →
      (∃ w ∈ T, ∃ z ∈ T, q < w ∧ w < z ∧ q ∣ 1 + w ∧ w ∣ 1 + z) →
      u * (∏ s ∈ T, (1 + s)) = 2 ^ a * c * q * (∏ s ∈ T \ D, s) →
      (D.filter fun s => B < s).card ≤ 1

def H2 : Prop :=
  ∀ c d : ℕ, Odd c → (∀ l ∈ c.primeFactors, 2 ≤ c.factorization l) →
    d ∈ c.divisors → 1 < d →
    ∃ B : ℕ, ∀ a q : ℕ, ∀ T D : Finset ℕ,
      let u := (1 + 2 ^ a) * ∏ l ∈ c.primeFactors, (1 + l ^ c.factorization l)
      5 ≤ a → q ∉ T → D ⊆ T → 3 ≤ D.card →
      insert q T ⊆ Finset.Icc 3 u →
      (∀ s ∈ insert q T, s.Prime ∧ ¬ s ∣ 2 ^ a * c) →
      1 + q = 2 * d * (∏ s ∈ D, s) →
      (∃ w ∈ T, ∃ z ∈ T, q < w ∧ w < z ∧ q ∣ 1 + w ∧ w ∣ 1 + z) →
      u * (∏ s ∈ T, (1 + s)) = 2 ^ a * (c / d) * q * (∏ s ∈ T \ D, s) →
      (D.filter fun s => B < s).card ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1.H3 := by
  classical
  intro h1 h2 c hc hpow
  obtain ⟨B, hB⟩ := h1 c hc hpow
  let K (d : ℕ) := if h : d ∈ c.divisors ∧ 1 < d then (h2 c d hc hpow h.1 h.2).choose else 0
  refine ⟨max B (c.divisors.sup K), ?_⟩
  intro a S
  dsimp only
  intro ha _ hI hS hbal q hq _ p r hp hr hpS hrS hne
  rintro ⟨t, htS, _, htp, htr, hprt, _⟩ hq4 _ _ _ _ _
    ⟨w, hwS, hwq, _, _, hqw, _, _, z, hzS, hzw, hwz, _⟩
  have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1.u_split (a := a) (by omega) hc
  rw [hu] at hI hbal
  have hlo : ∀ s ∈ S, 3 ≤ s := fun s hs => (Finset.mem_Icc.mp (hI hs)).1
  have hodd : ∀ s ∈ S, Odd s := fun s hs =>
    (hS s hs).1.odd_of_ne_two (by have := hlo s hs; omega)
  have hqwlt := lt_of_shift (hodd q hq) (hodd w hwS) hwq.symm hqw
  have hwzlt := lt_of_shift (hodd w hwS) (hodd z hzS) hzw.symm hwz
  let T := S.erase q
  have hchain : ∃ w ∈ T, ∃ z ∈ T, q < w ∧ w < z ∧ q ∣ 1 + w ∧ w ∣ 1 + z :=
    ⟨w, Finset.mem_erase.mpr ⟨hwq, hwS⟩, z, Finset.mem_erase.mpr ⟨by omega, hzS⟩,
      hqwlt, hwzlt, hqw, hwz⟩
  obtain ⟨d, hd, D, hDT, hmem, hshape, hcancel⟩ := split_shift hc.pos.ne' hq hq4 hlo hS hbal
  have hpD := hmem p hpS ((dvd_mul_right p r).trans ((dvd_mul_right (p * r) t).trans hprt))
  have hrD := hmem r hrS ((dvd_mul_left r p).trans ((dvd_mul_right (p * r) t).trans hprt))
  have htD := hmem t htS ((dvd_mul_left t (p * r)).trans hprt)
  have hcard : 3 ≤ D.card := by
    have hsub : ({p, r, t} : Finset ℕ) ⊆ D := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> assumption
    simpa [Finset.card_insert_of_notMem, hne, htp.symm, htr.symm] using Finset.card_le_card hsub
  have hcover : insert q T = S := Finset.insert_erase hq
  have hqT : q ∉ T := Finset.notMem_erase q S
  by_cases he : d = 1
  · subst d
    simp only [mul_one, Nat.div_one] at hshape hcancel
    have h := hB a q T D ha hqT hDT hcard (hcover ▸ hI) (hcover ▸ hS) hshape hchain hcancel
    exact (min_le_of_filter hpD hrD hne h).trans (le_max_left _ _)
  · have hgt : 1 < d := by have := Nat.pos_of_mem_divisors hd; omega
    have h := (h2 c d hc hpow hd hgt).choose_spec a q T D ha hqT hDT hcard
      (hcover ▸ hI) (hcover ▸ hS) hshape hchain hcancel
    have hK : (h2 c d hc hpow hd hgt).choose ≤ c.divisors.sup K := by
      simpa only [K, dif_pos (And.intro hd hgt)] using (Finset.le_sup (f := K) hd)
    exact (min_le_of_filter hpD hrD hne h).trans (hK.trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H3_R1
