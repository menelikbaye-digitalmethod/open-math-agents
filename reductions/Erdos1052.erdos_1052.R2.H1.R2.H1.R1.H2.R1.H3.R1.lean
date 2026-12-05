import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1

/-! The unitary product formula of M. V. Subbarao and L. J. Warren gives a
directed graph on the prime components of a unitary perfect number. An edge
q → p means p divides the shift of the q-component. Every nonempty proper set
of prime components has an incoming edge. Removing one component also gives a
gcd that detects its multiply supplied targets. These two facts reduce the
collision bound to bounds on entries and strictly increasing internal edges. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1_H3_R1

open Finset

private theorem product_components {n : ℕ} (hn : 0 < n) :
    ∏ q ∈ n.primeFactors, (q ^ n.factorization q) = n :=
  (Nat.prod_primeFactors_pow_factorization hn.ne').symm

private theorem component_pos {n q : ℕ} (hq : q ∈ n.primeFactors) : 0 < (q ^ n.factorization q) :=
  pow_pos (Nat.prime_of_mem_primeFactors hq).pos _

/-- A product strictly between X and 2X cannot be a multiple of X. -/
private theorem no_multiple_between {X A : ℕ} (hlo : X < A) (hhi : A < 2 * X) :
    ¬ X ∣ A := by
  rintro ⟨k, rfl⟩
  by_cases hk : k ≤ 1
  · have h := Nat.mul_le_mul_left X hk
    simp only [mul_one] at h
    omega
  · have h := Nat.mul_le_mul_left X (show 2 ≤ k by omega)
    omega

/-- The denominator of the reduced abundancy of a proper block must be
supplied by the shifts outside the block. -/
theorem cut_deficit {X A V : ℕ} (hX : 0 < X) (hlo : X < A) (hhi : A < 2 * X)
    (hd : X ∣ A * V) : 1 < X / Nat.gcd X A ∧ X / Nat.gcd X A ∣ V := by
  let g := Nat.gcd X A
  have hg : 0 < g := Nat.gcd_pos_of_pos_left A hX
  have hxg : X / g * g = X := Nat.div_mul_cancel (Nat.gcd_dvd_left X A)
  have hag : A / g * g = A := Nat.div_mul_cancel (Nat.gcd_dvd_right X A)
  have hpos : 0 < X / g := Nat.div_pos (Nat.le_of_dvd hX (Nat.gcd_dvd_left X A)) hg
  have hne : X / g ≠ 1 := by
    intro he
    rw [he, one_mul] at hxg
    exact no_multiple_between hlo hhi (hxg ▸ Nat.gcd_dvd_right X A)
  refine ⟨by change 1 < X / g; omega, ?_⟩
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_right hg
  change (X / g) * g ∣ (A / g * V) * g
  rw [hxg, mul_right_comm (A / g), hag]
  exact hd

/-- Every nonempty proper set S of components receives a divisor from another
component. The strict upper bound uses the abundancy of the whole complement. -/
theorem incoming_cut {n : ℕ} (hn : 0 < n)
    (htotal : ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) = 2 * n)
    {S : Finset ℕ} (hsub : S ⊆ n.primeFactors) (hS : S.Nonempty)
    (hrest : (n.primeFactors \ S).Nonempty) :
    ∃ p ∈ S, ∃ q ∈ n.primeFactors \ S, p ∣ (1 + q ^ n.factorization q) := by
  let T := n.primeFactors \ S
  let X := ∏ p ∈ S, (p ^ n.factorization p)
  let A := ∏ p ∈ S, (1 + p ^ n.factorization p)
  let Y := ∏ p ∈ T, (p ^ n.factorization p)
  let V := ∏ p ∈ T, (1 + p ^ n.factorization p)
  have ht : T ⊆ n.primeFactors := fun _ h => (mem_sdiff.mp h).1
  have hXA : X < A := Finset.prod_lt_prod_of_nonempty
    (fun p hp => component_pos (hsub hp)) (fun p _ => by simp) hS
  have hYV : Y < V := Finset.prod_lt_prod_of_nonempty
    (fun p hp => component_pos (ht hp)) (fun p _ => by simp) hrest
  have hX : 0 < X := Finset.prod_pos (fun p hp => component_pos (hsub hp))
  have hV : 0 < V := by omega
  have hprod : V * A = 2 * (Y * X) := by
    change (∏ q ∈ n.primeFactors \ S, (1 + q ^ n.factorization q)) * (∏ q ∈ S, (1 + q ^ n.factorization q)) =
      2 * ((∏ q ∈ n.primeFactors \ S, (q ^ n.factorization q)) * ∏ q ∈ S, (q ^ n.factorization q))
    rw [prod_sdiff hsub, prod_sdiff hsub, htotal, product_components hn]
  have hlt : A < 2 * X := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_left V h
    have h₂ := Nat.mul_lt_mul_of_pos_right hYV (show 0 < 2 * X by omega)
    nlinarith only [hprod, h₁, h₂]
  have hd : X ∣ A * V := ⟨2 * Y, by nlinarith only [hprod]⟩
  obtain ⟨hdef, hdV⟩ := cut_deficit hX hXA hlt hd
  let d := X / Nat.gcd X A
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime (ne_of_gt hdef)
  have hpX : p ∣ X := (Nat.minFac_dvd d).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left X A))
  have hpV : p ∣ V := (Nat.minFac_dvd d).trans hdV
  obtain ⟨r, hr, hdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun r : ℕ => r ^ n.factorization r)).mp hpX
  have heq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (hsub hr))).mp
    (hp.dvd_of_dvd_pow hdiv)
  obtain ⟨q, hq, he⟩ := (hp.prime.dvd_finsetProd_iff (fun r : ℕ => 1 + r ^ n.factorization r)).mp hpV
  exact ⟨p, heq.symm ▸ hr, q, hq, he⟩

/-- The shift of q shares p with a different component precisely when p divides
the gcd built from the deleted component. -/
theorem deletionGcd_iff {n q p : ℕ} (hn : 0 < n)
    (htotal : ∏ s ∈ n.primeFactors, (1 + s ^ n.factorization s) = 2 * n)
    (hq : q ∈ n.primeFactors) (hp : p.Prime) :
    p ∣ (Nat.gcd (1 + q ^ n.factorization q)
      (2 * (∏ r ∈ n.primeFactors.erase q, r ^ n.factorization r) -
        ∏ r ∈ n.primeFactors.erase q, (1 + r ^ n.factorization r))) ↔ p ∣ (1 + q ^ n.factorization q) ∧
      ∃ r ∈ n.primeFactors, r ≠ q ∧ p ∣ (1 + r ^ n.factorization r) := by
  let X := (q ^ n.factorization q)
  let M := ∏ r ∈ n.primeFactors.erase q, (r ^ n.factorization r)
  let U := ∏ r ∈ n.primeFactors.erase q, (1 + r ^ n.factorization r)
  have hpos : 0 < X := component_pos hq
  have he : (1 + X) * U = 2 * (X * M) := by
    calc
      _ = ∏ s ∈ n.primeFactors, (1 + s ^ n.factorization s) := mul_prod_erase _ (fun r : ℕ => 1 + r ^ n.factorization r) hq
      _ = 2 * n := htotal
      _ = _ := by rw [← product_components hn]; congr 1; exact (mul_prod_erase _ (fun r : ℕ => r ^ n.factorization r) hq).symm
  have hle : U ≤ 2 * M := by
    by_contra! h
    have ht := Nat.mul_lt_mul_of_pos_left h hpos
    nlinarith only [he, ht, Nat.zero_le U]
  have hu : U = X * (2 * M - U) := by
    have ht := Nat.sub_add_cancel hle
    have h := congrArg (fun z : ℕ => X * z) ht
    nlinarith only [h, he]
  change p ∣ Nat.gcd ((1 + q ^ n.factorization q)) (2 * M - U) ↔ _
  rw [Nat.dvd_gcd_iff]
  apply and_congr_right
  intro hpq
  have hnot : ¬ p ∣ X := by
    intro hx
    have h1 : p ∣ 1 := (Nat.dvd_add_iff_left hx).mpr hpq
    exact hp.not_dvd_one h1
  have hdiv : p ∣ 2 * M - U ↔ p ∣ U := by
    conv_rhs => rw [hu]
    exact ⟨fun h => dvd_mul_of_dvd_right h X, fun h => (hp.dvd_mul.mp h).resolve_left hnot⟩
  rw [hdiv, hp.prime.dvd_finsetProd_iff (fun r : ℕ => 1 + r ^ n.factorization r)]
  simp only [mem_erase]
  constructor
  · rintro ⟨r, ⟨hne, hr⟩, he'⟩
    exact ⟨r, hr, hne, he'⟩
  · rintro ⟨r, hr, hne, he'⟩
    exact ⟨r, ⟨hne, hr⟩, he'⟩

/-- A prime dividing a shift is either binary or belongs to the prime support of n. -/
private theorem in_support {n q p : ℕ} (hn : 0 < n)
    (htotal : ∏ s ∈ n.primeFactors, (1 + s ^ n.factorization s) = 2 * n)
    (hq : q ∈ n.primeFactors) (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ (1 + q ^ n.factorization q)) :
    p ∈ n.primeFactors := by
  have ht : p ∣ 2 * n := htotal ▸ hd.trans (dvd_prod_of_mem (fun r : ℕ => 1 + r ^ n.factorization r) hq)
  exact (Nat.mem_primeFactors_of_ne_zero hn.ne').mpr
    ⟨hp, (hp.dvd_mul.mp ht).resolve_left
      (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))⟩

private theorem second_supplier {n p q : ℕ} (hc : 2 ≤ (n.primeFactors.filter (fun r => p ∣ 1 + r ^ n.factorization r)).card) :
    ∃ r ∈ n.primeFactors, r ≠ q ∧ p ∣ (1 + r ^ n.factorization r) := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
  by_cases h : a = q
  · exact ⟨b, (mem_filter.mp hb).1, by simpa [← h] using hab.symm, (mem_filter.mp hb).2⟩
  · exact ⟨a, (mem_filter.mp ha).1, h, (mem_filter.mp ha).2⟩

/-- Bound the odd prime factors of the deletion gcd when q has at most one
supplier, or q is the binary component. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors,
      (q = 2 ∨ (n.primeFactors.filter (fun r => q ∣ 1 + r ^ n.factorization r)).card ≤ 1) →
      let rest := n.primeFactors.erase q
      let deficit := 2 * (∏ r ∈ rest, r ^ n.factorization r) -
        ∏ r ∈ rest, (1 + r ^ n.factorization r)
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ Nat.gcd (1 + q ^ n.factorization q) deficit → p ≤ A

/-- At an odd, multiply supplied source q only prime divisors strictly greater
than q must be bounded. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors, q ≠ 2 →
      2 ≤ (n.primeFactors.filter (fun r => q ∣ 1 + r ^ n.factorization r)).card →
      let rest := n.primeFactors.erase q
      let deficit := 2 * (∏ r ∈ rest, r ^ n.factorization r) -
        ∏ r ∈ rest, (1 + r ^ n.factorization r)
      ∀ p : ℕ, p.Prime → q < p → p ∣ Nat.gcd (1 + q ^ n.factorization q) deficit → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ hall _
  let L := max A B
  refine ⟨L, ?_⟩
  intro n hn hfour p hp hp2 q hq r hr hqr hpq hpr
  obtain ⟨hnpos, heven, htotal⟩ := hall n hn
  let C := n.primeFactors.filter (fun t => t ≠ 2 ∧
    2 ≤ (n.primeFactors.filter (fun s => t ∣ 1 + s ^ n.factorization s)).card)
  let S := C.filter (fun t => L < t)
  have hsub : S ⊆ n.primeFactors := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have htwo : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hnpos.ne'⟩
  have hrest : (n.primeFactors \ S).Nonempty :=
    ⟨2, mem_sdiff.mpr ⟨htwo, fun h => (mem_filter.mp (mem_filter.mp h).1).2.1 rfl⟩⟩
  by_contra! hbig
  have hcount : 2 ≤ (n.primeFactors.filter (fun r => p ∣ 1 + r ^ n.factorization r)).card := Finset.one_lt_card.mpr
    ⟨q, mem_filter.mpr ⟨hq, hpq⟩, r, mem_filter.mpr ⟨hr, hpr⟩, hqr⟩
  have hpS : p ∈ S := mem_filter.mpr ⟨mem_filter.mpr
    ⟨in_support hnpos htotal hq hp hp2 hpq, hp2, hcount⟩, hbig⟩
  obtain ⟨t, ht, z, hz, hedge⟩ := incoming_cut hnpos htotal hsub ⟨p, hpS⟩ hrest
  obtain ⟨htC, hLt⟩ := mem_filter.mp ht
  obtain ⟨htT, ht2, htc⟩ := mem_filter.mp htC
  obtain ⟨hzT, hzS⟩ := mem_sdiff.mp hz
  have htprime := Nat.prime_of_mem_primeFactors htT
  have hg := (deletionGcd_iff hnpos htotal hzT htprime).mpr ⟨hedge, second_supplier htc⟩
  by_cases hfirst : z = 2 ∨ (n.primeFactors.filter (fun r => z ∣ 1 + r ^ n.factorization r)).card ≤ 1
  · have haa := hA n hn hfour z hzT hfirst t htprime ht2 hg
    exact (not_lt_of_ge (le_trans haa (le_max_left A B))) hLt
  · push Not at hfirst
    have hzC : z ∈ C := mem_filter.mpr ⟨hzT, hfirst.1, hfirst.2⟩
    have hzL : z ≤ L := le_of_not_gt (fun h => hzS (mem_filter.mpr ⟨hzC, h⟩))
    have hbb := hB n hn hfour z hzT hfirst.1 hfirst.2 t htprime (lt_of_le_of_lt hzL hLt) hg
    exact (not_lt_of_ge (le_trans hbb (le_max_right A B))) hLt

/-- Conversely any bound for the original collision primes bounds both kinds
of deletion gcd. The same numerical bound works for both estimates. -/
theorem converse (hall : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ 2 ∣ n ∧ ∏ s ∈ n.primeFactors, (1 + s ^ n.factorization s) = 2 * n)
    (hb : ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
      ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors,
        q ≠ r → p ∣ (1 + q ^ n.factorization q) → p ∣ (1 + r ^ n.factorization r) → p ≤ B) : H1 ∧ H2 := by
  obtain ⟨B, hB⟩ := hb
  have bound (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
      (hfour : 4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card)
      (q : ℕ) (hq : q ∈ n.primeFactors) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
      (hg : p ∣ (Nat.gcd (1 + q ^ n.factorization q)
      (2 * (∏ r ∈ n.primeFactors.erase q, r ^ n.factorization r) -
        ∏ r ∈ n.primeFactors.erase q, (1 + r ^ n.factorization r)))) : p ≤ B := by
    obtain ⟨hpos, _, htot⟩ := hall n hn
    obtain ⟨hd, r, hr, hne, he⟩ := (deletionGcd_iff hpos htot hq hp).mp hg
    exact hB n hn hfour p hp hp2 q hq r hr hne.symm hd he
  constructor
  · exact ⟨B, fun n hn hf q hq _ p hp hp2 hg => bound n hn hf q hq p hp hp2 hg⟩
  · refine ⟨B, fun n hn hf q hq _ _ p hp hlt hg => ?_⟩
    have hqlo := (Nat.prime_of_mem_primeFactors hq).two_le
    exact bound n hn hf q hq p hp (by omega) hg

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1_H3_R1
