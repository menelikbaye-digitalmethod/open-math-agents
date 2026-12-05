import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1

/-! Restrictions from disjoint factors of the binary and odd prime-power components.
The valuation of the exponent of 5304641 can only be 2 or 6. In either case
at least five odd primes repeat, and 17, 43, 73 and 109 do not divide the
exponent of 2. The count uses only coprimality and residues of the cofactors. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3 facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2
  (dvd_odd_mul_16 prime_65537)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1
  (shift_dvd_of_odd prime_5304641)

/-- The prime 5 already supplies the only copy of 3. An odd prime other than 5
that divides n and is 2 modulo 3 must itself occur at least twice. -/
private theorem repeated_of_mod_three {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (large : ∀ z ∈ S, 128 ≤ z) (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    {p : ℕ} (hp : p.Prime) (p2 : p ≠ 2) (p5 : p ≠ 5) (pn : p ∣ 2*n) (res : p%3=2) : p ∈ S := by
  have pd : p ∣ n := (hp.dvd_mul.mp pn).resolve_left (fun h => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  obtain ⟨K,K',P,hP,hK,_,_,E,mem⟩ := setup7 hn hS h2
  obtain ⟨_,_,unique,_⟩ := facts hP hK E
  have small {r : ℕ} (hr : r < 128) : r ∉ S := fun h => (Nat.not_le.mpr hr) (large r h)
  have five := (mem 5).mpr ⟨by decide, by decide, h5, small (by decide)⟩
  by_contra absent
  have prime_mem := (mem p).mpr ⟨hp,p2,pd,absent⟩
  exact p5 (unique 3 (by decide) (by decide) (small (by decide)) p prime_mem 5 five
    (Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, res])) (by decide))

/-- Each pairwise coprime divisor in F forces a distinct repeated prime. -/
theorem count_disjoint_factors {n : ℕ} {S F : Finset ℕ}
    (force : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ 2*n → p%3=2 → p ∈ S)
    (res : ∀ b ∈ F, b%3=2 ∧ ¬2 ∣ b ∧ ¬5 ∣ b)
    (cop : ∀ b ∈ F, ∀ c ∈ F, b ≠ c → Nat.Coprime b c)
    (divides : ∀ b ∈ F, b ∣ 2*n) : F.card ≤ S.card := by
  classical
  have pick (b : ℕ) (h : b ∈ F) : ∃ p, p ∈ S ∧ p.Prime ∧ p ∣ b := by
    obtain ⟨p,hp,hd,hr⟩ := exists_prime_mod3 _ (res b h).1
    have h2 : p ≠ 2 := by rintro rfl; exact (res b h).2.1 hd
    have h5 : p ≠ 5 := by rintro rfl; exact (res b h).2.2 hd
    exact ⟨p,force p hp h2 h5 (hd.trans (divides b h)) hr,hp,hd⟩
  let f (b : ℕ) := if h : b ∈ F then (pick b h).choose else 0
  have spec (b : ℕ) (h : b ∈ F) : f b ∈ S ∧ (f b).Prime ∧ f b ∣ b := by
    simpa only [f,dif_pos h] using (pick b h).choose_spec
  apply Finset.card_le_card_of_injOn f (fun x hx => (spec x hx).1)
  intro x hx y hy eq
  by_contra neq
  have hy' : f x ∣ y := eq ▸ (spec y hy).2.2
  exact (spec x hx).2.1.ne_one (Nat.eq_one_of_dvd_coprimes (cop x hx y hy neq) (spec x hx).2.2 hy')

/-- Any selected factors of the rational product give a certificate against a
proposed lower bound for the total number of repeated primes. -/
theorem partial_product_bound {S D : Finset ℕ} {k : ℕ}
    (floor : ∀ z ∈ S, S.card+3 ≤ z) (Dsub : D ⊆ S) (hk : k ≤ S.card)
    (cap : ∏ z ∈ S, (((z : ℚ)+1)/(z-2-(S.card : ℚ))) ≤ 2101/2097) :
    ∏ z ∈ D, (((z : ℚ)+1)/(z-2-(k : ℚ))) ≤ 2101/2097 := by
  have den (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ)-2-(S.card : ℚ) := by
    have cast : (S.card : ℚ)+3 ≤ (z : ℚ) := by exact_mod_cast floor z hz
    linarith
  have one (z : ℕ) (hz : z ∈ S) : (1 : ℚ) ≤ (z+1)/((z : ℚ)-2-(S.card : ℚ)) := by
    rw [le_div_iff₀ (den z hz)]; linarith
  apply le_trans _ cap
  apply le_trans _ (Finset.prod_le_prod_of_subset_of_one_le Dsub
    (fun z hz => zero_le_one.trans (one z (Dsub hz))) (fun z hz _ => one z hz))
  apply Finset.prod_le_prod
  · intro z hz
    have h := den z (Dsub hz)
    have h' : (k : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hk
    exact div_nonneg (by positivity) (by linarith)
  · intro z hz
    apply div_le_div_of_nonneg_left (by positivity) (den z (Dsub hz))
    have h' : (k : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hk
    linarith

private theorem component {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime)
    (hd : p ∣ n) : p^(n.factorization p)+1 ∣ 2*n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, Nat.add_comm (p^_)]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩)

private theorem shifted {n p v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime)
    (hd : p ∣ n) (vEq : (n.factorization p).factorization 2 = v) : p^(2^v)+1 ∣ 2*n := by
  let e := n.factorization p
  have pos : e ≠ 0 := (hp.factorization_pos_of_dvd hn.2.ne' hd).ne'
  have co := Nat.coprime_ordCompl Nat.prime_two pos
  have odd : Odd (e/2^e.factorization 2) := by
    apply Nat.odd_iff.mpr
    rcases Nat.even_or_odd (e/2^e.factorization 2) with h|h
    · exact absurd (Nat.Coprime.coprime_dvd_right (even_iff_two_dvd.mp h) co) (by decide)
    · exact Nat.odd_iff.mp h
  have sm := shift_dvd_of_odd p (e.factorization 2) _ odd
  rw [Nat.ordProj_mul_ordCompl_eq_self] at sm
  rw [←vEq]
  exact sm.trans (component hn hp hd)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2400000 in
/-- The two surviving valuations each force five repeated primes. If 17 or 73
also divides the binary exponent the number rises to seven, and 109 forces nine.
The numerical witnesses need only have coprime supports, so no primality claim
for a large cofactor is assumed. -/
private theorem count_profiles {n : ℕ} {S : Finset ℕ} (low : Bool)
    (force : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ 2*n → p%3=2 → p ∈ S)
    (binary : 2^(16*11)+1 ∣ 2*n)
    (shift : 5304641^(if low then 4 else 64)+1 ∣ 2*n) :
    5 ≤ S.card ∧ (2^(16*17)+1 ∣ 2*n → 7 ≤ S.card) ∧
    (2^(16*73)+1 ∣ 2*n → 7 ≤ S.card) ∧
    (2^(16*109)+1 ∣ 2*n → 2^(16*1199)+1 ∣ 2*n → 9 ≤ S.card) := by
  let seed (m : ℕ) := 2^(16*m)+1
  let third := seed 11 / (65537*5304641)
  let crossed := 49113414433367316737
  -- The mixed factor was located using the FactorDB entry for 2^19184+1.
  -- All divisibility, residues, and coprimality tests are verified below.
  let quotient := seed 1199 / (seed 109 * (seed 11/65537) * crossed)
  let m (t : Fin 4) : ℕ := ![1,17,73,109] t
  let prime (t : Fin 4) : ℕ := ![1,5441,4673,6977] t
  let extra (t : Fin 4) : ℕ := if t=0 then 1 else seed (m t)
  let mixed (t : Fin 4) : ℕ := if t=3 then seed 1199 else 1
  let size (t : Fin 4) : ℕ := ![5,7,7,9] t
  let base : Finset ℕ := {65537,5304641,third}
  let powered (l : Bool) : Finset ℕ := if l then {404279242553,979292777821577}
    else {40961,(5304641^64+1)/(2*40961)}
  let factors (l : Bool) (t : Fin 4) : Finset ℕ := base ∪ powered l ∪
    (if t=0 then ∅ else {prime t,seed (m t)/(65537*prime t)}) ∪
    (if t=3 then {crossed,quotient} else ∅)
  have checked : ∀ l : Bool, ∀ t : Fin 4, let F := factors l t
      F.card = size t ∧ (∀ b ∈ F, b%3=2 ∧ ¬2 ∣ b ∧ ¬5 ∣ b) ∧
      (∀ b ∈ F, ∀ c ∈ F, b ≠ c → Nat.Coprime b c) ∧
      (∀ b ∈ F, b ∣ seed 11 ∨ b ∣ 5304641^(if l then 4 else 64)+1 ∨ b ∣ extra t ∨ b ∣ mixed t) := by
    decide +kernel
  have bound (t : Fin 4) (hd : extra t ∣ 2*n) (hx : mixed t ∣ 2*n) : size t ≤ S.card := by
    obtain ⟨hc,hr,hp,hs⟩ := checked low t
    rw [←hc]
    apply count_disjoint_factors force hr hp
    intro b hb
    rcases hs b hb with h|h|h|h
    · exact h.trans binary
    · exact h.trans shift
    · exact h.trans hd
    · exact h.trans hx
  exact ⟨bound 0 (one_dvd _) (one_dvd _), fun h => bound 1 h (one_dvd _),
    fun h => bound 2 h (one_dvd _), fun h h' => bound 3 h h'⟩

/-- Eliminate the middle valuation and four prime divisors of the binary exponent. -/
theorem exponent_sieve {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (floor : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (cap : ∏ z ∈ S, (((z : ℚ)+1)/(z-2-(S.card : ℚ))) ≤ 2101/2097)
    (h5 : 5 ∣ n) (res : padicValNat 2 n % 32 = 16) (h11 : 11 ∣ padicValNat 2 n)
    (fermat : 65537^2 ∣ n) (base : 5304641^2 ∣ n) (three : 3 ≤ S.card)
    (cases : (n.factorization 5304641).factorization 2 = 2 ∨
      (n.factorization 5304641).factorization 2 = 4 ∨ (n.factorization 5304641).factorization 2 = 6) :
    ((n.factorization 5304641).factorization 2 = 2 ∨ (n.factorization 5304641).factorization 2 = 6) ∧
    5 ≤ S.card ∧ ¬17 ∣ padicValNat 2 n ∧ ¬43 ∣ padicValNat 2 n ∧
    ¬73 ∣ padicValNat 2 n ∧ ¬109 ∣ padicValNat 2 n := by
  let a := padicValNat 2 n
  let v := (n.factorization 5304641).factorization 2
  have pos : ∀ j : ℕ, j%32=16 → 1 ≤ j := by
    intro j hj
    exact (show 1 ≤ j%32 by rw [hj]; decide).trans (Nat.mod_le _ _)
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (pos _ res)
  have force := fun p => @repeated_of_mod_three n S hn hS (fun z hz => (floor z hz).1) h2 h5 p
  have bin : 2^a+1 ∣ 2*n := by simpa [a, Nat.factorization_def n Nat.prime_two] using component hn Nat.prime_two h2
  have seed (m : ℕ) (odd : m%2=1) (hd : m ∣ a) : 2^(16*m)+1 ∣ 2*n :=
    (dvd_odd_mul_16 res odd hd dvd_rfl).trans bin
  have zmem : 65537 ∈ S := (hS _).mpr ⟨prime_65537,by decide,fermat⟩
  have bmem : 5304641 ∈ S := (hS _).mpr ⟨prime_5304641,by decide,base⟩
  have fold := fun {D : Finset ℕ} {k : ℕ} (hD : D ⊆ S) (hk : k ≤ S.card) =>
    partial_product_bound (fun z hz => (floor z hz).2) hD hk cap
  have sh {t : ℕ} (h : v=t) := shifted hn prime_5304641 ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans base) h
  have member {p : ℕ} (pr : p.Prime) (odd : p ≠ 2) (five : p ≠ 5) (r : p%3=2)
      {w : ℕ} (d : p ∣ w) (source : w ∣ 2*n) : p ∈ S := force p pr odd five (d.trans source) r
  have noMiddle : v ≠ 4 := by
    intro h
    have mem := member (p:=3041) (by norm_num) (by decide) (by decide) (by decide)
      (by decide : 3041 ∣ 5304641^(2^4)+1) (sh h)
    have product := fold (Finset.singleton_subset_iff.mpr mem) three
    exact (by decide +kernel : ¬(∏ z ∈ ({3041} : Finset ℕ), (((z:ℚ)+1)/(z-2-(3:ℚ)))) ≤ 2101/2097) product
  have vr : v=2 ∨ v=6 := cases.elim Or.inl (fun h => Or.inr (h.resolve_left noMiddle))
  have counts := fun (l : Bool) (h : 5304641^(if l then 4 else 64)+1 ∣ 2*n) =>
    count_profiles l force (seed 11 (by decide) h11) h
  have cs : 5 ≤ S.card ∧ (2^(16*17)+1 ∣ 2*n → 7 ≤ S.card) ∧
      (2^(16*73)+1 ∣ 2*n → 7 ≤ S.card) ∧
      (2^(16*109)+1 ∣ 2*n → 2^(16*1199)+1 ∣ 2*n → 9 ≤ S.card) := by
    rcases vr with h|h
    · exact counts true (sh h)
    · exact counts false (sh h)
  obtain ⟨five,c17,c73,c109⟩ := cs
  refine ⟨vr,five,?_,?_,?_,?_⟩
  · intro hd
    have src := seed 17 (by decide) hd
    have mem := member (p:=5441) (by norm_num) (by decide) (by decide) (by decide)
      (by decide +kernel : 5441 ∣ 2^(16*17)+1) src
    have sub : ({65537,5441} : Finset ℕ) ⊆ S := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨zmem,mem⟩
    have product := fold sub (c17 src)
    exact (by decide +kernel : ¬(∏ z ∈ ({65537,5441} : Finset ℕ), (((z:ℚ)+1)/(z-2-(7:ℚ)))) ≤ 2101/2097) product
  · intro hd
    have src := seed 43 (by decide) hd
    have mem := member (p:=2753) (by norm_num) (by decide) (by decide) (by decide)
      (by decide +kernel : 2753 ∣ 2^(16*43)+1) src
    have sub : ({2753} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr mem
    have product := fold sub five
    exact (by decide +kernel : ¬(∏ z ∈ ({2753} : Finset ℕ), (((z:ℚ)+1)/(z-2-(5:ℚ)))) ≤ 2101/2097) product
  · intro hd
    have src := seed 73 (by decide) hd
    have mem := member (p:=4673) (by norm_num) (by decide) (by decide) (by decide)
      (by decide +kernel : 4673 ∣ 2^(16*73)+1) src
    have sub : ({4673,65537} : Finset ℕ) ⊆ S := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨mem,zmem⟩
    have product := fold sub (c73 src)
    exact (by decide +kernel : ¬(∏ z ∈ ({4673,65537} : Finset ℕ), (((z:ℚ)+1)/(z-2-(7:ℚ)))) ≤ 2101/2097) product
  · intro hd
    have src := seed 109 (by decide) hd
    have mem := member (p:=6977) (by norm_num) (by decide) (by decide) (by decide)
      (by decide +kernel : 6977 ∣ 2^(16*109)+1) src
    have both : 1199 ∣ a := (by decide : Nat.Coprime 11 109).mul_dvd_of_dvd_of_dvd h11 hd
    have mix := seed 1199 (by decide) both
    have sub : ({6977,65537,5304641} : Finset ℕ) ⊆ S := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨mem,zmem,bmem⟩
    have product := fold sub (c109 src mix)
    exact (by decide +kernel : ¬(∏ z ∈ ({6977,65537,5304641} : Finset ℕ), (((z:ℚ)+1)/(z-2-(9:ℚ)))) ≤ 2101/2097) product

/-- The surviving valuation 2 case with the new divisibility restrictions. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    16 ∣ n.factorization 65537 →
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    ¬ 5 ∣ padicValNat 2 n → 11 ∣ padicValNat 2 n →
    5304641 ^ 2 ∣ n → Even (n.factorization 5304641) → 3 ≤ S.card →
    (n.factorization 5304641).factorization 2 = 2 → 5 ≤ S.card →
    ¬17 ∣ padicValNat 2 n → ¬43 ∣ padicValNat 2 n →
    ¬73 ∣ padicValNat 2 n → ¬109 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

/-- The surviving valuation 6 case with the new divisibility restrictions. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    16 ∣ n.factorization 65537 →
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    ¬ 5 ∣ padicValNat 2 n → 11 ∣ padicValNat 2 n →
    5304641 ^ 2 ∣ n → Even (n.factorization 5304641) → 3 ≤ S.card →
    (n.factorization 5304641).factorization 2 = 6 → 5 ≤ S.card →
    ¬17 ∣ padicValNat 2 n → ¬43 ∣ padicValNat 2 n →
    ¬73 ∣ padicValNat 2 n → ¬109 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hN S hS floor cap four h3 h5 h7 h19 extend six sixteen h31 small h223 h607 large mass two residue fermat no3 no7 exp16 ecases no5 h11 base even three cases
  obtain ⟨v,card,s17,s43,s73,s109⟩ :=
    exponent_sieve hn hS floor cap h5 residue h11 fermat base three cases
  rcases v with t | t
  · exact (hA n hn hN S hS floor cap four h3 h5 h7 h19 extend six sixteen h31 small h223 h607 large mass two residue fermat no3 no7 exp16 ecases no5 h11 base even three t card s17 s43 s73 s109).trans (le_max_left _ _)
  · exact (hB n hn hN S hS floor cap four h3 h5 h7 h19 extend six sixteen h31 small h223 h607 large mass two residue fermat no3 no7 exp16 ecases no5 h11 base even three t card s17 s43 s73 s109).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1
