import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2

/-! 80 explicit odd-index exclusions in the exact valuation-seven branch. The forced F7 Lucas certificates are from @asher-lanzone, parent reduction #42231. The new finite prime-path obstruction certificates and rational caps are independently checked. -/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
namespace OMA.HighSevenSieve
lemma adm_sub {S T : Finset ℕ} (hsub : T ⊆ S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097) :
    ∏ p∈T, (((p:ℚ)+1)/((p:ℚ)-2-T.card)) ≤ 2101/2097 := by
  have hcard : (T.card:ℚ)≤S.card := by exact_mod_cast card_le_card hsub
  have hpos (p : ℕ) (hp : p∈S) : (0:ℚ)<(p:ℚ)-2-S.card := by
    have hh : (S.card:ℚ)+3≤p := by exact_mod_cast hadm p hp
    linarith
  have h1 (p : ℕ) (hp : p∈S) : (1:ℚ)≤((p:ℚ)+1)/((p:ℚ)-2-S.card) := by
    rw [le_div_iff₀ (hpos p hp)]
    have hc : (0:ℚ)≤S.card := by positivity
    linarith
  apply le_trans _ hprod
  apply le_trans _ (prod_le_prod_of_subset_of_one_le (f:=fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-2-S.card)) hsub
      (fun p hp => zero_le_one.trans (h1 p (hsub hp))) (fun p hp _ => h1 p hp))
  apply prod_le_prod
  · intro p hp
    exact div_nonneg (by positivity) (by linarith [hpos p (hsub hp)])
  · intro p hp
    exact div_le_div_of_nonneg_left (by positivity) (hpos p (hsub hp)) (by linarith)

lemma seed {a d p : ℕ} (h : a % (2*d)=d) (hp : (2:ZMod p)^d+1=0) :
    p ∣ 2^a+1 := by
  have hd : p ∣ 2^d+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    exact hp
  have he : 2^d+1 ∣ 2^a+1 := by
    obtain ⟨t,ha⟩ : ∃ t, a=d*(2*t+1) := ⟨a/(2*d),by
      have hh := Nat.div_add_mod a (2*d)
      rw [h] at hh
      linarith only [hh]⟩
    rw [ha,pow_mul]
    have hh := Odd.nat_add_dvd_pow_add_pow (2^d) 1 (n:=2*t+1) ⟨t,rfl⟩
    simpa using hh
  exact hd.trans he

end OMA.HighSevenSieve

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
namespace OMA.HighSevenSieve

lemma small_exclusion {S : Finset ℕ} (hadm : ∀ p∈S, 128≤p ∧ S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    {q : ℕ} (hq : q<2100) : q∉S := by
  intro hqS
  have hh := adm_sub (singleton_subset_iff.mpr hqS) (fun p hp => (hadm p hp).2) hprod
  simp only [card_singleton,prod_singleton,Nat.cast_one] at hh
  have hq128 : (128:ℚ)≤q := by exact_mod_cast (hadm q hqS).1
  have hh' : (0:ℚ)<(q:ℚ)-2-1 := by linarith
  rw [div_le_iff₀ hh'] at hh
  have hq' : (q:ℚ)<2100 := by exact_mod_cast hq
  linarith only [hh,hq']

lemma source_dvd {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p∈n.primeFactors) (hq : q.Prime) (hq2 : q≠2)
    (hd : q∣1+p^n.factorization p) : q∣n := by
  have hh := hd.trans (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) hp)
  rw [prod_eq_two_mul hn] at hh
  exact (hq.dvd_mul.mp hh).resolve_left (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))

lemma source_simple {n p : ℕ} {S : Finset ℕ} (hn0 : n≠0)
    (hS : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (hp : p.Prime) (hp2 : p≠2) (hd : p∣n) (hpS : p∉S) :
    1+p^n.factorization p=p+1 := by
  have hpos := hp.factorization_pos_of_dvd hn0 hd
  have hn2 : ¬ 2≤n.factorization p := fun h => hpS ((hS p).mpr ⟨hp,hp2,(hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
  have he : n.factorization p=1 := by omega
  rw [he,pow_one,add_comm]

lemma source_collision {n p r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p∈n.primeFactors) (hr : r∈n.primeFactors) (hne : p≠r)
    (hq : q.Prime) (hq2 : q≠2)
    (hpq : q∣1+p^n.factorization p) (hrq : q∣1+r^n.factorization r) : q^2∣n := by
  have hsub : ({p,r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  have hh := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => 1+x^n.factorization x) hsub
  rw [Finset.prod_pair hne,prod_eq_two_mul hn] at hh
  have hd : q^2∣2*n := by rw [pow_two]; exact (mul_dvd_mul hpq hrq).trans hh
  have hcop : Nat.Coprime (q^2) 2 := Nat.Coprime.pow_left _ ((Nat.coprime_primes hq Nat.prime_two).mpr hq2)
  exact hcop.dvd_of_dvd_mul_left hd

end OMA.HighSevenSieve

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
namespace OMA.HighSevenSieve
lemma seed_dvd_n {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0<padicValNat 2 n) (hp : p.Prime) (hp2 : p≠2)
    (hd : p∣2^(padicValNat 2 n)+1) : p∣n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2 : 2∣n := dvd_of_one_le_padicValNat ha
  have hmem : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn0⟩
  apply source_dvd hn hmem hp hp2
  rw [Nat.factorization_def n Nat.prime_two,add_comm]
  exact hd
end OMA.HighSevenSieve

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
namespace OMA.HighSevenSieve

lemma simple_dvd_n {n p q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (hp : p.Prime) (hp2 : p≠2) (hpn : p∣n) (hpS : p∉S)
    (hq : q.Prime) (hq2 : q≠2) (hd : q∣p+1) : q∣n := by
  have hm : p∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩
  apply source_dvd hn hm hq hq2
  rw [source_simple hn.2.ne' hS hp hp2 hpn hpS]
  exact hd

lemma simple_collision {n p r q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x∈S ↔ x.Prime ∧ x≠2 ∧ x^2∣n)
    (hp : p.Prime) (hp2 : p≠2) (hpn : p∣n) (hpS : p∉S)
    (hr : r.Prime) (hr2 : r≠2) (hrn : r∣n) (hrS : r∉S) (hne : p≠r)
    (hq : q.Prime) (hq2 : q≠2) (hpq : q∣p+1) (hrq : q∣r+1) : q∈S := by
  have hm : p∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩
  have hrm : r∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr,hrn,hn.2.ne'⟩
  apply (hS q).mpr
  refine ⟨hq,hq2,source_collision hn hm hrm hne hq hq2 ?_ ?_⟩
  · rw [source_simple hn.2.ne' hS hp hp2 hpn hpS]; exact hpq
  · rw [source_simple hn.2.ne' hS hr hr2 hrn hrS]; exact hrq

end OMA.HighSevenSieve

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
namespace OMA.HighSevenSieve
set_option maxHeartbeats 100000 in
lemma force_all {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm : ∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p)
    (hprod : ∏ p ∈ S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h5 : 5∣n) (h19 : 19∣n) (h223 : 223∣n) (h607 : 607∣n)
    (hsmall : ∀ q : ℕ, q.Prime → q∣n → q<2100 →
      q=2∨q=3∨q=5∨q=7∨q=19∨q=31∨q=223∨q=607)
    (ha : 0 < padicValNat 2 n) :
    ∀ p q : ℕ, p.Prime → 607<p → p∣2^(padicValNat 2 n)+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S := by
  intro p q hp hp607 hd hq hq2 hqhi hq31 hq223 hq607 hqd
  by_contra hpS
  have hp2 : p≠2 := by omega
  have hpn := seed_dvd_n hn ha hp hp2 hd
  have hqn := simple_dvd_n hn hS hp hp2 hpn hpS hq hq2 hqd
  have hqS := small_exclusion hadm hprod hqhi
  have block (r : ℕ) (hr : r.Prime) (hr2 : r≠2) (hrn : r∣n) (hrhi : r<2100) (hrp : r≤607)
      (hrq : q∣r+1) : False := by
    have hrS := small_exclusion hadm hprod hrhi
    have hne : p≠r := by omega
    exact hqS (simple_collision hn hS hp hp2 hpn hpS hr hr2 hrn hrS hne hq hq2 hqd hrq)
  rcases hsmall q hq hqn hqhi with he|he|he|he|he|he|he|he
  · exact hq2 he
  · exact block 5 (by norm_num) (by decide) h5 (by decide) (by decide) (by rw [he]; decide)
  · exact block 19 (by norm_num) (by decide) h19 (by decide) (by decide) (by rw [he]; decide)
  · exact block 223 (by norm_num) (by decide) h223 (by decide) (by decide) (by rw [he]; decide)
  · exact block 607 (by norm_num) (by decide) h607 (by decide) (by decide) (by rw [he]; decide)
  · exact hq31 he
  · exact hq223 he
  · exact hq607 he

end OMA.HighSevenSieve

open Finset
namespace OMA.HighSevenSieve

lemma adm_sub_card {S T : Finset ℕ} {c : ℕ} (hsub : T ⊆ S)
    (hc : c≤S.card) (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097) :
    ∏ p∈T, (((p:ℚ)+1)/((p:ℚ)-2-c)) ≤ 2101/2097 := by
  have hcard : (c:ℚ)≤S.card := by exact_mod_cast hc
  have hpos (p : ℕ) (hp : p∈S) : (0:ℚ)<(p:ℚ)-2-S.card := by
    have hh : (S.card:ℚ)+3≤p := by exact_mod_cast hadm p hp
    linarith
  have h1 (p : ℕ) (hp : p∈S) : (1:ℚ)≤((p:ℚ)+1)/((p:ℚ)-2-S.card) := by
    rw [le_div_iff₀ (hpos p hp)]
    have hc : (0:ℚ)≤S.card := by positivity
    linarith
  apply le_trans _ hprod
  apply le_trans _ (prod_le_prod_of_subset_of_one_le (f:=fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-2-S.card)) hsub
      (fun p hp => zero_le_one.trans (h1 p (hsub hp))) (fun p hp _ => h1 p hp))
  apply prod_le_prod
  · intro p hp
    exact div_nonneg (by positivity) (by linarith [hpos p (hsub hp)])
  · intro p hp
    exact div_le_div_of_nonneg_left (by positivity) (hpos p (hsub hp)) (by linarith)

lemma two_extra_card {S T : Finset ℕ} {x y : ℕ} (hsub : T⊆S)
    (hx : x∈S) (hy : y∈S) (hne : x≠y) (hxt : x∉T) (hyt : y∉T) :
    T.card+2≤S.card := by
  have hh : insert x (insert y T) ⊆ S := by
    exact insert_subset_iff.mpr ⟨hx,insert_subset_iff.mpr ⟨hy,hsub⟩⟩
  have hx' : x∉insert y T := by simp [hne,hxt]
  have hc := card_le_card hh
  rw [card_insert_of_notMem hx',card_insert_of_notMem hyt] at hc
  omega

-- Fermat F7 Lucas certificates reproduced from the parent reduction by @asher-lanzone.
private theorem lucas {p : ℕ} (g : ZMod p) (L : List (ℕ × ℕ))
    (fac : p - 1 = (L.map (fun f => f.1 ^ f.2)).prod)
    (unit : g ^ (p - 1) = 1)
    (factors : ∀ f ∈ L, Nat.Prime f.1 ∧ g ^ ((p - 1) / f.1) ≠ 1) : Nat.Prime p := by
  apply lucas_primality p g unit
  intro q hq hd
  rw [fac] at hd
  obtain ⟨_, hm, hd⟩ := hq.prime.dvd_prod_iff.mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hprime, hpow⟩ := factors f hf
  rwa [(Nat.prime_dvd_prime_iff_eq hq hprime).mp (hq.dvd_of_dvd_pow hd)]

private theorem prime_2 : Nat.Prime 2 := by norm_num

private theorem prime_7 : Nat.Prime 7 := by norm_num

private theorem prime_449 : Nat.Prime 449 := by norm_num

private theorem prime_3 : Nat.Prime 3 := by norm_num

private theorem prime_181 : Nat.Prime 181 := by norm_num

private theorem prime_52673 : Nat.Prime 52673 := by norm_num

private theorem prime_1896229 : Nat.Prime 1896229 := by
  apply lucas (2 : ZMod 1896229) [(2, 2), (3, 2), (52673, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_52673, by reduce_mod_char; decide⟩

private theorem prime_18533742247 : Nat.Prime 18533742247 := by
  apply lucas (6 : ZMod 18533742247) [(2, 1), (3, 3), (181, 1), (1896229, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_181 | exact prime_1896229, by reduce_mod_char; decide⟩

private theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  apply lucas (2 : ZMod 116503103764643) [(2, 1), (7, 1), (449, 1), (18533742247, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_7 | exact prime_449 | exact prime_18533742247, by reduce_mod_char; decide⟩

private theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  apply lucas (3 : ZMod 59649589127497217) [(2, 9), (116503103764643, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_116503103764643, by reduce_mod_char; decide⟩

private theorem prime_5 : Nat.Prime 5 := by norm_num

private theorem prime_12497 : Nat.Prime 12497 := by norm_num

private theorem prime_2203 : Nat.Prime 2203 := by norm_num

private theorem prime_139 : Nat.Prime 139 := by norm_num

private theorem prime_1783 : Nat.Prime 1783 := by norm_num

private theorem prime_6939437 : Nat.Prime 6939437 := by
  apply lucas (2 : ZMod 6939437) [(2, 2), (7, 1), (139, 1), (1783, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_7 | exact prime_139 | exact prime_1783, by reduce_mod_char; decide⟩

private theorem prime_55515497 : Nat.Prime 55515497 := by
  apply lucas (3 : ZMod 55515497) [(2, 3), (6939437, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_6939437, by reduce_mod_char; decide⟩

private theorem prime_733803839347 : Nat.Prime 733803839347 := by
  apply lucas (2 : ZMod 733803839347) [(2, 1), (3, 1), (2203, 1), (55515497, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_2203 | exact prime_55515497, by reduce_mod_char; decide⟩

private theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  apply lucas (21 : ZMod 5704689200685129054721) [(2, 9), (3, 5), (5, 1), (12497, 1), (733803839347, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_12497 | exact prime_733803839347, by reduce_mod_char; decide⟩


lemma f7_forced {a : ℕ} {S : Finset ℕ}
    (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a%256=128) :
    59649589127497217∈S ∧ 5704689200685129054721∈S := by
  constructor
  · exact force _ 3 prime_59649589127497217 (by decide) (seed (p:=59649589127497217) (d:=128) h (by reduce_mod_char))
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact force _ 7 prime_5704689200685129054721 (by decide) (seed (p:=5704689200685129054721) (d:=128) h (by reduce_mod_char))
      (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end OMA.HighSevenSieve

open Finset
namespace OMA.HighSevenSieve

lemma mem7681 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 3840 = 1920) : 7681∈S :=
  force 7681 23 (by norm_num) (by decide) (seed (d:=1920) (p:=7681) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem10753 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 1792 = 896) : 10753∈S :=
  force 10753 19 (by norm_num) (by decide) (seed (d:=896) (p:=10753) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem17921 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 8960 = 4480) : 17921∈S :=
  force 17921 3 (by norm_num) (by decide) (seed (d:=4480) (p:=17921) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem18433 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 2304 = 1152) : 18433∈S :=
  force 18433 13 (by norm_num) (by decide) (seed (d:=1152) (p:=18433) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem19457 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 4864 = 2432) : 19457∈S :=
  force 19457 3 (by norm_num) (by decide) (seed (d:=2432) (p:=19457) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem26113 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 13056 = 6528) : 26113∈S :=
  force 26113 11 (by norm_num) (by decide) (seed (d:=6528) (p:=26113) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem32257 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 16128 = 8064) : 32257∈S :=
  force 32257 127 (by norm_num) (by decide) (seed (d:=8064) (p:=32257) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem36353 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 18176 = 9088) : 36353∈S :=
  force 36353 3 (by norm_num) (by decide) (seed (d:=9088) (p:=36353) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem45569 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 22784 = 11392) : 45569∈S :=
  force 45569 3 (by norm_num) (by decide) (seed (d:=11392) (p:=45569) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem51713 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 25856 = 12928) : 51713∈S :=
  force 51713 3 (by norm_num) (by decide) (seed (d:=12928) (p:=51713) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem58369 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 14592 = 7296) : 58369∈S :=
  force 58369 5 (by norm_num) (by decide) (seed (d:=7296) (p:=58369) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem70657 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 5888 = 2944) : 70657∈S :=
  force 70657 7 (by norm_num) (by decide) (seed (d:=2944) (p:=70657) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem76289 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 38144 = 19072) : 76289∈S :=
  force 76289 3 (by norm_num) (by decide) (seed (d:=19072) (p:=76289) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem118273 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 59136 = 29568) : 118273∈S :=
  force 118273 13 (by norm_num) (by decide) (seed (d:=29568) (p:=118273) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem125441 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 12544 = 6272) : 125441∈S :=
  force 125441 3 (by norm_num) (by decide) (seed (d:=6272) (p:=125441) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem133633 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 66816 = 33408) : 133633∈S :=
  force 133633 109 (by norm_num) (by decide) (seed (d:=33408) (p:=133633) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem136193 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 4864 = 2432) : 136193∈S :=
  force 136193 3 (by norm_num) (by decide) (seed (d:=2432) (p:=136193) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem138241 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 34560 = 17280) : 138241∈S :=
  force 138241 13 (by norm_num) (by decide) (seed (d:=17280) (p:=138241) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem161281 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 8960 = 4480) : 161281∈S :=
  force 161281 11 (by norm_num) (by decide) (seed (d:=4480) (p:=161281) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem170497 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 85248 = 42624) : 170497∈S :=
  force 170497 163 (by norm_num) (by decide) (seed (d:=42624) (p:=170497) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem211457 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 15104 = 7552) : 211457∈S :=
  force 211457 3 (by norm_num) (by decide) (seed (d:=7552) (p:=211457) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem211969 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 52992 = 26496) : 211969∈S :=
  force 211969 5 (by norm_num) (by decide) (seed (d:=26496) (p:=211969) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem219649 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 36608 = 18304) : 219649∈S :=
  force 219649 5 (by norm_num) (by decide) (seed (d:=18304) (p:=219649) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem235009 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 39168 = 19584) : 235009∈S :=
  force 235009 5 (by norm_num) (by decide) (seed (d:=19584) (p:=235009) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem254977 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 63744 = 31872) : 254977∈S :=
  force 254977 23 (by norm_num) (by decide) (seed (d:=31872) (p:=254977) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem284161 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 47360 = 23680) : 284161∈S :=
  force 284161 47 (by norm_num) (by decide) (seed (d:=23680) (p:=284161) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem320513 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 80128 = 40064) : 320513∈S :=
  force 320513 3 (by norm_num) (by decide) (seed (d:=40064) (p:=320513) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem324097 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 162048 = 81024) : 324097∈S :=
  force 324097 347 (by norm_num) (by decide) (seed (d:=81024) (p:=324097) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem340481 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 170240 = 85120) : 340481∈S :=
  force 340481 3 (by norm_num) (by decide) (seed (d:=85120) (p:=340481) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem355841 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 177920 = 88960) : 355841∈S :=
  force 355841 3 (by norm_num) (by decide) (seed (d:=88960) (p:=355841) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem383489 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 191744 = 95872) : 383489∈S :=
  force 383489 3 (by norm_num) (by decide) (seed (d:=95872) (p:=383489) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem385537 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 192768 = 96384) : 385537∈S :=
  force 385537 43 (by norm_num) (by decide) (seed (d:=96384) (p:=385537) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem403969 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 201984 = 100992) : 403969∈S :=
  force 403969 5 (by norm_num) (by decide) (seed (d:=100992) (p:=403969) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem419329 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 69888 = 34944) : 419329∈S :=
  force 419329 5 (by norm_num) (by decide) (seed (d:=34944) (p:=419329) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem424961 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 106240 = 53120) : 424961∈S :=
  force 424961 3 (by norm_num) (by decide) (seed (d:=53120) (p:=424961) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem444929 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 2816 = 1408) : 444929∈S :=
  force 444929 3 (by norm_num) (by decide) (seed (d:=1408) (p:=444929) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem471553 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 78592 = 39296) : 471553∈S :=
  force 471553 137 (by norm_num) (by decide) (seed (d:=39296) (p:=471553) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem509441 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 254720 = 127360) : 509441∈S :=
  force 509441 3 (by norm_num) (by decide) (seed (d:=127360) (p:=509441) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem524801 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 262400 = 131200) : 524801∈S :=
  force 524801 3 (by norm_num) (by decide) (seed (d:=131200) (p:=524801) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem534529 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 22272 = 11136) : 534529∈S :=
  force 534529 5 (by norm_num) (by decide) (seed (d:=11136) (p:=534529) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem573953 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 286976 = 143488) : 573953∈S :=
  force 573953 3 (by norm_num) (by decide) (seed (d:=143488) (p:=573953) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem576001 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 96000 = 48000) : 576001∈S :=
  force 576001 7 (by norm_num) (by decide) (seed (d:=48000) (p:=576001) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem617473 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 154368 = 77184) : 617473∈S :=
  force 617473 11 (by norm_num) (by decide) (seed (d:=77184) (p:=617473) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem632321 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 316160 = 158080) : 632321∈S :=
  force 632321 3 (by norm_num) (by decide) (seed (d:=158080) (p:=632321) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem685057 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 171264 = 85632) : 685057∈S :=
  force 685057 11 (by norm_num) (by decide) (seed (d:=85632) (p:=685057) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem686593 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 114432 = 57216) : 686593∈S :=
  force 686593 211 (by norm_num) (by decide) (seed (d:=57216) (p:=686593) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem695809 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 347904 = 173952) : 695809∈S :=
  force 695809 5 (by norm_num) (by decide) (seed (d:=173952) (p:=695809) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem703489 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 58624 = 29312) : 703489∈S :=
  force 703489 5 (by norm_num) (by decide) (seed (d:=29312) (p:=703489) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem715777 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 178944 = 89472) : 715777∈S :=
  force 715777 7 (by norm_num) (by decide) (seed (d:=89472) (p:=715777) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem732673 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 366336 = 183168) : 732673∈S :=
  force 732673 37 (by norm_num) (by decide) (seed (d:=183168) (p:=732673) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem760321 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 126720 = 63360) : 760321∈S :=
  force 760321 29 (by norm_num) (by decide) (seed (d:=63360) (p:=760321) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem783361 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 39168 = 19584) : 783361∈S :=
  force 783361 61 (by norm_num) (by decide) (seed (d:=19584) (p:=783361) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem785921 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 392960 = 196480) : 785921∈S :=
  force 785921 3 (by norm_num) (by decide) (seed (d:=196480) (p:=785921) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem817153 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 102144 = 51072) : 817153∈S :=
  force 817153 13 (by norm_num) (by decide) (seed (d:=51072) (p:=817153) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem898561 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 449280 = 224640) : 898561∈S :=
  force 898561 7 (by norm_num) (by decide) (seed (d:=224640) (p:=898561) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem921601 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 11520 = 5760) : 921601∈S :=
  force 921601 11 (by norm_num) (by decide) (seed (d:=5760) (p:=921601) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem964609 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 120576 = 60288) : 964609∈S :=
  force 964609 5 (by norm_num) (by decide) (seed (d:=60288) (p:=964609) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma mem986113 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (h : a % 246528 = 123264) : 986113∈S :=
  force 986113 239 (by norm_num) (by decide) (seed (d:=123264) (p:=986113) h (by reduce_mod_char))
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

lemma bad105 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 26880 = 13440) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 26880), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,10753,17921,161281} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 26880), h])
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 26880), h])
    · exact mem17921 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 8960 ∣ 26880), h])
    · exact mem161281 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 8960 ∣ 26880), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 6 ≤ S.card := by
    have he : ({7681,10753,17921,161281} : Finset ℕ).card = 4 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad665 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 170240 = 85120) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 170240), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,17921,161281,19457,136193,340481} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 170240), h])
    · exact mem17921 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 8960 ∣ 170240), h])
    · exact mem161281 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 8960 ∣ 170240), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 170240), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 170240), h])
    · exact mem340481 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 170240 ∣ 170240), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({10753,17921,161281,19457,136193,340481} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad765 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 195840 = 97920) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 195840), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,26113,235009,783361,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 195840), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 195840), h])
    · exact mem26113 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 13056 ∣ 195840), h])
    · exact mem235009 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 39168 ∣ 195840), h])
    · exact mem783361 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 39168 ∣ 195840), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 195840), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({7681,18433,26113,235009,783361,921601} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad855 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 218880 = 109440) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 218880), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,19457,136193,58369,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 218880), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 218880), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 218880), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 218880), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 218880), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 218880), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({7681,18433,19457,136193,58369,921601} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad1035 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 264960 = 132480) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 264960), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,70657,211969,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 264960), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 264960), h])
    · exact mem70657 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 5888 ∣ 264960), h])
    · exact mem211969 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 52992 ∣ 264960), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 264960), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,70657,211969,921601} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad1071 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 274176 = 137088) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 274176), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,18433,26113,32257,235009,783361} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 274176), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 274176), h])
    · exact mem26113 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 13056 ∣ 274176), h])
    · exact mem32257 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 16128 ∣ 274176), h])
    · exact mem235009 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 39168 ∣ 274176), h])
    · exact mem783361 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 39168 ∣ 274176), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({10753,18433,26113,32257,235009,783361} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad1197 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 306432 = 153216) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 306432), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,18433,19457,136193,32257,58369,817153} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 306432), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 306432), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 306432), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 306432), h])
    · exact mem32257 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 16128 ∣ 306432), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 306432), h])
    · exact mem817153 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 102144 ∣ 306432), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 9 ≤ S.card := by
    have he : ({10753,18433,19457,136193,32257,58369,817153} : Finset ℕ).card = 7 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad1305 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 334080 = 167040) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 334080), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,133633,534529,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 334080), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 334080), h])
    · exact mem133633 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 66816 ∣ 334080), h])
    · exact mem534529 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 22272 ∣ 334080), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 334080), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,133633,534529,921601} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad1449 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 370944 = 185472) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 370944), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,18433,32257,70657,211969} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 370944), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 370944), h])
    · exact mem32257 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 16128 ∣ 370944), h])
    · exact mem70657 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 5888 ∣ 370944), h])
    · exact mem211969 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 52992 ∣ 370944), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({10753,18433,32257,70657,211969} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad1485 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 380160 = 190080) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 380160), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,138241,444929,760321,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 380160), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 380160), h])
    · exact mem138241 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 34560 ∣ 380160), h])
    · exact mem444929 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2816 ∣ 380160), h])
    · exact mem760321 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 126720 ∣ 380160), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 380160), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({7681,18433,138241,444929,760321,921601} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad1665 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 426240 = 213120) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 426240), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,170497,284161,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 426240), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 426240), h])
    · exact mem170497 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 85248 ∣ 426240), h])
    · exact mem284161 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 47360 ∣ 426240), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 426240), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,170497,284161,921601} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad1755 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 449280 = 224640) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 449280), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,138241,898561,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 449280), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 449280), h])
    · exact mem138241 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 34560 ∣ 449280), h])
    · exact mem898561 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 449280 ∣ 449280), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 449280), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,138241,898561,921601} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad2793 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 715008 = 357504) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 715008), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,19457,136193,58369,125441,817153} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 715008), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 715008), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 715008), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 715008), h])
    · exact mem125441 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 12544 ∣ 715008), h])
    · exact mem817153 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 102144 ∣ 715008), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({10753,19457,136193,58369,125441,817153} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad2907 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 744192 = 372096) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 744192), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({18433,19457,136193,26113,58369,235009,783361} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 744192), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 744192), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 744192), h])
    · exact mem26113 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 13056 ∣ 744192), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 744192), h])
    · exact mem235009 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 39168 ∣ 744192), h])
    · exact mem783361 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 39168 ∣ 744192), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 9 ≤ S.card := by
    have he : ({18433,19457,136193,26113,58369,235009,783361} : Finset ℕ).card = 7 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad3135 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 802560 = 401280) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 802560), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,19457,136193,58369,444929} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 802560), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 802560), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 802560), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 802560), h])
    · exact mem444929 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2816 ∣ 802560), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,19457,136193,58369,444929} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad3195 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 817920 = 408960) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 817920), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,36353,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 817920), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 817920), h])
    · exact mem36353 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 18176 ∣ 817920), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 817920), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 6 ≤ S.card := by
    have he : ({7681,18433,36353,921601} : Finset ℕ).card = 4 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad3375 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 864000 = 432000) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 864000), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,138241,576001,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 864000), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 864000), h])
    · exact mem138241 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 34560 ∣ 864000), h])
    · exact mem576001 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 96000 ∣ 864000), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 864000), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,138241,576001,921601} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad3705 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 948480 = 474240) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 948480), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,19457,136193,58369,632321} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 948480), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 948480), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 948480), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 948480), h])
    · exact mem632321 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 316160 ∣ 948480), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,19457,136193,58369,632321} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad3735 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 956160 = 478080) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 956160), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,254977,424961,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 956160), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 956160), h])
    · exact mem254977 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 63744 ∣ 956160), h])
    · exact mem424961 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 106240 ∣ 956160), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 956160), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,254977,424961,921601} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad4389 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 1123584 = 561792) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 1123584), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,19457,136193,58369,118273,444929,817153} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 1123584), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 1123584), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 1123584), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 1123584), h])
    · exact mem118273 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 59136 ∣ 1123584), h])
    · exact mem444929 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2816 ∣ 1123584), h])
    · exact mem817153 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 102144 ∣ 1123584), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 9 ≤ S.card := by
    have he : ({10753,19457,136193,58369,118273,444929,817153} : Finset ℕ).card = 7 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad4845 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 1240320 = 620160) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 1240320), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,19457,136193,26113,58369} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 1240320), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 1240320), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 1240320), h])
    · exact mem26113 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 13056 ∣ 1240320), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 1240320), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,19457,136193,26113,58369} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad4851 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 1241856 = 620928) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 1241856), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,18433,32257,118273,125441,444929} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 1241856), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 1241856), h])
    · exact mem32257 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 16128 ∣ 1241856), h])
    · exact mem118273 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 59136 ∣ 1241856), h])
    · exact mem125441 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 12544 ∣ 1241856), h])
    · exact mem444929 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2816 ∣ 1241856), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({10753,18433,32257,118273,125441,444929} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad6435 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 1647360 = 823680) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 1647360), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,219649,444929,760321,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 1647360), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 1647360), h])
    · exact mem219649 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 36608 ∣ 1647360), h])
    · exact mem444929 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2816 ∣ 1647360), h])
    · exact mem760321 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 126720 ∣ 1647360), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 1647360), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({7681,18433,219649,444929,760321,921601} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad6555 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 1678080 = 839040) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 1678080), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,19457,136193,58369,70657} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 1678080), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 1678080), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 1678080), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 1678080), h])
    · exact mem70657 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 5888 ∣ 1678080), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,19457,136193,58369,70657} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad6705 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 1716480 = 858240) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 1716480), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,76289,686593,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 1716480), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 1716480), h])
    · exact mem76289 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 38144 ∣ 1716480), h])
    · exact mem686593 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 114432 ∣ 1716480), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 1716480), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,76289,686593,921601} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad6783 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 1736448 = 868224) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 1736448), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,19457,136193,26113,58369,817153} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 1736448), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 1736448), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 1736448), h])
    · exact mem26113 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 13056 ∣ 1736448), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 1736448), h])
    · exact mem817153 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 102144 ∣ 1736448), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({10753,19457,136193,26113,58369,817153} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad7125 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 1824000 = 912000) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 1824000), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,19457,136193,58369,576001} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 1824000), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 1824000), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 1824000), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 1824000), h])
    · exact mem576001 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 96000 ∣ 1824000), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,19457,136193,58369,576001} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad7155 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 1831680 = 915840) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 1831680), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,138241,732673,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 1831680), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 1831680), h])
    · exact mem138241 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 34560 ∣ 1831680), h])
    · exact mem732673 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 366336 ∣ 1831680), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 1831680), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,138241,732673,921601} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad7965 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 2039040 = 1019520) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 2039040), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,138241,211457,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 2039040), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 2039040), h])
    · exact mem138241 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 34560 ∣ 2039040), h])
    · exact mem211457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 15104 ∣ 2039040), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 2039040), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,138241,211457,921601} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad8265 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 2115840 = 1057920) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 2115840), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,19457,136193,58369,534529} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 2115840), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 2115840), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 2115840), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 2115840), h])
    · exact mem534529 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 22272 ∣ 2115840), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,19457,136193,58369,534529} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad9009 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 2306304 = 1153152) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 2306304), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,18433,32257,118273,219649,419329,444929} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 2306304), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 2306304), h])
    · exact mem32257 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 16128 ∣ 2306304), h])
    · exact mem118273 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 59136 ∣ 2306304), h])
    · exact mem219649 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 36608 ∣ 2306304), h])
    · exact mem419329 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 69888 ∣ 2306304), h])
    · exact mem444929 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2816 ∣ 2306304), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 9 ≤ S.card := by
    have he : ({10753,18433,32257,118273,219649,419329,444929} : Finset ℕ).card = 7 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad9045 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 2315520 = 1157760) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 2315520), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,138241,617473,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 2315520), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 2315520), h])
    · exact mem138241 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 34560 ∣ 2315520), h])
    · exact mem617473 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 154368 ∣ 2315520), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 2315520), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,138241,617473,921601} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad9177 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 2349312 = 1174656) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 2349312), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,19457,136193,58369,70657,817153} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 2349312), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 2349312), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 2349312), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 2349312), h])
    · exact mem70657 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 5888 ∣ 2349312), h])
    · exact mem817153 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 102144 ∣ 2349312), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({10753,19457,136193,58369,70657,817153} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad9387 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 2403072 = 1201536) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 2403072), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,18433,32257,76289,686593} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 2403072), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 2403072), h])
    · exact mem32257 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 16128 ∣ 2403072), h])
    · exact mem76289 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 38144 ∣ 2403072), h])
    · exact mem686593 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 114432 ∣ 2403072), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({10753,18433,32257,76289,686593} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad10545 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 2699520 = 1349760) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 2699520), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,19457,136193,58369,284161} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 2699520), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 2699520), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 2699520), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 2699520), h])
    · exact mem284161 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 47360 ∣ 2699520), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,19457,136193,58369,284161} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad12015 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 3075840 = 1537920) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 3075840), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,45569,138241,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 3075840), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 3075840), h])
    · exact mem45569 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 22784 ∣ 3075840), h])
    · exact mem138241 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 34560 ∣ 3075840), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 3075840), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,45569,138241,921601} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad12375 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 3168000 = 1584000) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 3168000), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,444929,576001,760321,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 3168000), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 3168000), h])
    · exact mem444929 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2816 ∣ 3168000), h])
    · exact mem576001 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 96000 ∣ 3168000), h])
    · exact mem760321 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 126720 ∣ 3168000), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 3168000), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({7681,18433,444929,576001,760321,921601} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad12789 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 3273984 = 1636992) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 3273984), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,18433,32257,125441,133633,534529} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 3273984), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 3273984), h])
    · exact mem32257 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 16128 ∣ 3273984), h])
    · exact mem125441 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 12544 ∣ 3273984), h])
    · exact mem133633 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 66816 ∣ 3273984), h])
    · exact mem534529 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 22272 ∣ 3273984), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({10753,18433,32257,125441,133633,534529} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad13635 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 3490560 = 1745280) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 3490560), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,51713,138241,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 3490560), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 3490560), h])
    · exact mem51713 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 25856 ∣ 3490560), h])
    · exact mem138241 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 34560 ∣ 3490560), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 3490560), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,51713,138241,921601} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad14445 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 3697920 = 1848960) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 3697920), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,138241,921601,986113} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 3697920), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 3697920), h])
    · exact mem138241 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 34560 ∣ 3697920), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 3697920), h])
    · exact mem986113 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 246528 ∣ 3697920), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,138241,921601,986113} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad16317 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 4177152 = 2088576) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 4177152), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,18433,32257,125441,170497} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 4177152), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 4177152), h])
    · exact mem32257 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 16128 ∣ 4177152), h])
    · exact mem125441 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 12544 ∣ 4177152), h])
    · exact mem170497 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 85248 ∣ 4177152), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({10753,18433,32257,125441,170497} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad16815 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 4304640 = 2152320) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 4304640), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,19457,136193,58369,211457,573953} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 4304640), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 4304640), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 4304640), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 4304640), h])
    · exact mem211457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 15104 ∣ 4304640), h])
    · exact mem573953 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 286976 ∣ 4304640), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({7681,19457,136193,58369,211457,573953} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad18765 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 4803840 = 2401920) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 4803840), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,138241,355841,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 4803840), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 4803840), h])
    · exact mem138241 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 34560 ∣ 4803840), h])
    · exact mem355841 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 177920 ∣ 4803840), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 4803840), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,138241,355841,921601} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad20097 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 5144832 = 2572416) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 5144832), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,18433,32257,118273,133633,444929,534529} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 5144832), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 5144832), h])
    · exact mem32257 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 16128 ∣ 5144832), h])
    · exact mem118273 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 59136 ∣ 5144832), h])
    · exact mem133633 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 66816 ∣ 5144832), h])
    · exact mem444929 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2816 ∣ 5144832), h])
    · exact mem534529 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 22272 ∣ 5144832), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 9 ≤ S.card := by
    have he : ({10753,18433,32257,118273,133633,444929,534529} : Finset ℕ).card = 7 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad20235 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 5180160 = 2590080) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 5180160), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,19457,136193,36353,58369} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 5180160), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 5180160), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 5180160), h])
    · exact mem36353 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 18176 ∣ 5180160), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 5180160), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,19457,136193,36353,58369} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad20385 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 5218560 = 2609280) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 5218560), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,138241,695809,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 5218560), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 5218560), h])
    · exact mem138241 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 34560 ∣ 5218560), h])
    · exact mem695809 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 347904 ∣ 5218560), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 5218560), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,138241,695809,921601} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad21195 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 5425920 = 2712960) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 5425920), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,138241,921601,964609} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 5425920), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 5425920), h])
    · exact mem138241 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 34560 ∣ 5425920), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 5425920), h])
    · exact mem964609 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 120576 ∣ 5425920), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,138241,921601,964609} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad23541 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 6026496 = 3013248) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 6026496), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,19457,136193,58369,211457,573953,817153} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 6026496), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 6026496), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 6026496), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 6026496), h])
    · exact mem211457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 15104 ∣ 6026496), h])
    · exact mem573953 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 286976 ∣ 6026496), h])
    · exact mem817153 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 102144 ∣ 6026496), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 9 ≤ S.card := by
    have he : ({10753,19457,136193,58369,211457,573953,817153} : Finset ℕ).card = 7 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad23655 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 6055680 = 3027840) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 6055680), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,19457,136193,58369,254977,424961} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 6055680), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 6055680), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 6055680), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 6055680), h])
    · exact mem254977 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 63744 ∣ 6055680), h])
    · exact mem424961 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 106240 ∣ 6055680), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({7681,19457,136193,58369,254977,424961} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad23751 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 6080256 = 3040128) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 6080256), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,18433,32257,133633,419329,534529} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 6080256), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 6080256), h])
    · exact mem32257 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 16128 ∣ 6080256), h])
    · exact mem133633 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 66816 ∣ 6080256), h])
    · exact mem419329 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 69888 ∣ 6080256), h])
    · exact mem534529 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 22272 ∣ 6080256), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({10753,18433,32257,133633,419329,534529} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad25365 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 6493440 = 3246720) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 6493440), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,19457,136193,45569,58369} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 6493440), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 6493440), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 6493440), h])
    · exact mem45569 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 22784 ∣ 6493440), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 6493440), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,19457,136193,45569,58369} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad25641 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 6564096 = 3282048) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 6564096), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,18433,32257,118273,170497,444929} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 6564096), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 6564096), h])
    · exact mem32257 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 16128 ∣ 6564096), h])
    · exact mem118273 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 59136 ∣ 6564096), h])
    · exact mem170497 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 85248 ∣ 6564096), h])
    · exact mem444929 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2816 ∣ 6564096), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({10753,18433,32257,118273,170497,444929} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad26019 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 6660864 = 3330432) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 6660864), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,18433,32257,125441,211457} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 6660864), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 6660864), h])
    · exact mem32257 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 16128 ∣ 6660864), h])
    · exact mem125441 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 12544 ∣ 6660864), h])
    · exact mem211457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 15104 ∣ 6660864), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({10753,18433,32257,125441,211457} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad26865 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 6877440 = 3438720) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 6877440), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,138241,509441,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 6877440), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 6877440), h])
    · exact mem138241 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 34560 ∣ 6877440), h])
    · exact mem509441 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 254720 ∣ 6877440), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 6877440), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,138241,509441,921601} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad27675 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 7084800 = 3542400) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 7084800), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,138241,524801,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 7084800), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 7084800), h])
    · exact mem138241 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 34560 ∣ 7084800), h])
    · exact mem524801 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 262400 ∣ 7084800), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 7084800), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,138241,524801,921601} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad28329 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 7252224 = 3626112) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 7252224), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,19457,136193,36353,58369,817153} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 7252224), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 7252224), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 7252224), h])
    · exact mem36353 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 18176 ∣ 7252224), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 7252224), h])
    · exact mem817153 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 102144 ∣ 7252224), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({10753,19457,136193,36353,58369,817153} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad28485 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 7292160 = 3646080) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 7292160), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,138241,324097,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 7292160), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 7292160), h])
    · exact mem138241 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 34560 ∣ 7292160), h])
    · exact mem324097 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 162048 ∣ 7292160), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 7292160), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,138241,324097,921601} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad28785 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 7368960 = 3684480) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 7368960), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,19457,136193,51713,58369} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 7368960), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 7368960), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 7368960), h])
    · exact mem51713 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 25856 ∣ 7368960), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 7368960), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,19457,136193,51713,58369} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad29205 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 7476480 = 3738240) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 7476480), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,211457,444929,760321,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 7476480), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 7476480), h])
    · exact mem211457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 15104 ∣ 7476480), h])
    · exact mem444929 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2816 ∣ 7476480), h])
    · exact mem760321 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 126720 ∣ 7476480), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 7476480), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({7681,18433,211457,444929,760321,921601} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad30105 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 7706880 = 3853440) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 7706880), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,138241,685057,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 7706880), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 7706880), h])
    · exact mem138241 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 34560 ∣ 7706880), h])
    · exact mem685057 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 171264 ∣ 7706880), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 7706880), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,138241,685057,921601} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad30915 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 7914240 = 3957120) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 7914240), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,138241,703489,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 7914240), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 7914240), h])
    · exact mem138241 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 34560 ∣ 7914240), h])
    · exact mem703489 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 58624 ∣ 7914240), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 7914240), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,138241,703489,921601} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad31311 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 8015616 = 4007808) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 8015616), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,18433,32257,36353,125441} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 8015616), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 8015616), h])
    · exact mem32257 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 16128 ∣ 8015616), h])
    · exact mem36353 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 18176 ∣ 8015616), h])
    · exact mem125441 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 12544 ∣ 8015616), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({10753,18433,32257,36353,125441} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad31455 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 8052480 = 4026240) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 8052480), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,138241,715777,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 8052480), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 8052480), h])
    · exact mem138241 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 34560 ∣ 8052480), h])
    · exact mem715777 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 178944 ∣ 8052480), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 8052480), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,138241,715777,921601} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad33117 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 8477952 = 4238976) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 8477952), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,19457,136193,58369,254977,817153} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 8477952), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 8477952), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 8477952), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 8477952), h])
    · exact mem254977 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 63744 ∣ 8477952), h])
    · exact mem817153 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 102144 ∣ 8477952), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({10753,19457,136193,58369,254977,817153} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad33165 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 8490240 = 4245120) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 8490240), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,444929,617473,760321,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 8490240), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 8490240), h])
    · exact mem444929 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2816 ∣ 8490240), h])
    · exact mem617473 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 154368 ∣ 8490240), h])
    · exact mem760321 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 126720 ∣ 8490240), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 8490240), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({7681,18433,444929,617473,760321,921601} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad33885 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 8674560 = 4337280) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 8674560), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,138241,385537,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 8674560), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 8674560), h])
    · exact mem138241 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 34560 ∣ 8674560), h])
    · exact mem385537 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 192768 ∣ 8674560), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 8674560), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,138241,385537,921601} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad35505 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 9089280 = 4544640) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 9089280), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,138241,403969,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 9089280), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 9089280), h])
    · exact mem138241 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 34560 ∣ 9089280), h])
    · exact mem403969 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 201984 ∣ 9089280), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 9089280), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,138241,403969,921601} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad35511 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 9090816 = 4545408) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 9090816), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,19457,136193,45569,58369,817153} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 9090816), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 9090816), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 9090816), h])
    · exact mem45569 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 22784 ∣ 9090816), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 9090816), h])
    · exact mem817153 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 102144 ∣ 9090816), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({10753,19457,136193,45569,58369,817153} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad39249 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 10047744 = 5023872) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 10047744), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,18433,32257,45569,125441} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 10047744), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 10047744), h])
    · exact mem32257 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 16128 ∣ 10047744), h])
    · exact mem45569 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 22784 ∣ 10047744), h])
    · exact mem125441 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 12544 ∣ 10047744), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({10753,18433,32257,45569,125441} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad39615 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 10141440 = 5070720) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 10141440), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,19457,136193,58369,355841} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 10141440), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 10141440), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 10141440), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 10141440), h])
    · exact mem355841 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 177920 ∣ 10141440), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,19457,136193,58369,355841} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad40299 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 10316544 = 5158272) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 10316544), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,19457,136193,51713,58369,817153} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 10316544), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 10316544), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 10316544), h])
    · exact mem51713 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 25856 ∣ 10316544), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 10316544), h])
    · exact mem817153 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 102144 ∣ 10316544), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({10753,19457,136193,51713,58369,817153} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad40887 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 10467072 = 5233536) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 10467072), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,18433,32257,118273,211457,444929} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 10467072), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 10467072), h])
    · exact mem32257 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 16128 ∣ 10467072), h])
    · exact mem118273 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 59136 ∣ 10467072), h])
    · exact mem211457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 15104 ∣ 10467072), h])
    · exact mem444929 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2816 ∣ 10467072), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({10753,18433,32257,118273,211457,444929} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad41445 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 10609920 = 5304960) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 10609920), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,138241,471553,785921,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 10609920), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 10609920), h])
    · exact mem138241 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 34560 ∣ 10609920), h])
    · exact mem471553 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 78592 ∣ 10609920), h])
    · exact mem785921 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 392960 ∣ 10609920), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 10609920), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({7681,18433,138241,471553,785921,921601} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad42255 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 10817280 = 5408640) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 10817280), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,138241,320513,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 10817280), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 10817280), h])
    · exact mem138241 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 34560 ∣ 10817280), h])
    · exact mem320513 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 80128 ∣ 10817280), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 10817280), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,18433,138241,320513,921601} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad42465 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 10871040 = 5435520) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 10871040), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,19457,136193,58369,76289,686593} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 10871040), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 10871040), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 10871040), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 10871040), h])
    · exact mem76289 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 38144 ∣ 10871040), h])
    · exact mem686593 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 114432 ∣ 10871040), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({7681,19457,136193,58369,76289,686593} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad44055 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 11278080 = 5639040) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 11278080), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,18433,45569,444929,760321,921601} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 11278080), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 11278080), h])
    · exact mem45569 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 22784 ∣ 11278080), h])
    · exact mem444929 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2816 ∣ 11278080), h])
    · exact mem760321 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 126720 ∣ 11278080), h])
    · exact mem921601 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 11520 ∣ 11278080), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({7681,18433,45569,444929,760321,921601} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad44541 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 11402496 = 5701248) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 11402496), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,18433,32257,51713,125441} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 11402496), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 11402496), h])
    · exact mem32257 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 16128 ∣ 11402496), h])
    · exact mem51713 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 25856 ∣ 11402496), h])
    · exact mem125441 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 12544 ∣ 11402496), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({10753,18433,32257,51713,125441} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad44745 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 11454720 = 5727360) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 11454720), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({7681,19457,136193,58369,964609} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact mem7681 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 3840 ∣ 11454720), h])
    · exact mem19457 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 11454720), h])
    · exact mem136193 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 4864 ∣ 11454720), h])
    · exact mem58369 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 14592 ∣ 11454720), h])
    · exact mem964609 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 120576 ∣ 11454720), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 7 ≤ S.card := by
    have he : ({7681,19457,136193,58369,964609} : Finset ℕ).card = 5 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad46431 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 11886336 = 5943168) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 11886336), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,18433,32257,118273,444929,617473} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 11886336), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 11886336), h])
    · exact mem32257 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 16128 ∣ 11886336), h])
    · exact mem118273 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 59136 ∣ 11886336), h])
    · exact mem444929 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2816 ∣ 11886336), h])
    · exact mem617473 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 154368 ∣ 11886336), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({10753,18433,32257,118273,444929,617473} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma bad47187 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h : a % 12079872 = 6039936) : False := by
  have h7 : a%256=128 := by rw [← Nat.mod_mod_of_dvd a (by decide : 256 ∣ 12079872), h]
  obtain ⟨hf1,hf2⟩ := f7_forced force h7
  have hs : ({10753,18433,32257,125441,383489,986113} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact mem10753 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 1792 ∣ 12079872), h])
    · exact mem18433 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 2304 ∣ 12079872), h])
    · exact mem32257 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 16128 ∣ 12079872), h])
    · exact mem125441 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 12544 ∣ 12079872), h])
    · exact mem383489 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 191744 ∣ 12079872), h])
    · exact mem986113 force (by rw [← Nat.mod_mod_of_dvd a (by decide : 246528 ∣ 12079872), h])
  have hc := two_extra_card hs hf1 hf2 (by decide) (by decide) (by decide)
  have hcard : 8 ≤ S.card := by
    have he : ({10753,18433,32257,125441,383489,986113} : Finset ℕ).card = 6 := by decide
    rw [he] at hc
    exact hc
  have hh := adm_sub_card hs hcard hadm hprod
  norm_num [prod_insert,prod_singleton] at hh

lemma block0 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097) :
    ∀ t ∈ ({105,665,765,855,1035,1071,1197,1305,1449,1485,1665,1755,2793,2907,3135,3195,3375,3705,3735,4389} : Finset ℕ), a % (256*t) ≠ 128*t := by
  intro t ht h
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bad105 force hadm hprod h
  · exact bad665 force hadm hprod h
  · exact bad765 force hadm hprod h
  · exact bad855 force hadm hprod h
  · exact bad1035 force hadm hprod h
  · exact bad1071 force hadm hprod h
  · exact bad1197 force hadm hprod h
  · exact bad1305 force hadm hprod h
  · exact bad1449 force hadm hprod h
  · exact bad1485 force hadm hprod h
  · exact bad1665 force hadm hprod h
  · exact bad1755 force hadm hprod h
  · exact bad2793 force hadm hprod h
  · exact bad2907 force hadm hprod h
  · exact bad3135 force hadm hprod h
  · exact bad3195 force hadm hprod h
  · exact bad3375 force hadm hprod h
  · exact bad3705 force hadm hprod h
  · exact bad3735 force hadm hprod h
  · exact bad4389 force hadm hprod h

lemma block20 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097) :
    ∀ t ∈ ({4845,4851,6435,6555,6705,6783,7125,7155,7965,8265,9009,9045,9177,9387,10545,12015,12375,12789,13635,14445} : Finset ℕ), a % (256*t) ≠ 128*t := by
  intro t ht h
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bad4845 force hadm hprod h
  · exact bad4851 force hadm hprod h
  · exact bad6435 force hadm hprod h
  · exact bad6555 force hadm hprod h
  · exact bad6705 force hadm hprod h
  · exact bad6783 force hadm hprod h
  · exact bad7125 force hadm hprod h
  · exact bad7155 force hadm hprod h
  · exact bad7965 force hadm hprod h
  · exact bad8265 force hadm hprod h
  · exact bad9009 force hadm hprod h
  · exact bad9045 force hadm hprod h
  · exact bad9177 force hadm hprod h
  · exact bad9387 force hadm hprod h
  · exact bad10545 force hadm hprod h
  · exact bad12015 force hadm hprod h
  · exact bad12375 force hadm hprod h
  · exact bad12789 force hadm hprod h
  · exact bad13635 force hadm hprod h
  · exact bad14445 force hadm hprod h

lemma block40 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097) :
    ∀ t ∈ ({16317,16815,18765,20097,20235,20385,21195,23541,23655,23751,25365,25641,26019,26865,27675,28329,28485,28785,29205,30105} : Finset ℕ), a % (256*t) ≠ 128*t := by
  intro t ht h
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bad16317 force hadm hprod h
  · exact bad16815 force hadm hprod h
  · exact bad18765 force hadm hprod h
  · exact bad20097 force hadm hprod h
  · exact bad20235 force hadm hprod h
  · exact bad20385 force hadm hprod h
  · exact bad21195 force hadm hprod h
  · exact bad23541 force hadm hprod h
  · exact bad23655 force hadm hprod h
  · exact bad23751 force hadm hprod h
  · exact bad25365 force hadm hprod h
  · exact bad25641 force hadm hprod h
  · exact bad26019 force hadm hprod h
  · exact bad26865 force hadm hprod h
  · exact bad27675 force hadm hprod h
  · exact bad28329 force hadm hprod h
  · exact bad28485 force hadm hprod h
  · exact bad28785 force hadm hprod h
  · exact bad29205 force hadm hprod h
  · exact bad30105 force hadm hprod h

lemma block60 {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097) :
    ∀ t ∈ ({30915,31311,31455,33117,33165,33885,35505,35511,39249,39615,40299,40887,41445,42255,42465,44055,44541,44745,46431,47187} : Finset ℕ), a % (256*t) ≠ 128*t := by
  intro t ht h
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bad30915 force hadm hprod h
  · exact bad31311 force hadm hprod h
  · exact bad31455 force hadm hprod h
  · exact bad33117 force hadm hprod h
  · exact bad33165 force hadm hprod h
  · exact bad33885 force hadm hprod h
  · exact bad35505 force hadm hprod h
  · exact bad35511 force hadm hprod h
  · exact bad39249 force hadm hprod h
  · exact bad39615 force hadm hprod h
  · exact bad40299 force hadm hprod h
  · exact bad40887 force hadm hprod h
  · exact bad41445 force hadm hprod h
  · exact bad42255 force hadm hprod h
  · exact bad42465 force hadm hprod h
  · exact bad44055 force hadm hprod h
  · exact bad44541 force hadm hprod h
  · exact bad44745 force hadm hprod h
  · exact bad46431 force hadm hprod h
  · exact bad47187 force hadm hprod h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma all_bad {a : ℕ} {S : Finset ℕ} (force : ∀ p q : ℕ, p.Prime → 607<p → p∣2^a+1 →
      q.Prime → q≠2 → q<2100 → q≠31 → q≠223 → q≠607 → q∣p+1 → p∈S)
    (hadm : ∀ p∈S, S.card+3≤p)
    (hprod : ∏ p∈S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097) :
    ∀ t ∈ ({105,665,765,855,1035,1071,1197,1305,1449,1485,1665,1755,2793,2907,3135,3195,3375,3705,3735,4389,4845,4851,6435,6555,6705,6783,7125,7155,7965,8265,9009,9045,9177,9387,10545,12015,12375,12789,13635,14445,16317,16815,18765,20097,20235,20385,21195,23541,23655,23751,25365,25641,26019,26865,27675,28329,28485,28785,29205,30105,30915,31311,31455,33117,33165,33885,35505,35511,39249,39615,40299,40887,41445,42255,42465,44055,44541,44745,46431,47187} : Finset ℕ), a % (256*t) ≠ 128*t := by
  intro t ht h
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact block0 force hadm hprod 105 (by decide) h
  · exact block0 force hadm hprod 665 (by decide) h
  · exact block0 force hadm hprod 765 (by decide) h
  · exact block0 force hadm hprod 855 (by decide) h
  · exact block0 force hadm hprod 1035 (by decide) h
  · exact block0 force hadm hprod 1071 (by decide) h
  · exact block0 force hadm hprod 1197 (by decide) h
  · exact block0 force hadm hprod 1305 (by decide) h
  · exact block0 force hadm hprod 1449 (by decide) h
  · exact block0 force hadm hprod 1485 (by decide) h
  · exact block0 force hadm hprod 1665 (by decide) h
  · exact block0 force hadm hprod 1755 (by decide) h
  · exact block0 force hadm hprod 2793 (by decide) h
  · exact block0 force hadm hprod 2907 (by decide) h
  · exact block0 force hadm hprod 3135 (by decide) h
  · exact block0 force hadm hprod 3195 (by decide) h
  · exact block0 force hadm hprod 3375 (by decide) h
  · exact block0 force hadm hprod 3705 (by decide) h
  · exact block0 force hadm hprod 3735 (by decide) h
  · exact block0 force hadm hprod 4389 (by decide) h
  · exact block20 force hadm hprod 4845 (by decide) h
  · exact block20 force hadm hprod 4851 (by decide) h
  · exact block20 force hadm hprod 6435 (by decide) h
  · exact block20 force hadm hprod 6555 (by decide) h
  · exact block20 force hadm hprod 6705 (by decide) h
  · exact block20 force hadm hprod 6783 (by decide) h
  · exact block20 force hadm hprod 7125 (by decide) h
  · exact block20 force hadm hprod 7155 (by decide) h
  · exact block20 force hadm hprod 7965 (by decide) h
  · exact block20 force hadm hprod 8265 (by decide) h
  · exact block20 force hadm hprod 9009 (by decide) h
  · exact block20 force hadm hprod 9045 (by decide) h
  · exact block20 force hadm hprod 9177 (by decide) h
  · exact block20 force hadm hprod 9387 (by decide) h
  · exact block20 force hadm hprod 10545 (by decide) h
  · exact block20 force hadm hprod 12015 (by decide) h
  · exact block20 force hadm hprod 12375 (by decide) h
  · exact block20 force hadm hprod 12789 (by decide) h
  · exact block20 force hadm hprod 13635 (by decide) h
  · exact block20 force hadm hprod 14445 (by decide) h
  · exact block40 force hadm hprod 16317 (by decide) h
  · exact block40 force hadm hprod 16815 (by decide) h
  · exact block40 force hadm hprod 18765 (by decide) h
  · exact block40 force hadm hprod 20097 (by decide) h
  · exact block40 force hadm hprod 20235 (by decide) h
  · exact block40 force hadm hprod 20385 (by decide) h
  · exact block40 force hadm hprod 21195 (by decide) h
  · exact block40 force hadm hprod 23541 (by decide) h
  · exact block40 force hadm hprod 23655 (by decide) h
  · exact block40 force hadm hprod 23751 (by decide) h
  · exact block40 force hadm hprod 25365 (by decide) h
  · exact block40 force hadm hprod 25641 (by decide) h
  · exact block40 force hadm hprod 26019 (by decide) h
  · exact block40 force hadm hprod 26865 (by decide) h
  · exact block40 force hadm hprod 27675 (by decide) h
  · exact block40 force hadm hprod 28329 (by decide) h
  · exact block40 force hadm hprod 28485 (by decide) h
  · exact block40 force hadm hprod 28785 (by decide) h
  · exact block40 force hadm hprod 29205 (by decide) h
  · exact block40 force hadm hprod 30105 (by decide) h
  · exact block60 force hadm hprod 30915 (by decide) h
  · exact block60 force hadm hprod 31311 (by decide) h
  · exact block60 force hadm hprod 31455 (by decide) h
  · exact block60 force hadm hprod 33117 (by decide) h
  · exact block60 force hadm hprod 33165 (by decide) h
  · exact block60 force hadm hprod 33885 (by decide) h
  · exact block60 force hadm hprod 35505 (by decide) h
  · exact block60 force hadm hprod 35511 (by decide) h
  · exact block60 force hadm hprod 39249 (by decide) h
  · exact block60 force hadm hprod 39615 (by decide) h
  · exact block60 force hadm hprod 40299 (by decide) h
  · exact block60 force hadm hprod 40887 (by decide) h
  · exact block60 force hadm hprod 41445 (by decide) h
  · exact block60 force hadm hprod 42255 (by decide) h
  · exact block60 force hadm hprod 42465 (by decide) h
  · exact block60 force hadm hprod 44055 (by decide) h
  · exact block60 force hadm hprod 44541 (by decide) h
  · exact block60 force hadm hprod 44745 (by decide) h
  · exact block60 force hadm hprod 46431 (by decide) h
  · exact block60 force hadm hprod 47187 (by decide) h

end OMA.HighSevenSieve

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1
open Finset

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
    a % 256 = 128 →
    (∀ t ∈ ({105,665,765,855,1035,1071,1197,1305,1449,1485,1665,1755,2793,2907,3135,3195,3375,3705,3735,4389,4845,4851,6435,6555,6705,6783,7125,7155,7965,8265,9009,9045,9177,9387,10545,12015,12375,12789,13635,14445,16317,16815,18765,20097,20235,20385,21195,23541,23655,23751,25365,25641,26019,26865,27675,28329,28485,28785,29205,30105,30915,31311,31455,33117,33165,33885,35505,35511,39249,39615,40299,40887,41445,42255,42465,44055,44541,44745,46431,47187} : Finset ℕ), a % (256*t) ≠ 128*t) →
    (∀ T : Finset ℕ, (∀ p∈T, p.Prime ∧ 607<p ∧ p<1100221 ∧ p∣2^a+1 ∧ ∃ q, q.Prime ∧ q≠2 ∧ q<2100 ∧ q≠31 ∧ q≠223 ∧ q≠607 ∧ q∣p+1) → (∏ p∈T, (((p:ℚ)+1)/((p:ℚ)-2-(T.card+2 : ℕ)))) ≤ 2101/2097) → a ≤ A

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
    128 ∣ a → 3 ≤ S.card → (a % 4096 = 2048 → 4 ≤ S.card) → (a % 8192 = 4096 → 6 ≤ S.card) → 256 ∣ a →
    (∀ T : Finset ℕ, (∀ p∈T, p.Prime ∧ 607<p ∧ p∣2^a+1 ∧ ∃ q, q.Prime ∧ q≠2 ∧ q<2100 ∧ q≠31 ∧ q≠223 ∧ q≠607 ∧ q∣p+1) → (∏ p∈T, (((p:ℚ)+1)/((p:ℚ)-2-T.card))) ≤ 2101/2097) → a ≤ A

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n S
  dsimp only
  intro hn hsq hS hadm hprod h3 h5 h7 h19 h31 h223 h607 hsmall hres ha ht h128 hc h11 h12
  have hf := OMA.HighSevenSieve.force_all hn hS hadm hprod h5 h19 h223 h607 hsmall (by omega)
  have base : ∀ T : Finset ℕ, (∀ p∈T, p.Prime ∧ 607<p ∧ p∣2^(padicValNat 2 n)+1 ∧ ∃ q, q.Prime ∧ q≠2 ∧ q<2100 ∧ q≠31 ∧ q≠223 ∧ q≠607 ∧ q∣p+1) → T ⊆ S := by
    intro T hT p hp
    obtain ⟨hpP,hp607,hpd,q,hq,hq2,hqhi,hq31,hq223,hq607,hqd⟩ := hT p hp
    exact hf p q hpP hp607 hpd hq hq2 hqhi hq31 hq223 hq607 hqd
  have gen2 : ∀ T : Finset ℕ, (∀ p∈T, p.Prime ∧ 607<p ∧ p∣2^(padicValNat 2 n)+1 ∧ ∃ q, q.Prime ∧ q≠2 ∧ q<2100 ∧ q≠31 ∧ q≠223 ∧ q≠607 ∧ q∣p+1) → (∏ p∈T, (((p:ℚ)+1)/((p:ℚ)-2-T.card))) ≤ 2101/2097 := by
    intro T hT
    exact OMA.HighSevenSieve.adm_sub (base T hT) (fun p hp => (hadm p hp).2) hprod
  by_cases h256 : 256 ∣ padicValNat 2 n
  · exact (hB n S hn hsq hS hadm hprod h3 h5 h7 h19 h31 h223 h607 hsmall hres ha ht h128 hc h11 h12 h256 gen2).trans (le_max_right _ _)
  · have h7mod : padicValNat 2 n % 256 = 128 := by omega
    have hs := OMA.HighSevenSieve.all_bad hf (fun p hp => (hadm p hp).2) hprod
    have gen1 : ∀ T : Finset ℕ, (∀ p∈T, p.Prime ∧ 607<p ∧ p<1100221 ∧ p∣2^(padicValNat 2 n)+1 ∧ ∃ q, q.Prime ∧ q≠2 ∧ q<2100 ∧ q≠31 ∧ q≠223 ∧ q≠607 ∧ q∣p+1) → (∏ p∈T, (((p:ℚ)+1)/((p:ℚ)-2-(T.card+2 : ℕ)))) ≤ 2101/2097 := by
      intro T hT
      have hsub : T ⊆ S := base T (fun p hp => by
        obtain ⟨hpP,hp607,_,hpd,hq⟩ := hT p hp
        exact ⟨hpP,hp607,hpd,hq⟩)
      obtain ⟨hf1,hf2⟩ := OMA.HighSevenSieve.f7_forced hf h7mod
      have hc := OMA.HighSevenSieve.two_extra_card hsub hf1 hf2 (by decide)
        (fun hp => by have := (hT _ hp).2.2.1; omega)
        (fun hp => by have := (hT _ hp).2.2.1; omega)
      exact OMA.HighSevenSieve.adm_sub_card hsub hc (fun p hp => (hadm p hp).2) hprod
    exact (hA n S hn hsq hS hadm hprod h3 h5 h7 h19 h31 h223 h607 hsmall hres ha ht h128 hc h11 h12 h7mod hs gen1).trans (le_max_left _ _)
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R2_H2_R1
