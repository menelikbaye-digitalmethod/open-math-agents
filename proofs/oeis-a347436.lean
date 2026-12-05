import OMAStatements.S_oeis_a347436

-- Problem: oeis-a347436
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a347436.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.NumberTheory.Bertrand

namespace A347436
open Finset OMA.S_oeis_a347436

def splits (k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Icc 0 k ×ˢ Icc 0 k ×ˢ Icc 0 k).filter fun t =>
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
    t.1 + t.2.1 + t.2.2 = k)

theorem mem_splits (k p q r : ℕ) : (p,q,r) ∈ splits k ↔
    p ≤ q ∧ q ≤ r ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ p+q+r=k := by
  simp only [splits, mem_filter, mem_product, mem_Icc, Nat.zero_le, true_and]
  constructor
  · exact And.right
  · intro H
    exact ⟨⟨by omega, by omega, by omega⟩, H⟩

theorem countDiff (a b : ℕ) (hab : a ≤ b) :
    (Nat.primeCounting b : ℤ) - Nat.primeCounting a =
    ((Ioc a b).filter Nat.Prime).card := by
  have he : (Ioc a b).filter Nat.Prime = b.primesLE \ a.primesLE := by
    ext r
    simp only [mem_filter, mem_Ioc, mem_sdiff, Nat.mem_primesLE]
    by_cases hp : r.Prime <;> simp [hp] <;> omega
  rw [he, card_sdiff_of_subset (Nat.primesLE_mono hab)]
  simp only [Nat.primesLE_card_eq_primeCounting]
  have := Nat.monotone_primeCounting hab
  omega

theorem windowToSplits (g : Goldbach) (k : ℕ) (hk : Odd k) :
    ((Ioc ((k-1)/2) (k-4)).filter Nat.Prime).card ≤ r3 k := by
  change _ ≤ (splits k).card
  refine (card_le_card (t := (splits k).image (fun t => t.2.2)) ?_).trans card_image_le
  intro r hr
  obtain ⟨hr',hrp⟩ := mem_filter.mp hr
  obtain ⟨hrlo,hrhi⟩ := mem_Ioc.mp hr'
  have hr2 := hrp.two_le
  obtain ⟨j,hj⟩ := hk
  have hodd := hrp.odd_of_ne_two (by omega)
  obtain ⟨i,hi⟩ := hodd
  have hev : Even (k-r) := ⟨j-i, by omega⟩
  obtain ⟨u,v,hu,hv,hs⟩ := g (k-r) (by omega) hev
  rcases le_total u v with huv | hvu
  · refine mem_image.mpr ⟨(u,v,r), (mem_splits ..).mpr ⟨huv, by omega, hu, hv, hrp, by omega⟩, rfl⟩
  · refine mem_image.mpr ⟨(v,u,r), (mem_splits ..).mpr ⟨hvu, by omega, hv, hu, hrp, by omega⟩, rfl⟩

theorem goldbachBound (g : Goldbach) (k : ℕ) (hk : Odd k) :
    (Nat.primeCounting (k-4) : ℤ) - Nat.primeCounting ((k-1)/2) ≤ r3 k := by
  by_cases h : (k-1)/2 ≤ k-4
  · rw [countDiff _ _ h]
    exact_mod_cast windowToSplits g k hk
  · have := Nat.monotone_primeCounting (show k-4 ≤ (k-1)/2 by omega)
    omega

def wheel₁ : ℕ := 200560490130
def wheel₂ : ℕ := 9924106145725786023631372170109887991715323868829308786539119122200536936867758105993993158248693643601604928609447280859006275202556580844819910546254193525787110200140425852184294378209762748922036200375381502397619094168173925680272852113977043974462787326018446956329904251794928088824298784530

def screened (x : ℕ) : Bool :=
  (x < 1369 && x.gcd wheel₁ == 1) || x.gcd wheel₂ == 1

def wcount : ℕ → ℕ → ℕ → ℕ
  | 0, lo, w => if w = 0 then 0 else (screened lo).toNat
  | d+1, lo, w => if w ≤ 2^d then wcount d lo w
    else wcount d lo (2^d) + wcount d (lo + 2^d) (w - 2^d)

theorem prime_of_screen {x b m : ℕ} (hx : 2 ≤ x) (hxb : x < b^2)
    (hbase : ∀ d, 2 ≤ d → d < b → d.gcd m ≠ 1) (hc : x.gcd m = 1) : x.Prime := by
  by_contra hn
  have hp := Nat.minFac_prime (show x ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < x) hn
  have hl : x.minFac < b := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hd : (x.minFac.gcd m) ∣ x.gcd m :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans (Nat.minFac_dvd x)) (Nat.gcd_dvd_right ..)
  rw [hc, Nat.dvd_one] at hd
  exact hbase _ hp.two_le hl hd

def covers (m b : ℕ) : Bool :=
  (List.range b).all fun d => d < 2 || d.gcd m != 1

theorem covers_spec {m b : ℕ} (h : covers m b = true) {d : ℕ} (hd : 2 ≤ d) (hb : d < b) :
    d.gcd m ≠ 1 := by
  have hv := List.all_eq_true.mp h d (List.mem_range.mpr hb)
  simpa [show ¬d < 2 by omega] using hv

theorem coversSmall : covers wheel₁ 37 = true := by decide +kernel
theorem coversLarge : covers wheel₂ 727 = true := by decide +kernel

theorem screened_prime {x : ℕ} (hx : 2 ≤ x) (h₁ : x < 528529) (h : screened x = true) :
    x.Prime := by
  simp only [screened, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨hl,hc⟩ | hc
  · exact prime_of_screen (b := 37) hx hl (fun _ => covers_spec coversSmall) hc
  · exact prime_of_screen (b := 727) hx h₁ (fun _ => covers_spec coversLarge) hc

def marked (a b : ℕ) := (Ico a b).filter fun x => screened x = true

theorem splitMarked (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    (marked a b).card + (marked b c).card = (marked a c).card := by
  have he : marked a b ∪ marked b c = marked a c := by
    ext x
    simp only [marked, mem_union, mem_filter, mem_Ico]
    by_cases hv : screened x = true <;> simp [hv] <;> omega
  have hd : Disjoint (marked a b) (marked b c) := by
    apply disjoint_left.mpr
    intro x hx hy
    simp only [marked, mem_filter, mem_Ico] at hx hy
    omega
  rw [← card_union_of_disjoint hd, he]

theorem wcount_spec (d lo w : ℕ) (hw : w ≤ 2^d) :
    wcount d lo w = (marked lo (lo+w)).card := by
  induction d generalizing lo w with
  | zero =>
    have h : w = 0 ∨ w = 1 := by norm_num at hw; omega
    rcases h with rfl | rfl
    · simp [wcount, marked]
    · cases h : screened lo <;> simp [wcount, marked, h, Nat.Ico_succ_singleton, Finset.filter_singleton]
  | succ d ih =>
    rw [wcount]
    split
    · exact ih _ _ (by assumption)
    · rename_i hn
      rw [pow_succ] at hw
      have h₁ : 2^d ≤ w := by omega
      have h₂ : w-2^d ≤ 2^d := by omega
      rw [ih _ _ le_rfl, ih _ _ h₂, show lo + 2^d + (w-2^d) = lo+w by omega]
      exact splitMarked _ _ _ (by omega) (by omega)

theorem rowBound {a b h t n : ℕ} (han : a ≤ n) (hnb : n < b) (hb : 2 ≤ b)
    (hh : h ≤ 2*a-3) (hmax : h < 528529) (hbh : b ≤ h+1)
    (hw : h+1-b ≤ 2^16) (ht : decide (t ≤ wcount 16 b (h+1-b)) = true) :
    t ≤ ((Ioc n (2*n-3)).filter Nat.Prime).card := by
  have hc := of_decide_eq_true ht
  rw [wcount_spec _ _ _ hw] at hc
  apply hc.trans (card_le_card ?_)
  intro x hx
  obtain ⟨hi,hp⟩ := mem_filter.mp hx
  obtain ⟨hl,hr⟩ := mem_Ico.mp hi
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, screened_prime (by omega) (by omega) hp⟩

set_option maxHeartbeats 0 in
theorem windowCert1 : decide (73 ≤ wcount 16 509 (1009+1-509)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert2 : decide (73 ≤ wcount 16 521 (1013+1-521)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert3 : decide (73 ≤ wcount 16 563 (1039+1-563)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert4 : decide (73 ≤ wcount 16 641 (1123+1-641)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert5 : decide (73 ≤ wcount 16 761 (1279+1-761)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert6 : decide (73 ≤ wcount 16 997 (1511+1-997)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert7 : decide (73 ≤ wcount 16 1439 (1987+1-1439)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert8 : decide (73 ≤ wcount 16 2311 (2861+1-2311)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert9 : decide (73 ≤ wcount 16 4001 (4603+1-4001)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert10 : decide (73 ≤ wcount 16 7333 (7993+1-7333)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert11 : decide (73 ≤ wcount 16 13913 (14657+1-13913)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert12 : decide (73 ≤ wcount 16 27061 (27823+1-27061)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert13 : decide (73 ≤ wcount 16 50000 (50833+1-50000)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert14 : decide (4292 ≤ wcount 16 51817 (99991+1-51817)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert15 : decide (4292 ≤ wcount 16 55219 (103619+1-55219)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert16 : decide (4292 ≤ wcount 16 61543 (110431+1-61543)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert17 : decide (4292 ≤ wcount 16 73721 (123083+1-73721)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert18 : decide (4292 ≤ wcount 16 97003 (147419+1-97003)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert19 : decide (4292 ≤ wcount 16 142271 (194003+1-142271)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert20 : decide (4292 ≤ wcount 16 230861 (284539+1-230861)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert21 : decide (4292 ≤ wcount 16 262144 (316219+1-262144)) = true := by
  decide +kernel

theorem windowsLower (n : ℕ) (hl : 506 ≤ n) (hu : n < 50000) :
    73 ≤ ((Ioc n (2*n-3)).filter Nat.Prime).card := by
  by_cases H0 : n < 509
  · exact rowBound (a := 506) (b := 509) (h := 1009) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert1
  by_cases H1 : n < 521
  · exact rowBound (a := 509) (b := 521) (h := 1013) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert2
  by_cases H2 : n < 563
  · exact rowBound (a := 521) (b := 563) (h := 1039) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert3
  by_cases H3 : n < 641
  · exact rowBound (a := 563) (b := 641) (h := 1123) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert4
  by_cases H4 : n < 761
  · exact rowBound (a := 641) (b := 761) (h := 1279) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert5
  by_cases H5 : n < 997
  · exact rowBound (a := 761) (b := 997) (h := 1511) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert6
  by_cases H6 : n < 1439
  · exact rowBound (a := 997) (b := 1439) (h := 1987) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert7
  by_cases H7 : n < 2311
  · exact rowBound (a := 1439) (b := 2311) (h := 2861) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert8
  by_cases H8 : n < 4001
  · exact rowBound (a := 2311) (b := 4001) (h := 4603) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert9
  by_cases H9 : n < 7333
  · exact rowBound (a := 4001) (b := 7333) (h := 7993) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert10
  by_cases H10 : n < 13913
  · exact rowBound (a := 7333) (b := 13913) (h := 14657) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert11
  by_cases H11 : n < 27061
  · exact rowBound (a := 13913) (b := 27061) (h := 27823) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert12
  exact rowBound (a := 27061) (b := 50000) (h := 50833) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) windowCert13

theorem windowsUpper (n : ℕ) (hl : 50000 ≤ n) (hu : n < 262144) :
    4292 ≤ ((Ioc n (2*n-3)).filter Nat.Prime).card := by
  by_cases H13 : n < 51817
  · exact rowBound (a := 50000) (b := 51817) (h := 99991) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert14
  by_cases H14 : n < 55219
  · exact rowBound (a := 51817) (b := 55219) (h := 103619) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert15
  by_cases H15 : n < 61543
  · exact rowBound (a := 55219) (b := 61543) (h := 110431) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert16
  by_cases H16 : n < 73721
  · exact rowBound (a := 61543) (b := 73721) (h := 123083) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert17
  by_cases H17 : n < 97003
  · exact rowBound (a := 73721) (b := 97003) (h := 147419) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert18
  by_cases H18 : n < 142271
  · exact rowBound (a := 97003) (b := 142271) (h := 194003) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert19
  by_cases H19 : n < 230861
  · exact rowBound (a := 142271) (b := 230861) (h := 284539) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert20
  exact rowBound (a := 230861) (b := 262144) (h := 316219) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) windowCert21

end A347436

namespace A347436

open Nat
open scoped BigOperators

theorem tailBinomial (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^(Nat.sqrt (2*n)) * 4^(2*n/3) *
      (2*n)^((Finset.Ioc n (2*n)).filter Nat.Prime).card := by
  let S := (Finset.range (2*n/3+1)).filter Nat.Prime
  let L := (Finset.Ioc n (2*n)).filter Nat.Prime
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have hpos : 0 < n := by omega
  have hn2 : 1 ≤ 2*n := by omega
  have hdis : Disjoint S L := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [S, Finset.mem_filter, Finset.mem_range] at hp
    simp only [L, Finset.mem_filter, Finset.mem_Ioc] at hq
    omega
  have heq : (∏ p ∈ S ∪ L, f p) = n.centralBinom := by
    refine Eq.trans ?_ n.prod_pow_factorization_centralBinom
    apply Finset.prod_subset
    · intro p hp
      simp only [S, L, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
        Finset.mem_Ioc] at hp ⊢
      omega
    · intro p hp hp'
      have hpn := Finset.mem_range.mp hp
      by_cases hprime : Nat.Prime p
      · simp only [S, L, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
          Finset.mem_Ioc, hprime, and_true] at hp'
        have h1 : p ≤ n := by omega
        have h2 : 2*n < 3*p := by omega
        simp [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn h1 h2]
      · simp [f, Nat.factorization_eq_zero_of_not_prime _ hprime]
  have hsmall : (∏ p ∈ S, f p) ≤ (2*n)^(Nat.sqrt (2*n)) * 4^(2*n/3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2*n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2*n)).trans ?_
      · exact Nat.pow_factorization_choose_le (by omega : 0 < 2*n)
      have hcard : (Finset.Icc 1 (Nat.sqrt (2*n))).card = Nat.sqrt (2*n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ hn2 ((Finset.card_le_card fun p hp => ?_).trans hcard.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
        refine (pow_right_mono₀ (Finset.mem_filter.mp h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h2))
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le
  have hlarge : (∏ p ∈ L, f p) ≤ (2*n)^L.card := by
    calc
      _ ≤ ∏ _p ∈ L, (2*n) := Finset.prod_le_prod' (fun p _ =>
        (Nat.pow_factorization_choose_le (by omega : 0 < 2*n) : f p ≤ 2*n))
      _ = _ := Finset.prod_const _
  rw [← heq, Finset.prod_union hdis]
  exact Nat.mul_le_mul hsmall hlarge

theorem tailDyadic (m : ℕ) (hm : 19 ≤ m) :
    3*(m + (m+1)*(2^((m+2)/2) + 4292)) ≤ 2^m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases m19 : m = 19
    · subst m
      decide
    by_cases m20 : m = 20
    · subst m
      decide
    obtain ⟨k,rfl⟩ : ∃ k, m = k+2 := ⟨m-2, by omega⟩
    have hk : 19 ≤ k := by omega
    have H := ih k (by omega) hk
    have hd : (k+2+2)/2 = (k+2)/2+1 := by omega
    rw [hd, pow_succ, pow_add]
    norm_num only [Nat.reducePow]
    let u : ℕ := 2^((k+2)/2)
    change 3*(k+2 + (k+2+1)*(u*2+4292)) ≤ 2^k*4
    change 3*(k + (k+1)*(u+4292)) ≤ 2^k at H
    have hku : 19*u ≤ k*u := Nat.mul_le_mul_right u hk
    nlinarith only [hku, H, Nat.zero_le k, Nat.zero_le u]

theorem tailPower (n : ℕ) (hn : 262144 ≤ n) :
    n * (2*n)^(Nat.sqrt (2*n)+4292) * 4^(2*n/3) ≤ 4^n := by
  let m := Nat.log 2 (2*n)
  let c := (m+2)/2
  let E := m + (m+1)*(2^c+4292)
  have hm : 19 ≤ m := Nat.le_log_of_pow_le (by decide) (by
    norm_num
    omega)
  have hlo : 2^m ≤ 2*n := Nat.pow_log_le_self 2 (by omega)
  have hhi : 2*n < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hnle : n ≤ 2^m := by rw [pow_succ] at hhi; omega
  have hc : m+1 ≤ c*2 := by dsimp [c]; omega
  have hsqrt : Nat.sqrt (2*n) ≤ 2^c := by
    apply Nat.le_of_lt
    apply Nat.sqrt_lt'.mpr
    rw [← pow_mul]
    exact hhi.trans_le (Nat.pow_le_pow_right (by decide) hc)
  have hE : 3*E ≤ 2*n := (tailDyadic m hm).trans hlo
  have hexp : E+2*(2*n/3) ≤ 2*n := by omega
  have hnum : n*(2*n)^(Nat.sqrt (2*n)+4292) ≤ 2^E := by
    calc
      _ ≤ 2^m * (2^(m+1))^(2^c+4292) := by
        apply Nat.mul_le_mul hnle
        exact (Nat.pow_le_pow_left hhi.le _).trans
          (Nat.pow_le_pow_right (by positivity) (by omega))
      _ = _ := by rw [← pow_mul, ← pow_add]
  calc
    _ ≤ 2^E * 4^(2*n/3) := Nat.mul_le_mul_right _ hnum
    _ = 2^(E+2*(2*n/3)) := by rw [pow_add 2 E (2*(2*n/3)), pow_mul 2 2 (2*n/3)]; rfl
    _ ≤ 2^(2*n) := Nat.pow_le_pow_right (by decide) hexp
    _ = 4^n := by rw [pow_mul]; rfl

theorem tailFullWindow (n : ℕ) (hn : 262144 ≤ n) :
    4293 ≤ ((Finset.Ioc n (2*n)).filter Nat.Prime).card := by
  by_contra hncard
  have h : ((Finset.Ioc n (2*n)).filter Nat.Prime).card ≤ 4292 := by omega
  have H := tailBinomial n (by omega)
  have hpow : (2*n)^((Finset.Ioc n (2*n)).filter Nat.Prime).card ≤ (2*n)^4292 :=
    Nat.pow_le_pow_right (Nat.mul_pos (by decide) (by omega : 0 < n)) h
  have hcen := H.trans (Nat.mul_le_mul_left _ hpow)
  have hlt := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have hle := Nat.mul_le_mul_left n hcen
  have hmain := tailPower n hn
  rw [pow_add] at hmain
  apply (not_le.mpr hlt) (hle.trans ?_)
  calc
    _ = n * ((2*n)^(Nat.sqrt (2*n)) * (2*n)^4292) * 4^(2*n/3) := by ac_rfl
    _ ≤ _ := hmain

theorem tailWindow (n : ℕ) (hn : 262144 ≤ n) :
    4292 ≤ ((Finset.Ioc n (2*n-3)).filter Nat.Prime).card := by
  have hsub : (Finset.Ioc n (2*n)).filter Nat.Prime ⊆
      insert (2*n-1) ((Finset.Ioc n (2*n-3)).filter Nat.Prime) := by
    intro p hp
    obtain ⟨⟨h1,h2⟩,h3⟩ := (by simpa only [Finset.mem_filter, Finset.mem_Ioc] using hp :
      (n < p ∧ p ≤ 2*n) ∧ p.Prime)
    by_cases h : p = 2*n-1
    · exact Finset.mem_insert.mpr (Or.inl h)
    · have ho := h3.eq_two_or_odd
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨h1, by omega⟩, h3⟩))
  have h := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hl := tailFullWindow n hn
  omega

end A347436

namespace A347436
open Finset OMA.S_oeis_a347436

def smallPrime (x : ℕ) : Bool :=
  (x == 2 || x == 3 || x == 5 || x == 7 || x == 11 || x == 13 || x == 17 ||
    x == 19 || x == 23 || x == 29 || x == 31) || (2 ≤ x && x.gcd 200560490130 == 1)

def sumFrom (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | w + 1 => sumFrom f lo w + f (lo + w)

def tripleCount (k : ℕ) : ℕ :=
  sumFrom (fun p => if smallPrime p then
    sumFrom (fun q => (smallPrime q && smallPrime (k-p-q)).toNat)
      p ((k-p)/2 + 1 - p) else 0) 0 (k/3+1)

def excluded (x : ℕ) : Bool := [18,23,26,31,32,39,40,41,44,48,51,52,56,63,64,66,67,70,71,72].contains x

def checkOdd (j : ℕ) : Bool := !(excluded (tripleCount (2*j+1)))

def smallTrial (x : ℕ) : Bool :=
  decide (2 ≤ x) && (List.range 37).all (fun d => decide (d < 2 ∨ x ≤ d ∨ ¬ d ∣ x))

set_option maxRecDepth 10000 in
theorem smallTrialCheck :
    (List.range 1369).all (fun x => smallPrime x == smallTrial x) = true := by decide +kernel

theorem smallPrime_iff {x : ℕ} (hx : x < 1369) : smallPrime x = true ↔ x.Prime := by
  have hx' := List.all_eq_true.mp smallTrialCheck x (List.mem_range.mpr hx)
  rw [beq_iff_eq.mp hx']
  simp only [smallTrial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  constructor
  · rintro ⟨hx2,H⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨hx2,?_⟩
    intro d hd hs
    have h37 : x.sqrt < 37 := Nat.sqrt_lt'.mpr (by norm_num; omega)
    have hdx : d < x := hs.trans_lt (Nat.sqrt_lt_self hx2)
    exact ((H d (by omega)).resolve_left (by omega)).resolve_left (by omega)
  · intro hp
    refine ⟨hp.two_le,?_⟩
    intro d _
    by_cases hd : d < 2
    · exact Or.inl hd
    by_cases hdx : x ≤ d
    · exact Or.inr (Or.inl hdx)
    exact Or.inr (Or.inr ((Nat.prime_def_lt'.mp hp).2 _ (by omega) (by omega)))

theorem sumFrom_Ico (f : ℕ → ℕ) (lo w : ℕ) :
    sumFrom f lo w = ∑ i ∈ Ico lo (lo+w), f i := by
  induction w with
  | zero => simp [sumFrom]
  | succ w ih =>
    change sumFrom f lo w + f (lo+w) = ∑ i ∈ Ico lo (lo+w+1), f i
    rw [ih, sum_Ico_succ_top (by omega)]

def choices (k p : ℕ) : Finset ℕ :=
  (Ico p ((k-p)/2+1)).filter fun q => smallPrime p && smallPrime q && smallPrime (k-p-q)

theorem card_choices (k p : ℕ) (hp : p < k/3+1) :
    (choices k p).card = if smallPrime p then
      sumFrom (fun q => (smallPrime q && smallPrime (k-p-q)).toNat) p ((k-p)/2+1-p)
      else 0 := by
  have he : p + ((k-p)/2+1-p) = (k-p)/2+1 := by omega
  cases h : smallPrime p with
  | false => simp [choices, h]
  | true =>
    simp only [↓reduceIte, sumFrom_Ico, he]
    unfold choices
    simp only [h, Bool.true_and]
    trans ∑ q ∈ Ico p ((k-p)/2+1), if (smallPrime q && smallPrime (k-p-q)) then 1 else 0
    · simpa only [Nat.cast_id] using (Finset.sum_boole (R := ℕ)
        (fun q => (smallPrime q && smallPrime (k-p-q)) = true) (Ico p ((k-p)/2+1))).symm
    apply sum_congr rfl
    intro q _
    cases smallPrime q <;> cases smallPrime (k-p-q) <;> rfl

theorem smallCount_eq (k : ℕ) (hk : k ≤ 1011) : r3 k = tripleCount k := by
  let U := (Ico 0 (k/3+1)).sigma (choices k)
  have hm (p q : ℕ) : (⟨p,q⟩ : Σ _ : ℕ, ℕ) ∈ U ↔
      p < k/3+1 ∧ p ≤ q ∧ q < (k-p)/2+1 ∧
        smallPrime p = true ∧ smallPrime q = true ∧ smallPrime (k-p-q) = true := by
    simp only [U, mem_sigma, mem_Ico, Nat.zero_le, true_and, choices, mem_filter,
      Bool.and_eq_true]
    tauto
  have hbij : (splits k).card = U.card := by
    refine card_bij' (fun t _ => ⟨t.1,t.2.1⟩) (fun t _ => (t.1,t.2,k-t.1-t.2)) ?_ ?_ ?_ ?_
    · rintro ⟨p,q,r⟩ ht
      obtain ⟨h1,h2,hp,hq,hr,hk'⟩ := (mem_splits ..).mp ht
      apply (hm p q).mpr
      have he : k-p-q = r := by omega
      rw [he]
      exact ⟨by omega,h1,by omega,(smallPrime_iff (by omega)).mpr hp,
        (smallPrime_iff (by omega)).mpr hq,(smallPrime_iff (by omega)).mpr hr⟩
    · rintro ⟨p,q⟩ ht
      obtain ⟨h1,h2,h3,hp,hq,hr⟩ := (hm p q).mp ht
      exact (mem_splits k p q (k-p-q)).mpr ⟨h2,by omega,(smallPrime_iff (by omega)).mp hp,
        (smallPrime_iff (by omega)).mp hq,(smallPrime_iff (by omega)).mp hr,by omega⟩
    · rintro ⟨p,q,r⟩ ht
      have he := ((mem_splits ..).mp ht).2.2.2.2.2
      have er : k-p-q = r := by omega
      simp [er]
    · rintro ⟨p,q⟩ ht
      rfl
  change (splits k).card = _
  rw [hbij, tripleCount, sumFrom_Ico, zero_add]
  unfold U
  rw [card_sigma]
  apply sum_congr rfl
  intro p hp
  exact card_choices k p (mem_Ico.mp hp).2

def packedCheck (k : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | j+1, prev, w =>
    let d := w % 32768
    let p := d / 512
    let q := d % 512
    decide (prev < d ∧ p ≤ q ∧ p+2*q ≤ k) &&
      (smallPrime p && (smallPrime q && (smallPrime (k-p-q) && packedCheck k j d (w/32768))))

def aboveCode (k prev : ℕ) :=
  (splits k).filter fun t => prev < 512*t.1+t.2.1

theorem packedCheck_bound (H : ∀ x < 1369, smallPrime x = true → x.Prime)
    {k : ℕ} (hk : k ≤ 1011) (j prev w : ℕ) (hv : packedCheck k j prev w = true) :
    j ≤ (aboveCode k prev).card := by
  induction j generalizing prev w with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    let d := w % 32768
    let p := d / 512
    let q := d % 512
    change (decide (prev < d ∧ p ≤ q ∧ p+2*q ≤ k) &&
      (smallPrime p && (smallPrime q && (smallPrime (k-p-q) && packedCheck k j d (w/32768))))) = true at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨hd,hpq,hs⟩,hp,hq,hr,hrest⟩ := hv
    have hcode : 512*p+q=d := Nat.div_add_mod d 512
    let t := (p,q,k-p-q)
    have ht : t ∈ splits k := (mem_splits ..).mpr ⟨hpq, by omega,
      H _ (by omega) hp, H _ (by omega) hq, H _ (by omega) hr, by omega⟩
    have he : 512*t.1+t.2.1=d := hcode
    have hnot : t ∉ aboveCode k d := by
      intro h
      have := (mem_filter.mp h).2
      change d < 512*t.1+t.2.1 at this
      omega
    have hsub : insert t (aboveCode k d) ⊆ aboveCode k prev := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact mem_filter.mpr ⟨ht, (show prev < 512*t.1+t.2.1 by omega)⟩
      · obtain ⟨hsu,hh⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨hsu, hd.trans hh⟩
    calc j+1 ≤ (aboveCode k d).card+1 := Nat.succ_le_succ (ih d _ hrest)
         _ = (insert t (aboveCode k d)).card := (card_insert_of_notMem hnot).symm
         _ ≤ _ := card_le_card hsub

def checkRows : ℕ → List ℕ → Bool
  | _, [] => true
  | j, w::ws => packedCheck (2*j+1) 73 0 w && checkRows (j+1) ws

theorem checkRows_bound (H : ∀ x < 1369, smallPrime x = true → x.Prime)
    (ws : List ℕ) (a i : ℕ) (hv : checkRows a ws = true)
    (ha : a ≤ i) (hi : i < a + ws.length) (hk : 2*i+1 ≤ 1011) : 73 ≤ r3 (2*i+1) := by
  induction ws generalizing a with
  | nil => simp at hi; omega
  | cons w ws ih =>
    simp only [checkRows, Bool.and_eq_true] at hv
    obtain ⟨h₁,h₂⟩ := hv
    by_cases e : a = i
    · subst a
      exact (packedCheck_bound H hk 73 0 w h₁).trans (card_le_card (filter_subset ..))
    · exact ih (a+1) h₂ (by omega) (by simp at hi; omega)

theorem zeroIdx_spec (x : ℕ) : x ∈ zeroIdx ↔ excluded x = true := by
  simp [zeroIdx, excluded]

theorem zeroIdx_lt (x : ℕ) (h : x ∈ zeroIdx) : x < 73 := by
  simp only [zeroIdx, mem_insert, mem_singleton] at h
  omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
theorem firstChecks : (List.range 89).all checkOdd = true := by decide +kernel

theorem firstOdd {j : ℕ} (h : j < 89) : tripleCount (2*j+1) ∉ zeroIdx := by
  have hv := List.all_eq_true.mp firstChecks j (List.mem_range.mpr h)
  intro hbad
  have hx := (zeroIdx_spec _).mp hbad
  simp [checkOdd, hx] at hv

set_option maxRecDepth 10000 in
def witnessRows : List ℕ := [
  246089784072619287100997956116502735297859158239137249983226006879218405738787796284986505152782863798301064254715955141346735349113676170361089935335842698928308382986241253759722842294389431438208920773820800794891814017576464663312400485953744496535439157542356029845611229477751556576378673737653388710359062068294840306009603,
  272723492608662343770917237577084001706160474932100624567076768506145783042277414301126300534738500547680491947886340409139561169624742250292650939864468377916465203550427993490138683165157463747114300284002751763338318281489310598186082268893468096364242675911057811724291001740520851341872013730764641461914092064456306942379525,
  312414980905014008669890777526583469723708574040658977408216936857886617539815343187357876761359370361365906970707294866636154643888911148277456706368653735390316873314764420313904567599299039538755701060761748144638978087702105064094679399535804753387813981098532179385561763036267715513249287744919487458532523100286311742014466,
  206216944963400584701043749649855604057138359378330606285073322460062420031664181498210879744176488519982593821563648553908963040907443228322348442815221379326724574972133272615115408099451042570041077453846969143641377396879823001331996905407006573068337404236599367623776468920724785621584144635682807481203787724512167456769026,
  245960246667298166828769924929730724239578842017715819202232364874841192542329041661962383165327223119971071725504572088747083740754507832217367174604263068370982532927466313993687548313642723883450221340367452690594609820603329272834373651243039035938922074871304245479298578052907265975263533307063498135960614650208697194808835,
  392081724616949033925696123300355639474894334583611483705920924041195322183431196612241517604149126976502626028858082528007796017505437728812525087548551721580540467358734024056360135765052211169024057243502580400250759050199087733473016623117763906055211025653509106423589448854328125810008946262527191978326907318701347144173061,
  206294669800644384819025939311845490170114149646813655412316342098839932069089730352570052430976429480643179537817440144602532826559701721752971875167223331951737239051485629453650406752871122533469473037441714846669075677503715985608217605356509973059484462507792243729635492632782320933778996224122495928144047394850506540025351,
  246089786481388638465095294357321199659783866049072137400838347284312225560254737936008266677378194113659942488535119947445668001641727992516085325085735423743835480099086405653832123939084470772267514670166398589378129618079873755558831587548997407913358706575581162266836412116411912782398193787898636265995392157044957893920267,
  405451611061014042571450670723005018218773307949818401727072427663246646877469927110440380675229056196137490366531535465461863103395446713483766110226757568222468586586443440595441114760032364893237211909127884195274174255712131264096998429599971118833571511703949311146287893244360496296544839817323251722548121689299474413093890,
  193107351016251754577218215616024069230187675532825379031917014448031091371897016327978339861351378570729748906912044855574153972628454898970677346933266927468044879949576027821329316626983070347094741046529383631698853385299639243843388261995813283741975415744533334011763480251598600811428182262176340883897753124046439670973442,
  206527845114929297425281078334072133799857143231040351756458547940452257266235915428777121938298010864897868421342436346263262850075061218688232550947571837642509087366807508928403495952146448455091514299780036228684931890017495514447364105504077597305241948958102638473399208697062182050168417146559787790407649319538601058534915,
  286221706022139166349805758151520855270625583280790067692044124165322541740522118529332343601865559527478291930203537325924267622561524638970266620178817961346848349228216946478355493880586035752384446500813196287970253419691987695616365264914332714698013045291346679170248074870555410818216286899073438511420996158395188563313666,
  192821170796829676733793181580011517901873121175327013534507828292124046249892740926498036147767986439213429506119343395993104955981014012109011793843286421472034662236628011161655873693964650377398109081111790629236305459023511004610904628849400176764334920246489965155262039215697120942309844141098777444985172780349832692859906,
  206553754184692622570657652497029401024832843120412542139188054079169280522950092499837947977549670212067325770457434073058523593051846866349570862927000452626860463075890976281643040007042070245740973921086478371099429285956138056420236311514211875229744795704025454045138975606223973201314239899433215156434059001053806996915715,
  273008481330879609645795130438437749921900406516574246467878078565979035921654927307052655169794482991824432488103301681081632015162699228212512737494316833193103708004225877639816607452250724367465420116211303979766672649912703349239977006081148569213145913830961652648822986510693081607519212267125933857395624978499667889456645,
  192874179667175100230267858842698799705110655651291461348797867198123406585347267134516795125777414233117280560295528209435563364163664082698972863866263505595774987217009715252844830708941277793460516225966606797882978002568890578518985965242857529388564058280823452127612985124667455757833710885276056911972053949425121516488199,
  206553754184692619625272277324411167596782573006340222903461268523483159268621184415773863624995017128627009574494358803778718575827282938630048199028083712603316969566373551911049749330393587731435818538995114282453987134549835785338318173827830307766701981950886703665809350125219062144251681723388785380528932881441678294550027,
  245881324773923890945013966316910662742870276965227882599146842950812871851036098080520991454695806454260928723389930439706103599432275152137472489262188658453078953464733063207991146106276911140851038067000367437929465403334411818790750216915909597437227523185198626259386052374611370886112017988032708131788851798482122550183435,
  153338146579724630164704995689066021867085009738622467386014632266832617286215350414076519072397033393931641164015114677974970137660665815928288076928952580297590591662917414360712672787461112313534607253996209495800503924121382300421756008443457218615366177923715807812812065307007688953605211702953419990378892809717291701142530,
  192822364654087820923830865293213331359732218020402477034381240665833535048568194741469775167030461445281069040699456712173006562186480662017929080629653878897823812906524459749976046381944223704082025924028208953510655445866581408876164338564409750844437463878541488567481088784011091683590341525810915944211579849428980522845699,
  273086208539880786352798116019141695056936581418918848108398504009277012270408571046679184319930302816853536086878877405499259951531518531734338216039718252137529781802396997783055820455826774839386000740745217799356873759034980645261030679378749245384579842767370531341919128716563793805357461023220132354722973346101102295680517,
  153338148951674292567414263313003221309379778909435171290063890658321549674646103077811377595240656719813882878282565434728990992751338978288617741652926914546233185421069565784966106228588057040968837203431432344721995440675598036893999861960758471115420742948210172825051330467451219753794109297638500360469706471666572832900615,
  192743453865923894223334563809090336642637677823392431865533291443654066900216986852355875573549096919897558978181647042035875216376813704945783257494618739678074041237457219080674321236202032174379773909945860246404723127122467865785827629568716350149001370490958894416278086677260273911316908079839028511251753642118699578983959,
  272853034028365806668331282269156810273130707687352119477172908539072611234546587328756894786579113466909511109217824850414329249468417717031289748810153420091605602321819446688501120792368137593668407403705535896742915360584810050573241254902897274532305470527333688276759859353455154341907542157098189612367662323873311481366027,
  153079065370276080697618038805282330074187532120852257517411454524351399788880896718644581155086265003522596443461440275873248812782694872403582686275297585381095400653831376895969520968836536931745555610446165569190126343345540921443552799486486113352495510956495768402031691001087647509300990919728992095171588786754006943171586,
  193288711341625511569864863364820763736515084092139609276203852858028181451438992120114394093749737400097523273267331291872093546809101369320370956322530922791496106894201771527865325114946937200997657234964864712491248054215331437685932059512052788297609192834427488261169644407840647115116300722788134282471109994387712341083651,
  272463629462480147357599566360515655833784351435088640469925642166557047922574704711798941448273072597619773399564257589788112863297454489344889591567464109461207039091987117437246542835791457178075959493052996914261669351318922538932674859364040352763261317958955425547412627091115700257514722139071897695202877995252496709354498,
  153312239091349551599622034865370639369702083241365845604931757425117029507083812673707952541250130049404767239834841970601306239585951264771981252900813689398034349693408846551850211424105994161913220049369498333004488713176143317405476198236902006972748887136379223452737221912136965804517623928582406491190443962912884314440706,
  206216944975320293488280933031101150441759058351593057191792797275450750553891699621874917660485542269780257669817872494575392230819935159760868014668330245875380559073643125614104215394414983250403906650937432743756660063922764500340125865945509168292494864272590615741941137574998911387216337006999222897481649173870659407873539,
  206864647208307852969260668599077124360827507926220747136271376077951174638730442100887423429904055962927383311797474998403781836453732018619412650565622584865489438003028982515651499042606360646308347876313737287701346712789509556271124328989883467775937305815920659327272290434007239891420196528843328954492835585939001867142146,
  153700861696180301927789219522679359567263501178419113577373088550725187998785599315538285383865943197369482525494692197758569315313413769467670940131426002664165205414453402135509787869018019140602855396018496967438855449286077553099616479827572818744531294994953572629816695703223613716004555891481858001214474108818424361879043,
  193288711341479637694011689120654506766338735637513114203570822867694104906929104455460817219445597971869137465941019235713664640544885520413312311199835638234960251967998168188919683210616673078723918225911539152025683540912486576385759469403811805476404317114721085490540844893522242057598669906830062641833431006293373602858501,
  193651424876572291926811306551276802070670949330880573115051709110479392026166926946417455980597111344974743413565494856241616928207752770536871743213952906426258958799393038938479584716735352687276721132374465586871085536420344451729299156682980063732937575462815821633156745254334432210279002869015252371508845448952849937695746,
  152949524765526960187657461099391155443095917227581771159688777213591149549755284318562340071851858788756221802027787994795969613163688434173386357998139971517123813798456356428820197146951661107815284107506379938354673045478391319717469481584773390916626156374839726539067755492803831749116295355253504706012032234598096871457794,
  153338142626410118944029186500587827855361329222267350784252516762433511569947480342262250244471626854604357929169034088495950255062182903361364631099964321372010713477692310330089637340380413129225377761204887724401221150327778283554940097929229713698083530068860695724685257514782513357770185229676727267845113146537641012004355,
  206087028807885788400948470047729734618625761535294796610343809543521408149807000359202180926816659386778832658233449641376188050825491242326025551815783259771806435990522663803578121622092553488535425653728492549746209839834095122101855652971565151616081586941467651554653919173899157663148334315807918127817735618492133863032325,
  153027248021503149715169585811967359696985521030476037543330660943563666108556402575835482553137723917152223351084090101934486041493212806723353684263058057136194926608172384683506582540140497891438294438797060950706652369655352403043095813454538329062375331792864458748212227578223582501625650864752998582023541001045021618177543,
  153027247997736845063723863285808900069910643197972865418968427827615168549306515220904683370183041384057080559762861619760720834763680642112600713892827492913106506242150676971937019528197179774525045622359146906323714936675249200333976708418340653724108042409354926689326164622500829835581177049538754876310185283649585124247051,
  206398298184844714283552948678128333239148252994092541285619711354026074828888977845050198134697234788087270309833575915931662930987268874620646867632446147556498950606701392257509760106427798132150913669505886300631014176439765964025706780393976317387723115299711832025516827088591950693842988498270098705667677662775584160580610,
  126937608614573864399315243159224270945253637326399529175069505402647096442441671276731040427878222237419376218501897294906579705502896587714535929294810740625287397842961293953847498611412667420515292678589210394610627245131601721652470300739973618423020276092651847906191170927198399562602881242283287446325788737976354189248003,
  153104972834980645181750999390888972061682695209076052576132993451564996207965480300665775715410412090704557913147182727364100162937407125601406125563875319520932856189802057094975934464734743959409980537297917344763980479716135474285452214720850535429207732884517644798456563835474053086651693044692198315875684821385716439746053,
  206553752603063084119064347535942131771841954431219873942429713565497179487269258157056099641219697558848535331667487450272768109866483723442640951815389077691456996323976012138288281841115801619672213085007669355941351989237705711050238801759873932416685253820976292879668676552292112479171853465534227011070663061685143802708994,
  127481684846964706076434458241045443403872019987414667858633424708151437071940390903090157089623836618509499155937992299604277908191345756073314232752762408011133473603397438614926444218217867726623134785253547765066687329672098456757983843419507744451260477638649333257567921963805212468485515945825671267733350275976719384544771,
  152948746758171883620309900953771747177678823519552010906155566479251334678982543684649318236817342107275940339535263411292993523059718914321742923537033463658588555257203210853471402454068643654070399737231132074983866444512848306934758501141274014779325938466259664216362528347187909685941124006856335908831539725457402741753349,
  193495975202374237097524915188235981397845137488909908242727981733666063488203710656608519140827794122389359091320397661410376218272586427888796267108176458353750595692831498131972840517116128311829354771648365607792221584978923997757083775820587894052400487849412114030783952666130969554748343500375911862153276730838314962355202,
  127481682475208076131460731265011127272169124310947732065905519667759077201313875622194105317549209345548772667794090977356634652694015594403132375627472338534360918708249089404541125274206060561272912394485680761290588986330239079344260635395420498090278094723067576571713151791204646077369498484401254788148384107131271742916099,
  127326232800816993965302851443488887047731404564876281881849557760038987483500605411779730630144413424256467330342392119118783079617470942080502676898427482245664977108121554677306273192114497911107761642601269585222334161134559348861215848952215967342092810117599236134360910202334497125389443673580199724287001633557726928143877,
  153856308208036176903688618476475990322618764477837132848194559258275156678996876225869730856868701396263561862497880960072907456719787307030007794359877349971986736996000195123343953601420410717886615890419554202416694466899596795578807310166462864831184990742808496216401990832264673037769506942960965723281598401020034073986050,
  126782151824236936032135467891962064260768845708537286199477449153681265924119934649671602633509309788591125683839457531651336227682044875692369837280356340293035916055598490525587844011980387955163939286982707392616279018183026192771655394979926100785955127517800420667505205375892730729620460000542763000510652041695185852269570,
  126808071172457181932455873359172590974810624120162384006038024250528144282805597304686276800769564527204073523992653586977266407941961870700815211169411706865967251164671287964073256230645816126394685572791807745538005627580782283623929699832320913139201497601254740092445836837517354339129576789570002560779395404814912088868355,
  193418252737104231995308713093246702600654409637136806865115657219755308355301650561306179832894702843061932110206498142507190193867428136846739699662191478397992655885509286262963448661553036764844809102857016972568029907850590000492613557260259460121172752358777940001707600694488640433955703725907523629063323216938213895800325,
  126315450957898684626143785667298640332859091351878827849641992995056810067089583189566587058324987780442889539135533113650443871918267613586261958374176841977312760579806758445038258194319129101868267113744502591496174389777760052474000153810865370441239642959038729581140970912181504197012175430647635610589657041048233413149698,
  126885791265753400787423994118540641967348702934467329770970425622828694637969582308051573754732008877345467841432129832410429737003398937061235523181661785507171580565332510989381444537934263267620292011709698272568594707016793586880826514437178292340633412768009742358320841014940268878295427441466451207631936901441944272864771,
  154244932394110405911762668534824464734297763460673775496714930573279123060050705415525192287931808586692227064225567521625428537290307472603019401494909606189510855044899707761201023489201941805476649930647306537929265925545299896602853409184963785958602798290469999407020731358771467128377329357902298469584991439756325831214082,
  114009378934361768970374085593817001157219890263319252906643619590069910601872161024529599370995031324375838713377235961587821453060887689361250004332220603906685010828661428715055454248406689582398925467302689086848335997111147373748246610510814986695119818801492359275449173459408804499477779456325033686233184185817771068720130,
  127274417823970322447004611948837765009666499077618952479980657256458300373415629687368099974164361627614273435971049265103532966786734401838487352086349825411316906603760214290320668628562611025487842600350282874459740101601162419626622787892810695899642252886789724138410502138699140113347050799646846873256040424176189651977731,
  153856310579937576221448628231643909979383232302233129168849743616701619409910675872480872580187590728503191147558463520795690416956302503185193555761399015481826955426794302311185808264262999042464526858498489647360166783870500511656530612595612204389765520575975214391540707467233942798905015368067008847597019219995232080987653,
  114087104562215242840993418617994462444249374944347154435184581962111095928888320739240296628746424977282461648359625469650029602316401662607268907761512600255251991175005152137750350736956872805161750880630494309370045310213863417909526990497948668750836037846649000846709283427996103684801448770303271396163645538720010851485191,
  127792582614889468426282562233200036893340818898951708027083975245429719859540412097131643861314160097581883795488616342912388588152114913296802459576679334622925119019491168663023786644333000335345611178875871108877760399842723471254888370826461924339369813255232179129338676719425814179785658200160472731394618126649025203242507,
  152845128664226852597035023754236810333059265311168860894304982723489316888363772122412471366625110322537030113323076543030851556860751514756242825700175155710065880422373339487588318200319367576080214888243748141396871496750122907556308139379950342991036271845086165533112780936295502828425303002502419931603471043688171852628994,
  114449814144186045747466807284944863355496280612340500185150578071642506310130896400089102922102467362633475759534619736823709769419743275484175432076994598599397364929264445415417902306650268510294519543167434370346440397125512439779013017920475915552195482824389502254331868475834635937791272300953157598064020352769867926373891,
  127093058289061464645953749162605525404859720041942563163218904533886690139093736225834099544845738735740328097977655946034609607835162610146139340034736708055598641986322283868972532727702260360509665676670296091426674220130711796018733308417200917976155721906590868511007448989015780754587525593906780785572494259724432347530757,
  152923614881749576388331730030559469640548245656080716184336418269927071293204296897509929721942096422919472436412462955896903261023645478420572807979862297194901012304452842535592608170691650949270551819570891968855132015054397293181873312564670751657167299667734192195395484261137571068730405698218758079603262847260407156475399,
  113543032282848630664853142296903472231502261522498848133910352614911848566079977217823866081149266004954219545379778237221371741104926553624480533779515073287719312048927850376160066612584267861716380453369551112568258760775830272241640395912626601824164264836936011832308233340848405340441418985414138323740577795906878263232019,
  114553451213655989832880359261198780143452650694297082263411807555269467423670820109854549264332411995672752171002650371730941745357614776775246743505195260412215519418436873000624429397906020588435865626518129919493105863800766344927662930934485317531692661341730093250295839039851627262363168958187961824284431511656115041175051,
  153934033045062818544188099393816022186009736115164119918177881095798476140365470167638800787881847552386111510398035453655160821932899003576989682117197585290537286328281253762593765664674801343792918872139692577080096637929766048333746997014739032816341850696161540236080868303265615003615604457460343951710422190911747101787661,
  113672572887669420879884540894299089405052774764052077961136050112267363946251125612545503195653984292317378873096828042791828608689825296085465556962148113943855097720104160155159328716751720825106055950028185361089468996414626651820132887829974339134605561576288812954279909555877783615270648404024052949466150532083994757923842,
  126497170242214049081120488699166477338899714233202954503321446015750043081940342992549181511973640690900459544122628055880772328078632181482708628498038738415713724742567070266566826140933198545900186524234042827840074035927635630634990778979448810142252913363414186455432125594847416947695963852278833489890408795207334680364547,
  152845128663937313851124709100746706134286391113703647586039513126323711624815356225051224062804919954558527638545411442532765786881441929035308084473165487924832784485112216712018622312866113481092834548652609059476502014755062221224927254565885903113944784398483853356879225225999639245151333851003424783788992816179912745583618,
  113672572887669423088889865013112878738888732680244234032018549475811117379700100502905013118261394104390728653297750356799412215518986235618784843795175258072797218035654870534745171218357806649614120093623658545490442593359749916372687508447368879540197012784177226496305740068343545130923255509485713861773447319837355580425218,
  126782157358842789175748723003640505089442208955277396673150972777111397891417074338941515888239300320987612555025309312384682666630280292875301519654289479619026725391921992361086891719640480835384181059308199438292540106061569374679290429398422656190889292035857802306623843779666629237067260401867776244374048580391393336395267,
  153156789416788856828332608263019837779878340760673850771377812075500791735291500596812407934685666688426325196283631926560508757873051867069760245949974405639968135232774458393529037734727888184408170367753174356328536720150114296673355440640584029946695946130306758977626734015839893525177283178464277526938595807364869209097218,
  114398000748679365087931408899987186090821395009112178637074927875298568386190838799959290378205921664696279450171811947012279884176826531469341344387227273978665120624495031013164135411203212762407672952574626850885731603151219165646548851091093967481920735430738780140351937470815634798635412011299770158523550732845570540668419,
  127041244102945104342875622541604540760027493705214483287730306115234880745297674212988404634483994936640513818005967011309483740392991515115448232183724211966630347943681462688074290458453303505269722735996130289351442405756406682595490432106226569428555777149686670648337892796595855194610576570761737760801628890179220747421189,
  127429865917045542719240396612394906681045136066613661598208315773934396815705315153696373400773774834748113603744011749779518617097089918585587079368354612219347693241266571726330001492970215924189139163391658940730635954617197892303925229414964293505963679779212568261058721068252507152489137320998370849649630641229564278572551,
  114553452794971851726667626053309936916840987113903739700221837719613419382555120110592647922088409858785504364120177782180163702120489624927429842977017660312286527812723943398758184961045531676046565566929572757499358744317133288615979645809967856212448844477196853067636213210549587952435901350486649489636592373426036329252365,
  126963520846968910397330379113043557949809827555398370649881461473591297976146638937819729932215683612020958661250526147177258744736135337575557939135809322217007909583366371687411883042689399680506957803028401372743290118306674881326629002719016153704183870351972888759348930952286669009518335280640381871444498080167857924638219,
  127352133963735592497749106646517149228430104245072213038956010845489437969681121090604734090940698458068644959803435577225472612103741635875931686422745236898622424382989605346465272621267079221952912297079238645010626191675090212042576888885619560828860189445115782414200744013022754345972911982548057531667751636707117806159373,
  113543027538973434066614462089141891104421219492287526216640369178006431483143238622919418173335346367869999558752563926101687552007984155887134924361553917008692024188868556323703530757550229599469924992278779228622840142357687111680818567296334096059413713630086433276673449185817519406679720904695013441914601184045192222180354,
  114553451213655989832880351031760932194448184992830576161331401357962836053484206607260983496052180572361746322671595583977591102743884093173668356454554846608323945897420971738553842364825003581351634501937824486014492590612476747115928825467425411222650358498422821191783768582169996994623254983964566349622133259102047374444035,
  153312239091349544214608086981285729104202852021690161357755410043094846850134252030849571718987200000264904405926789227795680206458922392026540341645179381329379904538039605340016677989732621058272045333400746330437996438843410963943574317447465984591630458866646179975135683266931331847221510658308682943504344997398949606819333,
  112972293483420848460151837013284407711823892830910317538995582194050520413697834467320961198508596346548314655876702972909308841421291432450034057451489212171391675065313558495391645562863320461803040894442053965845616485416701202739013199970770392389867652638491982832027012868115605556416123566364305182133054686086966123136002,
  114009360749059755632962811546772814111422597281761887386686930459800941111868131182731582945053943262276549071217673693093078618146004759169239432423699852985618606354970435015692883379675139115381482824161520331275307369699303930730417002124329652763824968677548609547000426963560141943676385858490102552217300880562215008830979,
  153312239091277161737220095187626557616379573618661671525673190432834718626690918385410155466494524260297034102563765041121028336117608600639578346726427880082214856728935681913640914499364901547600941788526126710251583512118316069764737854799631127459288873955292464721931254659746927910332492616666884751898980372442025879242245,
  113439397585231829439582254257823930627718658844260539724523029902140866948526136869758332777879630482574277343046067900071536266710924698052518059351041046767337820758004099430776001627075974694083293129515033065627127682337618674076707124169095443237935752876017366676306439442249364633356773813681820031165425786688107857741319,
  126782161312132442437198355763183673216749834660506949083209513274146747095908931204030032807896019311440459912860465097790638013382916188110729157936450884921732648331928447664053851931031863581623137083965903877204538708713013147183465992674405834470712168234557225571819261625044762349759068306133274882944123153981458737694237,
  153156023269254467388118824974151023828331239799938461059611388491492036869955284294691818390712554644430425857038808093302612933284277389759631148652618293298854613867443251249745731937727983232167926063675971825855798466811575710733628578767265588829034169073118390269156906209353302019869072530725345686100257862811963948893186,
  113517122422475629557586913712405802477202177866516014525808522003678507374591886063271230101768761022429710563260170024542341290555928457090626569752732633777388771605249983106889937194976122523439420877781721366388156018429191733733351224101162554469195388345603130521601943426940543713703300795782213491903203484981156926030850,
  126393537125937248287575579395760586344193952663730450633482816822775586060583682903339128970504374852593968826029816211529646044217543101323246651854952645323222211508866053570201689790812940114481510499342557326621159717093001218959629149786225856677934101457117246903249875436633254363941101726386810189700644701405980934702595,
  126419096724702377624219412797599249740119485999218200850540688803929384397183394823150277887693184848402681408349203499165746995413204816526869769101081347611818948850402305495270742537772906912124665092898381460389767230954522444265693543438941834304101669982114996409114805011405287003653366109262220864815608709261064694563842,
  114216646748376023915012373395768233516214050108656456496513132376473721296991339743238763933577680714239654117409059228394726201668669092486803247110090465942136988336408651078241667551180635202179416191913494151031766294041892845300344243559784057529269724188571830361062505300420483255222177471573247958536815741488089547376131,
  126393187655035562448468767630256827910297789671549389869541046426961519943064634007874477144996694535914971464822692142639766660645391462574849952976302301481691426454086636483501691394224199563272915681805899564177459842393254319106089456390964784000739846388971062071679444762162335023457898741978170673169604302738889669707269,
  126808062475292009569653129181157902144551274311889580167501299012790789786215611687469577943503182406815852287889647919751033385753289781149931134114477730434453663415598895550248353075607211536272188464195439409079538613732515335174515227773551286399004916835110046803500934298158898766865876933035235063666460147140839931610114,
  114009374981096243937340204717872288777643160462497603354475870586762864032295560518753283417534481132293294506185432324649841651882539215717058624722315844013347095689585595396501766167515985630593241650785402872628036324624739982721550351297241724037619717338319512876969143102473692203685061727098180721055348522583949473908227,
  113698480375875596688700310529178917852699011036132552717873325860035305279163285055145815711154637596881378025633051709000352124325146764669695132863699543120650720649434687778233861809177574530979906204490649592238743011758765047147434199601228999767843252701858760602664395985348877198035693321878502817118144044339671412868613,
  127973939777824528231891045844654569719528631019083406528980461912007765703073475608683216522661575794026713831399300704196205497115218256043881151420420337940954964347846236459898304139557141284879051857263723413492752826802823975131156336046303326232725648863351476262446654835989913480575411441739717664584796475064837074224647,
  113283948701353905144316576888567994439740575173417321795828207158610377653200682918443681689773551792238252841364492622635670469894429555775882851010564110905912778140485735693684214007629377265217691699136806895677186625619637357957148043779329869896306592642791448092882630192871940926701797686952385215759286915174958252000258,
  114786618609104079396493013540521035644834497389232656993283793822037983331598516254411092376826359429366558100822213732957954951087767016543653856556878751912762377603505189172117398271104689368794613238713287767940043635548678374587724847125621182122128015939527969017051682440053152429719081608346645501059849489666063349417475,
  128051657498712632873123539906257212577287737139907563526786979979787488183005914555208653857775911175478661148643931765094441115475210484558562038354489493289197791377655664927838489406783307827385116465257045789624581653850903588212999131156490756983985112775266723431876945204330779807582739133739401058685982493776470008563205,
  113128498213478888784748270047408240681456759946729634971697367201838402582327115486951319067891712323970589301530344398849855999948951454797807735155792489175659566719363646733980585835725684362509576990961147316254059071685763008153750968972693305902561169595689662753381221841254633166462124812852328528481639467719158982214658,
  126626712428206258750434876662672248492309776054572631049666873253246199913410096743564457349398586501786761317374918202416228363003189486810500788906624045784126441778264199968005142915749058887332572914092200675071979880426885650165386080920333630436173070545388168148012840366559287757369575936231200052523169818563818524542467,
  114527545306548518176658657752774658615529241908468227490229870428046649183154769197429562900985532419609672006397437556220539936668875883263823343036324593108069858864641346700336635434931885828177649635332193894594972848900932266915368171549266494900942292085231689123368762708380556179620884062449203255334087382524256393201157,
  87997467527331411223397607099904089293130752272409654134984270456104729032498671363307391746181489242831398352055174269272532820905214690487290546151017886871036414769501188380261653517903659723187568082484836837884125224756297538232665059716915516925536559016976233953056287264938662032830918108088620290532214370430219492492290,
  113232131352556877595659774484668008209614811611011115123182950160031136710216289162184637325724527489187570290462832181977114769210710053767894157542853341219289316418892692344492731005197912060691571520099532569695329565255106704521967851594231978825636718003134448703720965743655750884069544069690558268678881600012428207949315,
  115071619167037958316113359823503297439247701110105325634582724986841408031698377938336229928508107867308744426297896298701908602114931045467105125892841928202414915073433972925662131768555680510650573354812877491179127430071172002732564022223102643982303440616335522242599504380510453416034632175392809546678773904256694346744834,
  113050774167013655603381452717190654670427309496236451022212607627476780734174732929633281721168326086497277983342503227534848287813840958109904669821670657669045419098048737031400753401753672930203076577909822674578855994645453882887452670874858341070836690017428014745312470809698030067347712035580011684687660554063391775491587,
  113543025957656872654923998787120675699694309741198218153516112187715740240559473317544607813479272337464024550085943565548485102377641919961817042891988751573919724712317893130991320330757849496876018129751229592585367837188131983916705580551946169785464968570307439651903268164030536925792761289846655249145897181429352641758725,
  113517112934628719049952707505815919890791350394628195864874648000407399589938081910200676536861210584491491381489699302020980801260889788227332105341501268297090317988268521191951881471785946702817666265745302389724263484134296307531485890438776907492241279632063940569382202797782390549614310203351903391753034270558336802063362,
  88696976830682850823950257462576864245432092236300410553128092014261209136765483083257077930964164877385500580372429838715456641176900595711269538346095534354170277770755236373925855253597523376029478608932479017548459447468649755254924892026253835659531570672686869794927335818951391486387217993861216337068691926610266913408515,
  88256550318071688442524265293990540939180596159334000693580325737802146216313430003807327408981340933914609831276948779192195683237363422932417487763492225455790421236888329710360874397508762715203187764129343921791227790591605583497506673756362023725474659815134398593808544291134985986176732016937083081173012847774813751969285,
  126963519265484147946753139715378914273824189855676013918487632539892486833265810497582958204757303759260685324844045455369923601633579208787658610845373601560508919300453702552184984371461781879928412085550039976009667464111237869615620125886482844455492381715328463001295674488757010988322378550175573273370703668040407676519943,
  88696976830755242137494362429558172901316620750946848271145540347755136139257415203984240843692021631199777654675778283653759840374511403421259779093791532365115426631067643016159347637234617074606435120510785185250939854585613672941629997472503715549906127900984174132505140758485339072202807397312364973465170060411130618676226,
  88334275155532653665252325055346741315467249632161469871228334765117958862443376973935467475989194184532758555781789567190862754140594675493048844724228169472800437848091795996352558587338817814674408114443280960567266429565981422467479136931967592255376858568116052467704160121921273355330894084788803712842745983390810626164227,
  128051650383297955993169912374618012049128308027590174633124753976036900866002267992939196652755357478602192434003392868325652149857648029940101735616644777776049831871621142139832852065257090560236802973984207726077590766058060582378932463393179791504550386135281857919962699930135536993324493843719450061941691185786593690682370,
  113154405724727540053209787738147361525615226357498255822261192432056135220574155922181232871077330278632989244648296582240326605522209353869636832039751694921235678208095445213650601766054443837512684389149503776395210016849201158438615218183465283890630625587694792417284523513964696795735189606688731901255540411794247951549955,
  114864350562341636095636806323238855485630297381007332438436823147995972562398509618709932490466114026039097761583275090554757190506438855867453223658736089845072633126779496227403532034151044188154657509934842306005309538592056531830828926069099397922431557778449488704200097908585054184904296025742137026131418174157984012731909,
  126263663653886555690229370893604775610597594693248495275536143173848064934069411138817269389213065638482831903397286802215161251778670843641395024549191708895936134974144178571424521127116116643209539409210226549854984920816010854695374336725153003453652006408662749880257064518773686377641693952311853221695592030087283183289863,
  88386086969675213027704935749326986935337947109407584208037735283616919450508616887660788097905617837643368635318062970951330788968250014666512844450028569058539261642137515514544613207641701254867013472336936679012214059654568216257048871747398346438333486059137838009335111050639463921463522447251233546674952917398390980379650,
  113620755538559407445191270612060949210262642094320267221808586046736817742999825448106945392651751956843024347280203879367246078002408422377978162640362423658352570745671787798011884558514307549334388562820993073853696636995059113462960397993755339004784879095153702103882947214318285259955274901435169037014823661207510577415683,
  114449813353383339536622546345863865661264738013415099984477391098496907563004395263714090450897192421606665016244976380580427268968882035562633058084410336586551519893390874413849955678979009973859751361034038514100839041371148923788589164891509968076392634076508993764207272637540937371650692378334402560115062525076204729828869,
  112998212831785535317868121362458405098117387665567382059264308207187794431196648178656936386590612466995180416360128109971982124577579541015035050513129763102324468571273794013236290145303944256219504086193888745536179378434097395786695260900949446137041731033530985820088976859540876671920165918072062861176423968801281500874247,
  113153664878126285041395626870586858151510047548857054239451025384048936818351823953122560931899653339922732001529474317615767586685954182225306753885327748899362809672740675964367611382118326189464907398841437099371230829435965270189010063473879312964558383234317158158154672944297823255408054820503052786882209387255171742860817,
  88023373434366498193158583318267680424686036125421337943317267126637439601670858484730802086886250502396922943140839657929005449963388806062916909804138667439266868857931544197419077083542635970234140192388727024859427335170992448800055820118397136126360778614801112855012777870692376739330398757565429945601158256009645123798018,
  75431950591721840268465370016556134433184742150301827927217264115294868036719970303174724098586528115979839711278889165973601475706516891126777294672471949433236056826808376449623683983180360853842355391531868756542223069192514417038360452458822552172736992745597902912112848315707215285854332082136567359514262954055947497079810,
  87608844131963374037812136082647625209863900983124668832740183375763961500127444903501776239477494725515170455475254756253567906544237076227368836985408363084503387055497796712893297184797413915731922253528600396522193529055342623021845309512330052495739018816166508169530965598387569758191844126674368112192202395692177060693507,
  126497170231742410291349248493434227923170229614988167272949464747303792131234227501232940404763821307003098078374218315882073874409542403493558515313923677221643193670090991543352531237291338098752641849571928855480668792554648429718901562932232881358924811138236015805081542722526233920017280198892797506524826121324051373983237,
  86987035155338916688455762621665745468398616504463731673239734972904534442342342487251472473584953475051016091064195249314801763545152477827582738657054269971317641450262817304261035574700318949613770304458377523434008654235825096856941228655856065208329274331383808361650557319282521882061197621335421444321249955711747344664071,
  88023377387825052738429942614263440515285424136575448616914317030015995565364994388879753953361926109102710074284756842884920688153854912944208039430203662083037336946250086192339849566381697621189482022319819166531273836101122520286296261811464169861780477356718258157038359512239021690774941525761706666066906321133130816062987,
  115071616795281323952926410154216660721980950390700572066170605555929193783928505678313130910828945996375380570694187528586558728994559680676282776640316512360099178617110006054608949396093625941998820624875761487372510426496130163877476324090760582161786056684871854800433746205223777440449306190601811230739536512817434127074306,
  88386079853681447610297314244068537280256231898493987433622526616238172057160511500635933867770086897437371792434759516997912790722135166280612703398428381620403905560954739329452077994156045791844461343470423454536548155706932709473789239871581303873825659078130807650063646695068407240850307310103739273305386069621198553187330,
  114553444097517443976266304051580335405536435211985262842642611897445358449700057218348616625260666329113183173221006170683808589309045866019789819921196949595773180843298406029828444684494311987816895044389469906374146799625794882090461718184843597296531448267171431290522209756922034204432315322152677494283475434542901097563651,
  114993894329794153780075569308466571281669035447946203210940819477363454581362608677650880691966543760383235239737751964518005561011631621407016710681272439402004817159144214475078746398184476993944904697335163339416333422101329157531420245045945815555592104478883359059182171448602013155198463894658984203160012328086497369753093,
  88386086969675206400419303250389993826065137720286978272740298532843884290692894374355320106145042116458467788334017554063576006087798876015197478675516447823011459448977458388689524473838124370532540571161116260702043487635729556217398098075330061908589663220114296874555528880014409577646703948100631405505993189842552776524802,
  88334272783607115809283267068896774375898020629847719861567658364255315332077313576040426574249594991195341172849602332747466410585515152482787267444807684513662426849018035755851207586960450530462375011984128247284260793981628279449428288041944632739343678996882351171109622318955134186398090605033746902923060861709026473641475,
  113672564981090109917716254301887884970468925767114651630391970803070874861351296351845013856424980003480852580388848522298243168261270084765995998109719434610848759996658498125096917391009489973907147080719545122942242177703636407562924429641805206537743318502452049138611814000554277044874718705426101645548603592509018920354818,
  88774711155966600512767324825268430659349008057056886441197695301185954487205607752470286498883609728820041489564329916047837634630487230363272854468171428590136369218104927100902576593878266314580102482395922652641260689842521257999174294297211313152583894030137348074007114202567127095064945364057855671609503003838509645792771,
  88567446504584063465314833482791084411192170010775411288663258416656386643167721030949234972225823500446549083130341902148326864979698917905152621073455771191281689003008815401438854212686658402636831809445358362971423004206909442764092042667876827391142686078884637198097061450227882242584357087129510014573361328722329991677445,
  87867921388122256966968812861921788931962288584264047731277393169520744602170694563483079234051986620673783707572645675298381942615907052932403875569008149027083340016010986429188903763018035255713441167642509386605332592593863242749056399343134087319749554746262094689851421275924217770516948653033599563408915008655323297973250,
  86753865377614272477861998118502838502040325575878914630927213758452380053771125174169574460287478235036589070980723129097707591878075229585063264036187446147109738734303836507643108965281631776318278433742649161435453019293696830974866652700651592153530386958014069306991520890359936616849071250256992323887705205963152159049219,
  88178822318413328905355841172875245086915004737249409161164832484351722412516403456088500394641252179173338374150173312160308014180540316979059357556620110845231699595629355898432956064422475244216500166974337552824291157676259264953889052223143325600239852099660393612287793078840986405427701961201995626044968742261191122191877,
  113517122422451499098997339273479707969721136727717241899721727375061753869355510875472469172549692125940936340888034060852444255692555468610590793192855969478481367735390110950907268972992818974956947561914862734906780813972717654305897294314719668324729389891010069486023090815174775386152251577371049478187186498649840184362503,
  86598418075317627978060643146205035848945261691418993692609573302633066115094539212822591824435873204215283005683853332439891040710848659078494072520681171297297723225243025619037873444862708868978255674965292153050490065734252745540957979672012108997617047810434002474011668747142829742102104397690922957559798440294360814289922,
  87557028364434638925710727545315054843606378166877023437144761803357393765159727634036550623212575715692134455175063839851034742277761988378906637766558933750452053877462462666102824706914898098998304441617677613501890611238505617209672779135784654509821252058129295586696150247741207312193508719844723832680302284615241949349379,
  88567435435059354398299312311062564581120318838369801169230215982537198282995554367706806427772215479921787740340275306681805748317717021220183543245754328635134406130400473800163679601101368965486098052889722832614577294156459121980810908192850840120641396566576276677649042565074958430972867789916994912335739272994165862073346,
  75069233103244108161910228713796061893559184192435540732770616450599868335006034155312814449116471052815213273778478767767419003809720568551723044062766793200347633553142740792637752925760991051248256523825397654722120344591060340567840572639996345223187982530800212952397473217211754311698578915232221738669508963635236664607746,
  87608844131915114634831222454797818326982459055988245079173198660800245419158368260616411578102516182735746819136701354260170777621159320221154789276625837650005587927871908740891013969980544852771023215227768340819101471200938148641858030099757757866093652845172045022009265444864050404831052128906860262068616285384933237753347,
  113050047574573763402571843986720386383216831093328611256921056648478279072762905558001145055120091394388038873118830234259745673821078248913669042656313615026341408966081018057128734044837711322783435324975533691085607405784940495970763322995427870701269668637598627498379800813316181294752034794997783625512379041008402653414402,
  75457862033410704741919421310143501991214656126871389552400764789890806841414098557607914732667023540362322481361999374185036645968802339165327403315804722407289386767838621612596109873497766568278775887933975734016378496934497562179018358856503548297994646172711341806532502611313040771990108828414539144238914796083046514918915,
  87375668829549913035357888569683266443204201709899663174682138412919641198062042456503151857498604720755398563455022831919828060245088246663020434766106686950481099423495935759749636493803528074658205124525063968348155203039084132312548842064160142261274376954966781508602872896941683724186146139863627955819986394551691325572613,
  113128495842180698133058784356283739448682324044187722139705524818753043949327055803264894720064247827780414206371968187466232160489364359987850148157430321724448610035637773034965338167002190649548598625642716227955531068423249720648505491676057666946215929098666774428054064616530598101264603123764951028891609138640306345182727,
  86520695610120011277889703582666470087386646846537884160977862597861435940933403326790773449603549373840449768781162711645356332042865477154717565357825891604267515440630411825667059510422417526812380122016235576200760439789439155920522325380657713137826352901590941534018036977793425060708601725305592618378448529120738838939149,
  87919736364944806147262504638316590172363713905727058530522595410479282981820430148874088364957037690437765652593744955204607555344401713532598122697468726668019284446047609385809580876351001710201363263201317834829960476328624679115653313403650482183138222989637704106400053016918406153820945429658227838427531371606409386427915,
  87479294829857078849792649719763499850745390662719666989252310350035657370812721573753883263058333423021318660588820511380613452214135174569650981106065202424540373195771611363622118997518099493449497886697651910958501922573681572604381531570882200332368466386202689757810256512506838824844521290935583643221420466476539615544322,
  75976024452380181691606964085575243271394274359376669199829400352172540706363176478378011377832991504487776169332480685418983098309761375162394816265125133608446180813792453727761868451201278727197288402658941689553197077158758336418264955346182782167455724163966855641536921185075540554165570335319454978489268616346159450523139,
  86909318224795377925915438829455108157393203567546356694141567446803440690570679920216707723575864954211143990991776234792710019098473364168364259062625442597079469507560740884779034815703269418926332133495241316731791903510956373607133989502340326430574674105625467282715822411448225230531674365764917505791505913579637603599877,
  113050035715211507468407231870514133432104778770192591590502383124454606476822626407715008952418865154426692852910782383960012252616529373011425797217149978102739379185183316532003193482237342775561088998153733980256990779988126820547622453682662658899780086989265604396498813468728948570261953946100790258701013191801687937484295,
  75846482266315921632622578975460986931534288957353824440090610745106408150686698745162567993769671035542096836759799715679458199865806448119808340564513568054882057224955388146682388943520492794926362741448249687674593318969079204730340897001729727685514761829092249229280843149480044165806655659588518268735805349549925894947842,
  87246126643413263135634439499426692378982972226686884773891642638029979917086131739751947226996878799296695544463131413082999754206243075198866796501445910412947915518700128030029047391240184206562819723599093963900817302839687625465418355140978963059550912683163970474566312934512884007426213603674219710271384394548557151307267,
  89344688551734480005168595859613254733543207274696310396898322162115191847727253997206276059612662178902890795943725759071468195585672982421943282245567693192133285653742438867180293919163626265080941018634716397028883565858349522800936545252539636959830094563342888814089458042438639413117618759547842175201629248097842297472002,
  75457857289511368891384384926133821091714741647850540132627145053491553302511542228111634708145266387155074067640531498525735505373399476137721105676185503162233230301285162281747767280693339519094733644933016246151021666847730812643876718064598488238939681737605078077866342896366343281637672426245293914834158558648206855734787,
  88463809434969350743202579715971250573206051937423962002623037038497488298530896660723518234756025216142851658537969683019115485822924981793380155171808660888266251550580682200624823301274566167173602588180078979669412710358500847941609441836470574079461478284996940914045734621133494668981129481928574227852638477990119657211397,
  88256550318216456342460891152040749662415255791868430381684222593359089423587802249591581096162656358260048535868562486849631810773023498418953472077834852545351329264903368273455594675587489497798583430475293402845064095161582722995260629246466362994623188511781355269409879558694919182130907281190560887047983863680949121549831,
  86753867759601295742351282071638849546252829950177936642181237295097094065278841660273231657091188329739137275695275707274157006545593276064407374475680272695562802368318647647532444149371209771139788473926445073078877872206263203071651511143086127140926562750257464769120475982874425452341924385634690896232618911501994640704514,
  87557021248440877926605893127953880998601994682836016716032119994636550429309909028950673550601963155053540358566949627581792242311390065726127864899582142886694616308706570189397320776558179234921173183165101415517169672156474028351863126335750087166344127552702713109499757113294097567310031765552370541746426427456954795656707,
  87867916643957517226224842778820270549052579534150150083864373372288821058094299177524874269214776301891819053543996650629665075078050496810560730700060313948926670470147821196905310340963417722641456409736918931070772118156421648619574969042028795434115315047218448099409277449786073605156761762868005454274556572445724006056962,
  75121048870845233851288055900604563968143783718163837496788892976761542522050925790116616751569100103352058814815918256586334347522115870143907388028448767914511506400050400892848217545250005483298471538177118053224554165881190128527348615606401576575723159447474701175627047026064450743285869923812216981459142343927482177259011,
  87090676968829146302578722501319537005592694570184254936311325720257070710229089815267723267677855247396701684500542914827402154043305220059245575415240317501190739399220805504032221476397441916922574241792245228173535648678176129777305545798469017318875115539184543630789684442512598767537205371671826771701289301141840198141445,
  75976011801491343964157574140932260916766562994393757900824113789050811121543203973197852014108251529804779051516204614793316169715835014808264688093958553308057072122808193603244310448052833793710141923110489433138991102468119791996202280037572463112395350106114667441087149280015619370791526377491863187922429787701700800513026,
  75121051242770767288819497756955595855140001116063448398399737236362818081163196366707244406519476774514838401209449814156607280371075353514177553226400213466240283645691408192114685061688473842664238558586412578149373606794297237656818979065977030384178954079030785201499696639236389089259838588597294213036854290951280479602179,
  86753870922064412043991968301696097961188269063296836339393063295235554711831003623773025246564758295622401935242128870421917189156452993374524711970321560471211618941575796931103237014444578094188847741616709548776692928097085348176761891628637274946275740739123724014445236461032671469371964223283473005168431695971744752174597,
  89189248364997292803943086186442245144514113123995077641897163934209653161371112110986838370885992373537218644848986786293327010457699190085914289275367261208542341574819823857063194430075318630943570721557255035964958955071808470370854524277223943971389615226617680068130219755814973832945450458565823858601842965364995921446407,
  75535586870726887337581726528634825087535388114314527146465194286874002167767757900913598591963334547245898044746579359128199146226123374693758220936060894866636991796247094579199672550575083625681434270851923995793277228811075403764323062193833371757301165516820561442303885904021599584705959550264977321543355871460635337262611,
  87531116131991332799031222010387656163335413063684649073476805174258826307378128816531561901779220416901239523524531230632211797418865047952107716733937376927066128311646806199550554189192391740998030158348090069809719086746090697291905341652212911047002650449777803023482055615003626952676570103254117573779500750644005655053835,
  88567444923099295133337619579505088376369344403420712110382240169324291306032059375496326354264481605748304498700893391099566037942599281112800176242438485650534372635509415649186309970726139416203765335437500299739055442665478313491058324375417367674439125082586373106126154400515147414180702488319156909053993005860369394467842,
  75846477522271816409188563860925739246602865742928988198678037117289490358385786653613064268286042072284916955296647781259891010587212329053466719337000439686367721237737303375009216922398199803628457653227218030848755666493541107366945663320102497082948574777403666341416583555698414851807402423803534012725615680510245258494978,
  87997465945991418891694889769112742720381626957905340425404023116049173029451226939550690532407327740630789708341358273965128492799125466412949256808327935765393912669458442092135718848529455872685638578308930800433528045506595941321008165258240894590973951811357536833485360160146572947822411454084986538378542722078673117283843,
  88023366318589889044340704337538243845904266437573171310990403963233140237506072088315328473135902969635815985522505527345628383306423729497859405906329999376306816447583679509813239079458056150848151961881384541229991167313033609044297606091283724934165431548820172415216232497560966656551184907742183566617456873412788540900869,
  75924204731489407158655311666694809050414730088105125956545237727893453811154109245669624534369106003412214277906907950448398728653525058516114755420932835068805689436736708495860776979053408018256471649704348481202603456464144637109554490689353657216345424318497322808383143935609149438083833782860397343759832652394271708513799,
  87168400224950111830095685023315586721757686806330294459142485752968905904394374607718018612417991013303184995028292975955565516190645024099138202213955918899939773929837413764754130236113420311076183876942324021817174751401845995319640565295815586112785213034269904628867508115631867591426765978049857675895046911501923104032267,
  88256550318071684760399287410506343136609295868471779080843840950986824423516831672415498255182152806097876919100281813803912125220039815021673663928394919937683802407216707054976409088427918604697709620231739948130442054061671505877397712416655115044669527711810092027082949343359490068833917595121642673262368080073639302956555,
  75691031801242774400058717923134600030019062674736301828350006562779970790038219254800072097221056812813701913934760006879573370402757347051317068525085828681072033532982401895560027592542398651372936632399394357853378205371649303546075322724607583386707948500697653925384985324711576770111451059063807301880239080987425122715149,
  87608841759917192092693577342414531996079891121748062514710164019249205181760415919201618928081462374087781426145712520252026139337649917704290170074129165132536942048471023674116564922703458184742176196280325182604298911140658765211074325954593881074415404186911547429278225603626784043329946636211040693808398270374732645697041,
  76209198172874558879766311365130010721225644357025346930362104166046709930881321220149911889980760564406049668522583016630645703694034912791380486089931035817724679575046686052907068716530176489211707126421491873128100012826547639597699703559150697213587267029505790161124097743019776600397808543566273471511027441923786281682449,
  75898301986941270921444910361645103672368499480786284470381302295930059018738086263649200293379796009272803394468586069565186644932958127311338415970841782016113974084257206796969922570003005302967324608232331614604039834608415485456920634582383828328874558293666374309661779891426046644270900033579077498281848734125570868741122,
  87168404178215636126592212581394659290209759479730644455168090115300193158833925109840728337531862079318626152147906008606857545752743628886464752327590202267444680655831294118201864772720755783982626230794507450195615141052342976545814277251457628810482987055283863128560787084452476836665574178700041291785912778040868088808963,
  87867919016148468544534508135301690607110511324573892586636247540436532778688463251127195110808107398894234445760689238607878679031754430588907091595455068876963805754139060100066651461334117870306748109070484878425958232114255267622620087238711231158032451464848970702936108283033546481995897253688293283503623152969726867244549,
  75121051242770768025154606482367561813496688802735172193596732081835976191562733319392242053376914619686536129230237281893312000793604514734656792783670116475689376640914700798455185049724874947426814089125423750113241115557758768090432798426476535197856225236837305016899012509079179121693974222198934385926979398953377969964034,
  86702053573340464282609775022559222016666136308023462146141885054220418034051610171403862807522747226556012066212379095900681011096971439238520919781898966428105578758177360942964295105874763805441584421702108892079871442647706812106520314338683082700261915845360238687689688029769424408333950457255512813963571930199994296862211,
  89189243621122085181823802380837373541949801202755843479312934429728236291771362117678059772962159956703981171987403492325979391211530791279548889172493841349320451717279884463212004950143781174433203945409051640264102012968486560229618057006501445422773729400504976419762400539877829525606937207068286116981196219411006451189253,
  75276502498574233100381515856584598087279456730323079168728244996476060314353270329064769016518660473763635367879676894581797385495193194995836257510045444657888385346514527023008687862665493823204427147385310419895843896193921349665036635178394975323279691921483681784868912128174445488784359987641832742006874826516429038585351,
  88386092504353115815035126808411954415347524327631337462136077625760012054596414076628500724916575520770214957528875710115654299905426158661156195284252849944334241671542167144080676432246601423268083227860743694984951824840238078129009068332313086598899895463400328545997330628250908583914941398283622231797074071855185400596015,
  89344688551734491050667123245927773229272425267288103141629986653689160989372362309389617586711133651779933291855633204170891538738833218718392853680485258998048324576284767805291674128522125217423025915265027304451368859634225538305731565120598065048011668990026898247533885470829980464203773885070399223568895165938345370289154,
  76442366360042239131248528431793152131455579007044048568187557065219828178218108993785155827448219428368480797173974953682442713844496516913420924026363219783579734649016895578496706812101563034234407221687492926909863281877549659673079858344535968887561379398479006481932675258830518693651148643201699010166397291360942635255299,
  87634751620241931587771320824809801101433878882803484993129174709694330780553129387697912689950981497658703871082113332863352238693701145833568199412217881580307811144840888709192605128090958537873961424074148356646954788736131833857891713321758267598068382518378787308970016891951542635347778554183727339156928823206417368647173,
  88567442550691183128494960495491724287263556684203437967123822247132186242650049801707631595569568126923061191564289880779251219642018434901347071868815039084221006624905295859843809056989472266096813295987466457611804960010746852855496976435722442315500328276230878381607664660468953807582290708764458107778288728498922473096194,
  76546000266928730613969522399863140941115953929510756028559467098672205585705454685510656245733096032762533935925692994755158563900930141553501130765181380495931596203024459025604234116781263432879767589671844552631043514944386681758457796857926355217479563742648512598944883698772291555346657202208607190404024281028987963672067,
  87479297201879136984281392485356032333986581056465648418246038626631346120718128845125035639391818448772275339460856966780229537576995558250282279658161437422626781708835541127738570440708941566069540859692450820142084928792287063620667055415505371341689048296193656515836140367511355123039680964591341228817197281389877477606917,
  86702048829464987898692913424916984362358298830151420404112469096305082598736189907930261643169841497524092956139466945740928478142541770530115312756632049855541799154967586038845876770697708899930502160637142770077952754357162004569152134662360907723393649953471829018910144230334036810237491092027147714794774585315573306196994,
  75898297243138462713185136558754983893328605200914368997405257676253609575334239757241375156286774470812982696114430413599340362685712911857765920300524820820325094178046126418292450576986543750638993576226455331904587953301427765006265695778847509953558532807540092969719403892243911099733823405092726164562890903648659413500930,
  86779779991827737926242958444653870140888671915485077097028312940981772099276662232077413552002726139266552918153955390768086939124189348492464262723116354834626018809392579668750517174994298444060543610487786107170501754598863207075349211060255187360411868024003094603380264774024738722440328392767889099255841020346653514827267,
  88800624178633509586651788406223169416010316980453408604077426957298299408644561397300763417299666627334231991632479732556914597549004372842797392051267922869609717161895217950968875609258148075542489209269687398436911340205287120270014191635082282020668139656924523353958085011928833757121644242203043001335586589085595729102341,
  75198771336115241128802835149994627493752097096931911986764626950245133006756170206944008647424469245110365090843251004539460189014855482061368442595619098735361022357098883107229344994282849622422299612493168542630565416244635629966127804243260930781882049213361185839186877905384846093703692888416510439053892513600195686269954,
  87142495108452311717460861115596152932090800550547060667114860819184997707295584263112020955640190858320135214762068576539295146371267381917157907711877421074046569639050310756645135549469858683181763369679395924410749230590942934403474487244132388746347558672630107963956137804273566357481073206603026481938889441463910550308355,
  88023366318300332617421530652234304544869177643629478191677266315938493415471462727790244494408054841924541715319029778299424122985092893838890864601994843665527535827704802534414892407343283710529420353998613289980562995150741062424186162112603370775979944375532419001942005231708956373310546108626570509320005736262039417226757,
  75846476731806916447303743831131932737888651433854465933653635105584657990755724593029360704572458749485047161269024123815031207410191991650740800903525014092505766802505075690052361905971865416106775101436395103034399150518421855239169265290097113685616648552641148466574090305389646152849909577426667849277581293879978564683271,
  88256544783635074570772013824709589830055215495343707526681921505416410097131219675277073310309514110575083259881549309602110805311329440418210022264043004398296487121838368671215483335799718880714110113065225788361764107843174070057416900805320380764392413842591481258384759263443223873573726861824942876575084682417821801219601,
  76442375056941686552027394472883205977936747193766928028695140357369736557193477614791321114413320069261473407213907741649752544673002309135935713582247001865314913557211835032731887682825175915576274451342676951707445905245673238495173734002394312326173825509581695421666292749735369534610433030689731856083145625376290354070530,
  75198776079942184929413696311030897593685085272832052767824010237367525218296005855344270876987489073382542906308952886237691820107280519775195858783631003830240267557864974852381382491213427677089802947094148381922025421742935620648972619127895082463603366603298074875420705238641334100216503718611870555466099100153554468767235,
  86753863806311657944343393603176012300471351367191525961289291101705831862192955908982238789213739188222642249983677432844310698287133180578458615186702924527103015984639134484212375457130548813373410823552772197011548548419461989979587309852054891311300650052353580543063247153102417682892823047510138019238695190700865840973317,
  86702046448587876414168946751733499542684135748564913414993913990722733717415124043980897439140633763715582267044538284891599000275198268120962664258120282691819548699002066506901958998042779538251764592467719174993919650671404922577184248523476140034225997311038875607045614497723444559469313589117049297762110383743715326002178,
  75431949801015651391227328896722341024702294096923558489304945560001182923678976379795093549158710242244704905267372483145224709496696049552136060571925799997360223923496879987743109963466116974461521098265171194309592101348883427976923682380878491533687350323546319414986612125296451006209405426272318868147350048883868185495043,
  86831594968770923104673862089495140087251135160915592071031185471716091556794165119419591314441207738782660055532712177131300500167873534848333226859696236595803793623793438240377314122305707257293075829681973066888771770127796061123178728708360149191208146521438677606782139061438771285125869695845319836580759597398217424471557,
  76597810499876064072435262541253923388278949255739852585691919907547519106780439928507778123768265918520000099125871735548970556635864245882816003614618931252665165814429310758946369805206978692788790934228587487804045013484379464549263884774799863859001095059782585758552976305012764811793258752490792163295544875194360401200130,
  74913783428804775428657899953514992359619132248818117280298198294755779043096225752368060986979570047649840470933008745454876039400509880291420257890095516690060502994982406839311101192759104682984749113259705690784899467703519925422405216223021046884157866280669546408561152280357810853399542698179813020692985627843124571243522,
  86831593387503320613979872289332160049683930051973025644590217132131704679015342616680782164147375734438339448528544304621240944836027670358561704716500290138616450815510162855074949028362104413039471320399321087613030904178393324706347559960571153711770182348288277843651903273937049715534343512595024955001572174713783954081283,
  88800612319126484279430890494967197599190587773537491657878535526337025849190756525151136729275983840699031517278831515195187161225017347187339961491464360818305754481055810164571646839537755758723991076091851877665015336452807608245124428183778959247479385834885172448733293499955553904389524716793685907227547666067057610556933,
  75302412358898972595504203039070792133807221149023811242716346419729694781982805872397938964751773107119429805598964449041010884304553455822062492988190044565964548781776936771454468989140992145816210451280113826916261170021591518164102250452442633635094807229770134983487885170955646832606948444632092565786646281165378832008194,
  86598420457039245143335668603957614419562035889223307127485544877112176645639430467014799195858646588385895901183676989063246963289694133191912508594752660813934959183097658958373945747447444338853924201433759450657899195731732909025478948437416994421317910111512196600404415867937984344918394533263538081909738539723573269202435,
  87246122689882038933406579768039767042239345999801082169251304181524676689959269536919983525238033853612880368117174409530800560487244022062892970022857066936383282619043688873397429939515990688828161298507518411540076089948129839225499118896549257181990389723044367274640576523566134194736251180224536475709903693149373456549381,
  74758334544806203383376108515330066619545774128651211839959971475608622289181849101870485258587365433810014371333199900213359951124537292415942124283725900939573931394315055384309996502339927952379607851987675394107502913223428760879626850113304878559117954363200829749587487731128576006855572299968106550052417649295969139000322,
  86468879052584829487622515837242293794569962024828358049254587223998559422080505855323165168804813192783669941903090977299582453197521947850273785177666199816618094561312668236415865217052912016502189285861280758611478793428292115808820685504299669008006173022824677796823589814568556289044966363825540437627688790356996387276291,
  75276500126455661314029506970528930953396592212195621901446840873826234613124002614869976177099288848433346798697821716465425120050319387841271579939772544770162364821611860566706966907726301667769762435698880323161080989891392205653554412944693015833480279542126497793218302890683915669687430655071837570344521973145680610493442,
  74421530079550359067020251149538690390024268181727534120899313339658935060179430353272505037495166998126208020590678376237702351871346591939842825547729580982588890092557633564103495482224013885736711655682430052024954236286491619983821519702033361990385249420400894379071182124675317001932847090038481024728639412850610386600962,
  76934625243853911981027821864954064495147893735889883604203951246488482844074779123934940184779083866694907604654841667579119783724840967291670697511064083170696776475881817760793895491399672153025968517470222476004053093630811350389042243307509561898064400917235967639625374739877543900295506345966351401752892153484168592000515,
  74732421521946237552585513707424084043962259784090290810057650447158070571797942802604012923814212699210882401964538648558069701327476063710519946397711394416190246224251704044885692785972594135678878825520693392353226975829642047278245879055500626263915304319210580113983840246502641012569778119143850615118042524041659329775109,
  74991511428607910966055875574895809171445275989143569182013325403085168894105678837383148828887463666989538736518281685829493173674983053249829934997671282468732799671569986753436856118332006769946884447795464349098890277448418131406162495910060837537870199610064611489884791892010931525945070145805797036815268784015921360832007,
  76623730638536756235567693928038850161111736219493241007543037447588170708498498148624535800694729129191453537452838881995969533500052843449369360836946255415537075834876704472295758584742478443672693961787467059384154020108264140001046920026254752930701383505786383373460153984542381206409495102264963085647949852447481994839563,
  73722005753481069297195551105981030712996900975565565926919523701890726360518249299382978439508607741811017206687687666522688387667139656655185126190476333613202752494054653895274873053158319894453535696127810762259462261923568802464294556152899175136901508407198631393361944503397126637081870906645812382500316989320829262530059,
  73437014683780167272203393907759291168335081823843293945328797295155043663645819197787635279074941893751546387992145069910061533882904144399787427464273319415995061746491451475036814348859849252970422466995773942336843224040073302635796553217696541371071915294277769770522759554469318454740738481128506405504230109846923102290946,
  75457850964030765047892762153608508649557992361477686056557025566271130604399287752333971670229887553130257366469204942263276566050181630383467445373538432402590056402742736203433944575678048268406108094357753674387149937523060701210245698466656152324057740808506502149067594232336296336200034577836619476209834175246729612920323,
  88023373434366491565468455455188342463699145414600367235310344628665835004742437734430118146249018960816393724989621516530909382666369865712211156620069890702176720332601963937224906288007168671779383353041053978305133989157642563548464554624573705452260474934985942107548382964923291699786434760124416130609127064239801616598533,
  74369714311900985756315372332343506471658728127511813731028834669112665698283028723244222876429151566898689339204322798442396518908156450115859601770702707204273321830591832476210229925657729409702825206228964905018446081211491761263012940699462998753862919430292068114123102099618317173856669564442156641075824354918937861391879,
  86520695619867836338785232203052679744016334147988292762344165576960605017502963551248130990090393895192083221049974047902403668193594609999398762785736489427422723054603884927595306231850541378049948131361071177138235006888570808747954406584595892456016514414229205440673921815059675042968268947678950762443729678645043030951447,
  86390871959194357898817604871580265461818687456486428721447623181695649724446800580805701326994759376809687730490223949970088005341832275874530791263216080220253873542211500292741903003458415283088868746632931956820392659116409713802173846061293791387129636621058950115889800823221216000705121107784726952237430026475728206660610,
  74421522172922794613630519435381465303513718547560283617173495062518535466725378604573442063846083314089782943613731964569379786662177357263314219690229924043471109517229995277727597419575492903190386163799522164999378087795379203460968767160040042226710354231341067504666341972877352374476026188952836279479775950211631934440450,
  86468880634214356883290348166917144345776164250819731792767807333160016082769063692683175538360448500113448066501517039685215214238413859390847770414877628813469568472785107826722258274011853270771235147686299460666081154705211842006328753230163878939925026434644321873312223360046797602158931318940247998432489207504852408763907,
  76053736639169474291743868052272039288875701197342027349736547601701544002627842067487245895100561057326416793190214813813916082357486737790680390340560750754432917863018803585606061159991642699860699974469600344133865171134837813441540063793970519797300276475586248419149112370498832326700540443086733250005457250350807233233922,
  74913784219076636305611762727788805830339825178151416771754455475299608336476794105977239236534446555161648086196799865509638704783810483862107379198772553073698432806034914718233711412231297379059359613846660321907588511245847196640944558951455722749074959145443256854668353114662215791820818682639945026179347166059471772550659,
  75846482266098752845751727563573908349425646505470031553333224495702700339446912212379040752631265219098748781610249430720623503939547582922833222856083644506078847039392173831392055061538288350096181841910336392495758678061838888324009524790552280439505187759288588991213553329136908263819770414855877285646155347361133796623877,
  75121043335684752496714076201082831575736337867209714855218207206783499576978407442289216488338870755904956014908195956852234871897095638704408237507675548866720161639859600031656643388304067127599390568763729559163939988467680000362934939951397283248830654733153926628516979003871599509984078265323335216318540921434479482078210,
  75535584498680703919658116494577832706009294541014658155281756428282712435350567489536007686625802216308574091767777844221250916848699705698913706932252912460964025879860042577317492676710887985359860028640013926831471155317060504764771843924584880356312741900127544396075370576579823929787316169402709546263936416552398736492035,
  75691030219637364187600242778143464220344379597781241098526195207666279183328966947709235955044721765106538358151920988336744206708374725466242824155941611706650948925229363242509128565128312699943676891838611486027851391051580150259987329249454178279953954715193143656494608231267050356351921050418071128065658155363523367372293,
  50404547464636798400818214405621549566235718100998408868997483552655191422741387783105358290504375258131307246682032503980479211249152655457137685654789297443926585724090156589873787580116469306469148573828094916688840554993423799775545150476119069246324578540745150036394307214977989494688898920523017546931198306110057136489474,
  49912294905895558340180758234722945153386267418741374523039091228198502975983274137936012336941192377741397199910485369028010340730355710697048666066026191298043908701795455303344237631752256116819649132036125759184066249685011916525114877236750955969063467180048863324344240632337076745964533947304346254226008133672746858152962,
  73514739520830294301401410558825184053710903920917205807870207153895108506311552993252604208056739253883871672752289143441822255870282271309905291892825205234421373622532146215257227620275592850844114134696490075569035585573761253084777017545908581615660419717533032015037977119868016446579761896863579098850318293676143621080579,
  75898291708629459736781738133434564370546778863136336342760303967239038167313687779531611421967358421963546172673982033894130498567048679343786353563458865515953431912554446061153583859697137077110518550932963257419626128706432836543981036833473859662730174276892616083665222957690353777260465810000072013524167078690290361665029,
  74421527707576568435648054312917119359228727573117054871325028169991282953124605716985142288640623069293418842926437483687469275951108736274805311782409139524129678034599513289972709510928670055310130982750576059363210607320872169680791934251993770381019505468342686458356708957706968494687248292492525063429006912316224927073799,
  76623718778884957137279859926809070356244675924165413773783750105331854488494763415212180542528055326420455886733438510374517922462897308655648246099139637831045103910012981574095171988174253997648721737732501191769744725533558035383761485438297656156007841948712426157909295459573460360758610923851297890759564358965697068959243,
  75198753941592495003705855393532083197225496333463358255628042124568990391361432736056566669911464637757815224648843507889702821776212466748879119391190456430751725994788657495581203968972087089928672194466271528194035056928306006293616900931820977035677468191849944600744047699855032398234610367334974318224188370836087135176203,
  73255657520892720347441497224116872225640495262877917414942149768719109816843690528895778168691957601591927695310851094017644657037828323196287265085106880429231407786140213761784600577092150956093402520178616149495974595312324101364754310392691422965641082031216124384871696355402521537964730473914732368776478728286923089413122,
  75924204731368749078105041403479492659509626257917455708900729942077448089013511792584892980243833036268765909169783621508398019918811208855851455588658442953987694971626047785799025075726175123220608077663217042100717334436782579386179205846399985264744439558361496366827682010508918687122221699393096685609967659697943555376643,
  75276500126455654687013534614024790740712176311918899330074337083770382196362286164493811297016008567591914375624203761169689854473884109661104785091050261270213459885525015993548142005867704761466761957508803869791531811618127040011504903572860423745952699778181759744071052783018893949582111457658726408478046314357458800378882,
  73722005753625841635277614435929408657388792840716180821972500423937063787248013377485095527112060417467655258206534246551996676982398749815892130671837845953099127318783931808690190577662600002165982394381110302201896782177022620192769009077786901436889210371716321954984207414935145622055468230175947541255690350226174483072515,
  74913779475297959271355357839673182419821904399478765788640728211551424863765252546494420346037240297411488389967092124199763109534491151351208059859473497057010072936971109029157620362129062685004086908741555273798889074369105406520940845130056109213172462700733999214431317177905603881167327017745338807309366446790987251156485,
  74110629939700061070725603227681633723565543970801657920761504191731767079448982377173403172334148844284607351791887521879174639499422053333459166261355420583160379290855563369144717575848076713763935111474149758946341861963806106303408782745849727590390720875073404045114017796528514914998177362645161652074609039913388777636866,
  74369714312045753656544133612003289367714399270070335912291824640047043214147466873326056009478683322242972187546341506877848691003202879142044260734733246941644219829799224416048041380054881237519220846809128668425202460706164452493107826377650275716240834671913918411663385939343508282832660012109782884584184286778972252308995,
  75457858079952141360491934439080229344813328509611483562982118295267033188113336973316075239487602266307081513202381597288691762046196792233098705446217002034099025868875051087276198434154166810231951544801424921634811709839561571217069959026463991783920524805697327565738761089021036454382828328640789263572542860035822006404613,
  73488828869992400595668855852955701440325784846731241043674536088993831870184669181488367614448540728247025983997350175445684402373311567429142020038683875049654815844206947282390487620832739266196376154842852478631964974858233580644635703768456279181723433383494285030073071167349374786097139667256526529767257773376304799188487,
  73644279335186826658447538180123687860933622917870718101905475728480300915943309364866129336926511655195997187365132491092527145315853702053281200153844933667550032743976365735707740472287865657053473624001936492760951288998319974196429956182557311377020503925721270863782833027953941240788401420384611948680471356752187840103426,
  73903363707049927403349932145249362880127619514117066463739806170218692905743669130467491785796025171674234751760216163016947645033192703389679647069397438014938944482319991016081454868379451106612171160560264467392295014093505694021514431333719976047342520465538880807490710784886830922770393866878883375727719131670981403575811,
  76286920638723652485257848181768258735212430034327536635513378677615903139452056323212242866078239827423060260201828034805085979742852559372059352074152327143697723572238459443501640925114272155160441612157478377896224977276669367017206880752007733671553648973870184066386868949662750059345141067546446351305959137164419293152773,
  74032903521405824303085464395343270568044491986815362897913036376690387581919710675885361879909950420282206428764389542039946962596648973740946389807927932789571313547920995181696131652543417459247264580521960978111027379670558982780259342218582650697095908127404493055160070691408593488856851850019477892776376760438356742145543,
  74913760499724775024177405204709569016974293997610297618077806471744314263707077859848325670867843828391537434189325058657490399238209238717335829353835184318212285475603246806984476908019500807114656144733179426703442116916289027615668246689026653444880779615259077867356250831447429290607756992137001672687646537542789392729617,
  73488824126044823750867666064414050120691404236350000650567127958595035207244020287171919115966095535665106751949661852851936617171902207290449670372657381897478279127947337310738963477973165206556248347480703468416466823012556758592145373916888549110124955992651040903938380512511653623358511524709452341646080822731378197365762,
  50922710674288348516845108281852830082217094034344994855830143613674818298926745823871830034771594648031785788897790727790944582044002115499694534039174462907389439789322065995900370423717030011015087058155036447227073126437475709303884529375586458923396829670651427212746782466715084072394236511085136143453207392783533989070339,
  74913779475225567957811236395588626857216340573238384129967468710154824529177256702557273251456686824614746641579810237845258341646791450344108249062669639457880224707269368152121704571194777469847434070779153472955576774299442351944475264376324940827259417846690462543054367051269980376025620175688758731717770924953666797143557,
  75276488266731470902399814651942248613584148939347345489853775748748301572419908598340721297329392403256779964619024834451175360537980995063419296333270435507955469493869470009056622859881879583320930691298062911305844463359568439833786457780217212214036065509497644387723350036323685470564345362047771934612960766561562370016775,
  74654697475360385317575228219882572436883825104620140635705153849395744010063812087138353119133151763056600539006826010507691534350021565453927652682698338680901064088055882286599682499766906700554770067115402042852468213300331696845332566080341579911378420800298360039964349822634991928862445078082889705505747113493983046239234,
  77245524592611960603029143815510221907171583717566418462776791652532958458691564843520325912218044966682021723093126989848777299876526921021556997119826238496772667046500374194529223294184642629817828133622875662214555594822209697762539282919932789036578829583615439187323519617685989641628538703100033819561044603440975141242371,
  73644280916309656074971556561313200399115144956694786526744898645758987360879571056046198608402171058378070672608999476437979304627597812654783927062468812973706655428070491682860608685484946648383195510929053427780947280533615705058437749533448532413796679771252096858610257743952485180860521108758335498730459316017042957960709,
  74110623614653780073194878489012101592789290776704947164067326364828086676674567860865785976956357321346746375352876308733336547754506741115320591254737385032982654352820601823353535292932168624939126008061865313075188463960404669857170531491555924687115413911386778273018327671877899941855929660019225569568815356428877242402311,
  74758327429053726881389128450784715176895649483744965318136444772722364166403204669698570452326151378489798979948505689778868493241946735244315416097862833029201677171264591951869067366358715295173651139451001365716937912812068395179381916607590930719008955541660452140931149467781133365463215099237704591957639930494351477868049,
  73722005753481064879589404397478951871119734395193804607563461577093509587693380082139303676415808407660767247574037870115193783166618195315274122358223252665296621913153605442838418754023464446619176374828224119354100281787228948884847772406228490758181231138107530938171598804299145285258674410222109964392519672816758583297026,
  73488832032624759859856720330154127346514713503543414780393128031098669821936787550111023379242204841358016050844550644723533392371161383492962965353232386601927066211333711731760988367972909217198802065708146256666783708653284969525885541473804258720058885787813270663879025496762647237814335592720157565176357060275518042441219,
  74758327429053726881321706710917162333235663951896146679811360047917945647281365409471485422226615568114142823703397690914341356332004155981241502195795733091433205420503939622257593775560887068745075998530178573822452942195783640740943664808550227300003879010585565093992762507265538403868597430124651426709681195321358105150981,
  77064157151292698298988673424176999790534582471945238537468087514760708573288872772823953889533139767734743087703866052753454245837168202069345574414482652516682087316114852097091380514408182720303465781721714499437760042537898956603723431480868669680927633677897587078294332170249932513772846257967848135178833818945466755745287,
  74110628358601368699897108984131095678256861024603517040883091900541889201056136886202028566966612468374638983497833545784691153749434368883892439504550649872626954502733964699566034838715505412202363124920049053653354672133296945468120677469149742742041735025390362648688860843006391723661011774367788134817862185156684336956418,
  74369712730512732548691856218963648966306689946831040815397342354089940624960567697946763566157249863721684689991362848177786447092200160687243670606798926569510309664471227094548136393110542682532765544616063319597549627194488761692317185604910919176928254257672889246793979713103357632330852055773896619482132519410247504594435,
  74654696684485290002192178202945132030766020595851112991766937422883739020188114887182165093898418490821202388247132132920075810418524865123867192030467564630877931261862072927934255340552227098188166610214209209520401714819846689429948273227072969638070160674895866048953178920468348355321640373848150447979071103911948754257413,
  73981088544510894118096466679468621776388307978966596558353418430784344096590386905894099724254242916834161947157729812897319526315228974808670718936610689614623643767559683884354561545299249514646578705219704031637648356606273388292347079763972471555176496852002512458872512846334569146137931282713991107598958977450236396667906,
  75302403661734113920940607154344938364645795956571694849656543395921841262333258670459308959390644038243121829185496255625978085672553190859196825717362242316341901333415849888656678677083447005449433260938067900672551096369936355377203129677794309961280995533780160527257761921675425743372170723305020490353129742020408840324611,
  75121043336191456347302851575974962858280958842829750295749990057332312688096662574019335404236194429390469912930034959232559548600836170463144534169822414421966340024611733702077970943050366171591523516192094813804579483137152983175747143498763306006258376045619383968267881575581924237087255845354696216972110206847362131133957,
  73903365288510567525540565325801638527602743870276327594725710289058390034098327857695120178917600080936661123994725934391204070448624411343894377622898446060497199281154076258380803690547016468968480310238133299997537027894210118771264113847373801714411613672574062894363739945074519466293843999947621050531264408803821511476226,
  75457850964247919107274935967309794868126443946992139905398370935735269670663882275464673915487402911192304179505826966728329129679911560522332487549225495994202945914482720517637693704690193710271048081115717239633021845653848606676063529704985025731086716527672166195073006620932783378611482532076934266388618477765152740181507,
  74110629939700069906678903995462643901654471781829581026945647944001804440418120414984718104181083671631168226795209814837161133652876676148299021789511772964650395982833723824231306889135827517664737081356041262687950298426445700779469959014609250849040714317649402595903206222394406677355846205568108478664065355839515083834370,
  73747910870099514255292474873808133968428617534885160720946277174733333923947616575153263594590462050858934727922014331255497685775617390338335869953367084304303486946522206367939281014317061214793519292873381263937975035761296892948526660093911466758877808648390931047852975175735298082563612313453992577060825593624216914331139,
  74602882498441321012882875048731606372979994625771698358901645209729244987509982072061142955296401189384005870306992178674855555467963790061828269734161719812782588692557601000882059938066037989239075805756133207059593248245371812823772003831549509251174525071061440130508240822900523328032337429282849444636711078020261211964933,
  50948626069073841894149189849580095736676756878624646063800789999836297061631657299914678493350720935345134635350272413906635278684995367071830194027434677655538969043216139887658725697855891184271536182667434795762785849046327913613795297141387967735418911737778572258328994688395932870381239499999917763392016593004920236770823,
  73099537368407921336746607713054938586676985576216194802682068700641938804868434624626721045866353682770269324257661200715198403469344470931401957493799009186907565585930062665901895291853774377101965618876778489277124064929897845527861707641520016101271140519780767537376976676109662217209897876816521724699444762128907535549442,
  73437009939856089070334951809469353633580563531629869899887419619450425569996604570500540317043167763442887386323478367756680440973016278561400294208435165767851762086933609526244924646491452459490137599081333673310435281566183753786306545801345505048755195020791928107102852404702274793650116935233675369570042465056495040300547,
  74887873568190485406060914605033734838751136931298292336735608790728683216312700109007483800666575898673740043766214680120278935945925427042768147673319957956528233134200165446342015034501495275343869647433075364689623616904926042023955240284052699649026478792122516708562250023074387747582928578830521473398958173684928147260933,
  73722001009702385655608526077874799210004729713427406401230143664375756099327742400608220075896119242226181165325375283720773329783559211224790936024202726606318750604822288056025312047888079295765813821231361291970159278744727485939891800681492969217192065778278208693709304065146753615324304060418432932626927835241143710483458,
  73514732405126098556944935719718630541859871414464435884367066937956827271598616378496359000178911833958270441454139489952328115319003930987099121516274178468526172677121347494881933548815876807560948608793274328166110388725129859709164693870797933768085244454951671940042196492712358392020501759320828162110406608063417478055427,
  74732421521946253015825025073900240852638083716477545476677383734423615641521013037960814641048214106708742465202040176630284742731883483535476115197311000953522687861033679024886656302604221916374729557187995863738966038274000788289569673964792582973570583682934678084442561924099325709318602252073107587111382944174867268928514,
  73566554497870638908529362695157700201322105424777832081645381748614198910761575254873744828318271935519795460932921770505458059308187358754478908888484294394918436029505318095368647804641865243318678391567935094166456423189077252405583415415755139890645841706777620654532302153332589121814459449577684555502572372938927471035907,
  76468261988258811065869915610793860619771724313545266456016737266939015340157199893288724749197587822240037292947468399399470777675464530465927177378393584211022210429552361449581403628643073119851071582593865028114295462716819644780323836261867848514262725374284919984298711192230584357186892134609011658874650122248335550809605,
  75198777660751337081729080876256247460293846490537123700381383625599714037020183451077527984777690723600143129208363263617770012842211648396853186232743988841357813303193362558583626426781578467247373525395461876918164131212288114046444403695074078877564378517369190053155617044825107050215034568408910075099392201377349907088903,
  50922710673709262188329020828749747737503397674134526991946340706020409750101534316809036333343246969348087330261778625312686793115424685413694034887083338818362444569657548797014666541967756263641567092904223625755117406436532918792217887497500672926376581623405953636840509528680666597026790634324708129432769465201336055661570,
  51078168255403523515272760181490447617703174967925794058411096742694555727697086254952679798619509521209186602431246199562320660112299349870614000406822743193484457559210893529502260395628845908611341842947543587419365175173351173878878363616549222789633796514338485565184870267396458767100200114745632353703805115244811089446403,
  50715449185585802759005033243932276479181152913831539153270334346494785034256329219407841589435798876445452167566789734526153890136741205935348807981056505660630207041276192741110350368602165219942583273441958352958441040214644097727928626113506572441814057957280261387034586712276562377328213790623719627313766430597033803023362,
  74369714311635566402911864802761747554675537379618691651487119798290039553639585778776689524688846397639779461393962315359579704740407120810582252686396890553265820764458608924937173831115810264387555618648068647961334092494379120965237518264812284738174095606492506331726230497421132773391876488531908964266137320424879641822723,
  74913784219390314325571182959477266939542682042724629115505623641521289566112783286517181585796338092927590219262346949879643133284900002613060208998956062220772815558570848636641504571677690787983241057013755612635383366890012156821030686936098882029218377600380934539639409989896087867286809999162949199310516252932217909052933,
  51181793464883852680857914232352520079227359657493806749898130867514628993686180411993268693005092233742290588932317658023842568792484388438607552922134408089060148116639906387833641742698554214598736425875831403165006213438625590439207058442269911312123990222269567861234773348466531823418789992735032768290813103810073468438023,
  73125456716483067239479837739945604716672951129157833977974270380096764034883528673587343279238983378745678702688516539996332364474314071226281130360766092264543713368942345820796308199130032131590556320795669197967222416721748154684826655516278936529684145584880522015449054095350239693977715496440015972354644937977963310188045,
  50948630022532399384805942834344193848280874462433990989518798930280843621072415523846684877596092145163083184256619588331916064858562699216582377633242058722996193100382945042873007966142989523267749702189642418662281040609046067503794240722934105288135102599228200418876920820681259578389661434063779176075126261418816229312011,
  77064173754747311495700285452038164757305422273510609720108024340853561902139039677334298977816818327423187147373376151884883625485262045875214302648608972784004023413488931385740517928273437635759917306017960410209026859569504629873533459501899045515302199920157423300515326443706127487442936037722213376081341383978399274927629,
  73747913242121565762652887414193815472340445847970058506933457832153945021206649348975204272070516515361415668566127348573615324600608503802693408470368133686924074753797543569279200407470196006027615409026528599937941725211606193068294444653707067845418031311576719525677161783964567352903820220360096943252253002183935584207874,
  74758327428691783567498258456655269818327852518825026649892783917501592091675591807392608023738710192530331536864346216985338624391220467658092173032990581431643676497539901495812370763071017454476994429157330573078982318422905183352477072594548351131886812046709803716944550390596140795967744746336961090536755219454416134899203,
  73488826497946240741345101120631927414628098685830453852264453105874290118345887263112991789008300529510357873010828498492914565429695997300571496165272832926106594551486984834439719744366470170806278785313372957609391652544649892517058950953913962465347450970537210341324570677727827905012230777033684268533210905279330750400005,
  73125456716483067239412413960905631218290869124460085604907587405182697488828669378082808547805376704379884708813176435668561891702246541409467360249894030386665901073310514181947454947270811918275553306485911763814535589912451283587742762477814917199270350369768471361874319176853309876104908849021123312430338192271576342365703,
  75302403661444564129734005592651819825956058617523368074778394895710045197716484154363049282785173045376988231848845613975595344047847735162932584866986489664692436986574145743458712970293230010721180397215166790406066792165114303747256617838069715529368540068303082123360076642814366771361180565479811084704390696114810936526359,
  73566551335190045277382875176668610098607605100413649243258959202603263868382481581968942931080425503381950489563874168550431560503656694508565912616083933213424373388480568529961416995189990938879747743324617467832367893949079815999600865899680448663975825272394101625396415998958972297287397925962587157932319359710936936317954,
  51000444999137774623658308422106860804128721117736375254612072361807647110936394732068322852017375285747823104287972552748247523274523579056206874445541466520592398921514044509966377975192099891403859348059593294715425010730956051893039001806158615115345890692567834320411724646333020463817269907566679473715981075585038715094531,
  51466792441501880016056663814854866941779342066440028421162792995755493727977589340057131043396297649495254365094357719120592324125457453963074659738021893143222802003405688446499391798887783202058642332405230197182739161884969879725861854589252719427921534005108771242593339280126831418924075532891479428527884461193257236203013,
  74887875940164258364783210710808935339041661331489116515024360113868116752805256784404097314650369072710574350847010762832116740280431808969606472371148186435771608025139363391782425221677842784224587417588415241960624818175431318377909469593135137320651710563246625266458163928648912091431994038210585217770300946004376405181959,
  74214262265536107804012567389379602882034478321951643881696707321892159112415624716728575745557224495955690719978371266966418174968593739068124106383304494312968468988725047951973470351191746702383445334218532645636431867433838922220274801398022227720434500057682968931338351333823007421074471531780741353088514654171994803832339,
  75302403661589344548019148344786631849338173115334175366088376738038569408348903291784322181855093882325489828746155508580248183441578130457643629474152546241868395669983785567187734767062549041185499051104070689415751302118566147713171098300552397201185259923806302684128395993623020958932455347244447401454443466579913177794059,
  73722001009677641095291670106601618414722021947668181279611282167458396305512150922630166115062412358410387144163604541940879322145489685183877076515909451097143058981007008200730866257426393041800682423712520019943672447167564328491183446548106360436264476634538903732684750110559470227567614062805896838284155867334681530106882,
  73177271693329738757778055975426449957375908522481678738026138238470447516880129241287082883352396743768445386144164529230530486011281335557689158385963215849653842082079464892085443006168207024102745739604290174198213945078900296897822857989173366947151009321412945529019572238188683882217352407605269082731574186603178423845890,
  51181799790388602425953938652959643912691329201081191606947951452033985396379088053048093718872562115149659780978138639684361434621833524994419726012563213550776446565505032298297033054893566385379457173318742201768208251424596566342466527714014093453169369901822379994745152930078415710340301107584343147708864314691795625870851,
  74110615707711922741176615591340814135641846663497737591154582698102491566063927079507816264525063135296052010394469540503637187952272832071233709651279319165485197262065331911706248022624146787090221924589573673745321050301044753082319968062507703067596008211986314142003572979092253918497155193859069208990045383516808225719813,
  73488832032528243244046904269698542393922129503852810949101521674727689097236592793930634246775834645452302876024160776976801095199598655612716497432206229735062964639708042365358166889546531740330232959324170857247341159409756152428158535925301954492829145308139107505753176523153640995929950644539624417822036309352189443147271,
  73903361335147908828010585553792617287051029775356927673361888802933180423056001530062458392556659381854633688013864254748023739988059258669765560018925872534850995014241472349545518627244729086472949805132038398491834145210729602799066432131379272141298651465020131168514579818473245537462305602897450613485239033987567146731019,
  74654699056241919947233642345301891477887520028505498688372166558820869279112098713453887604209988044921093346666657077711108445430095507817439613553205878331590657216230275008359989530796003789450568639401065598396710303043139536741962534617092793782978401024397630090123883358278915534599285239446653603738959508348480447153154,
  74032903521261050512108418448424479669283576597745287039118224003337046891441091091453402501920565509671424925245128071148628639220208647564494315311973469271544503874503768572815050628878681304056990173306027816192084667378328078416207753780174191282741960171842099880948765781271105402465083936447435603811291728233993844392962,
  75535571057254590380086730527247248010424431027000884005307676280024029969937869436354977420469759669601091027182313228006982933293149180092810454016266414706406313611123742137916639364880399259399651608101014925788374060059867178675674901698614369834407011388822772121520953553383851985386258029762412505660579719566323462866435,
  73566548963216243600444721002530889703238657353756682269877016291342254344726678114756126068484445025424767994400586691179908258833084340959584435419783825218603833415961264066790410880390476515434915967128212171650714052009758979583585740420019927681731885924299680596628588501936512726860343865802976444489607710558441894478850,
  50534079372147978241193672180745818913267142672649269710875001866186600938729002099291240009907177389162766222760539879674379250243066414161540920304705992712819959561666885748447347577704318036877284814746367544726932280365900851147049611316100520666544115759842455914087231729593919944215156884977612401311708578816641942520834,
  51337250255365227170678171200172747769113535545082684584592494759721265127738625447993817415732307132361352637885270028074431897993265640409730169124705418920971573271577263709812841351678318488147574866127243473254249007849106262047551531824582579288426918411834036107041277477217448858412282677919437526675290621309894109857283,
  51259527789878054788552344721770574635644096445494183970679690847081068232531554363164560758135815989384056016538852813858773227141258486794167810354970474910387975391090948721160925806714641898538514796158317215128574270185767341020783563927996218350579273193365011266407776339075445491699708503791822306809821120843205304354309,
  73203841733385843435533367882217320234721503957958286905094138332412388502877599398651425258908716556852574757049169974978216722658998331804231850487368675180121270190682758792716750168485730236083452171635914424940093167788826299344675572194088913724435132149419805727783442237124945694403425990178178688464081505177759012783623,
  74214258312294709527286008272128729360489065995354922791756195002001309438568740251201200889973256978447751651586091366877574125144295775887367573074079717567762897170020411150503139853864007530444599622499221314286128354557873609673422807723699866721755664155362916636397049487939603455191766186206023311654461837818210248328715,
  47451008392740902098654211883634405944780144793885766318678462170429799456961065614326245653568770322392274692893264249161524367019342242612023996797849824516340779941851522845108167122853992016569958305437621408059168030896260492471207473589513346571942503760124390905707355705997043266991287946432791790414496064918745227035650,
  46958751090703542953171693815244501279226607291926538072676105337097158213584484824265291639382789304180389186629586743850468123148465506961509047276264345750715339462585295833155052958191460714472730754114917293577116466948102233328954136691669596295346559605511480705129889179625111548043030885181601080316450872735883516610051,
  50223195045673465759603486274645776602612379456483388650208889929087767706007274370093857961716209656667276304128263555403143574973181492371530929776716848713314426946177545719555053118419405060700531445898514509563845672785915779864920307952526717077722047268931375234374172609404849262245465422704695447796450690857203359319557,
  75431949800653685250139124464626261047175874546565882369055799233294686552300719569199686404976600043053477731143288849515012660672552700131341909861129275416235737506453090386370998823309166301028817387995411886726533839957897263306092724874603904303639375456694341413232917223924515793863537314741721303977169526820664542529031,
  73877456218747243852901624849330067404531603228979598873894434713260474198780671649754632068088959598592362180071731261382735131374215363995089057138529675728120936689507887973790988911244439133546552791908130714439257153548649944550815627690593430924442198707850524073470643111270140207066694932352306613184748646327819921688083,
  73125459879380211853240445953633821724430255065037077249763482397236619914395591192299918841572068748467812832373730810509933959403272584828920392311882276466075876565364320594743899559345494469558293871544807141333825807616739513526695319927759363246043685600171852103169120749608116698549751730836530747273285944946790259983883,
  73255656710329013141556482653899427121977838404009810256659536773557638682604599555147501784940058899296639940275000395826093521197521141992104370851679597897827823231671789662736579666251971024680814504260846274122866844075408068637300240751315655882439781324205207831285055943324411174338139085417411385654583015652829944317453,
  51078167464118238737521779436541525139141055804970324401026704026728501180544617598037419237897936404389299113065176623223592656325270456325525756163979689904898591214285531964867852193160116532521029190501883059865186825903808257100365745144330222876863023219712634451312395408990988034024021363838418595403410449431183374648322,
  73747906916712740583513522468157226302043603745323096596254586668258846921846370862117428486152688380728926441629965241155673007275583159671079762130826801450249488912868471184764804138980369268019461020985262451311092339270271584202558607178559080735740810151621888961397150086412304155517270769820681748083845641349848290067971,
  50404547464636805028103846904558561836218457171639687800721000370397501469523899998541591022001124676065792222187543234131778110615732023832943787000999865800385229778146277977844953080455777370353486171813134490512617266716001046982438522032572053271771442573442137460818646006018201313106150806101646478119394693419512195351554,
  50223189511067949131404226983904135567863379007937345950026768103433070135542060147406937345504440842661942865694928376139920175697471901986453362838087557848829184706526102030128401327753675542867778116876311912170541660261927733163421192034113273735348879013864930168717940831989624741818232828016210483842288727087034115654658,
  73358635972403344399506287509582268602619186908255003802498921125202596472042952207320991698512702234373758044975693075616173162400857988996174619860618634137780737091665652212935247980497623641199740623302595757471074692971632722067190467729472415952198063567925969707638519041032689080176320732893916355563362820832867289040387,
  74421519800780096807598421930182372243565939448257558448204621312608044731546969514035900097947430034040199652060114427344350663747971028946563507334707364556161728290220225676600911559098395825716663322436842673084242902960530539084006606901110015449760953006384395337384989461577900040937195102814565561085808686310868111229954,
  74110625195921384036626502678838307569286507620061432668355092644047705665636608055299994940420834037710962115301352123903820080692455301216428794610876219715406071641300623773334470231601210922984605461778803914954529244268835608735888847913824598438501942516885813341921507690506865310193167394186739047426314073995941586896387,
  74291978405228991677244454672568282158795874851552005541193275143928919542820798715751872926397282282345373914703086103862474782981138361766817675448934194680541171653082653108392923672609680897521142625004380518449169286588941247512638717184322031992199029340086874497138854314880580250589512859841438909409506886351206283052549,
  47684180532715670305362961069425561828214195015993612022914058665167883834014211704303050892082501840978225598514729302318192896302903102699629013435942801692903022049265115818554201904634036888537451978960691121559455448890207353259518577213809546230596374235336683664435526079357550986638603080713477778376814355504829227697671,
  48590970300487607074917166703222424755410836073316873899929877274240707989223235119470380290101349355885002972520642468149289951033269428545639798865778601265860287572501372743693492830533062504961655325341953207086152687310920156808343741641861505126941597858188456931954136928262580022687323078632934300070332253650433495107085,
  50223195045673465759603486274813203654557100510955092601299537400056845642696577190094793606504477171288719246760770966262970724031122209239867311096566064688827888010422170883246101872244092065700841113439370619556911006104286191628482737839041651288660096056779840285385209423195639012665100983093551401454976160720171542545931,
  52036769046394677447151756786027110243162110653312716365707591165450827054338647302163224417110654419261457051866310716060559119437795817006842716569147678568206847328621610009007204434415611984366226814972828430629143417105313906330793534165235020141572701460146351554511672051939828161180275904023151717998297374767100172207629,
  73177932683697220868037733285487196607054901407720972172658907092897743895000903052205526675404315905698210597912566261765246963191106328531183129745860216001566384322849843907247842656464962654076678955515937135847677225867245291859236852321733394819622317046407603402656371062114131817382755590146871915107321408402820325540866,
  51725874441704871114257445951758565236481717338200213318004142256149082637959199998763728266760174647826509864474020665985675040362978094453007584867629506182206714743114176674242180698981749385045012014715561406691464475980594521691328509910280473444114443653038435286666431421832371117852369356279889613832803528082396363130371,
  50404545092662981260573133315027715384548353234882329049183083498773459052930608588057524053892363324017495884479969403547705184564875403287754669563809119062355174044985337045717131745115157086054926941483201600926601609432080990121408317600038612681016521233659925562540997598557940537200583793974762874375216508638316804080642,
  49368213929267567946887808454798527318488694450768893518239847466209259253153861786111013843846239061212939654619779050161799575989335434189504382091481666683449009910595420831952381797965235369237552910152150490705623467767087752854397510919399813073837619567779405217363105895901693392519482396290626334087044149191592315552770,
  51855406349264294894037215208562969630596602440572874276437948093466459223247850680620156580766017358472617597388442016827502909448906825153144622089158973258274884571415785540719579268844209821047517774510021544625090414925775232848736067442054415162499529831651279870476395084975505654917108989244106983538786854270247941342723,
  50793171650855810036519819350893716941619999398969410471823986437097030451375795131382154388105175430963500689697040975191137404638680660189282431159452826353460076246233063042108910339842204100452911370136896365892454992804394352881249393819995769234508262316621595854454854780092346022753069553122335222564025229960890856670210,
  50534088859825980080756244837228218808134532265992341103436597957220324718528819213017340329695650553166090623597521679601535131985514037910443778245673519792851392761821026761814475057322451410265862750475757847445271344553679374014279781090473526783039437916079017700053789474875771636426243715991197943764936171198377833498115,
  51622244488011530286666290395944095511383632844111515499041776046525846794039307926459796950115136995144605633072156574629317768853523221221863111444594973648077161079569254811251166826178940298155073593204096165746036786533193563678092559622828139454175506688416378399269786858840262198537320325605088981912437385651076907501061,
  50948616581106283636498882603543119242938718352150731749127008633182501785627962483876414680569298981128390131659860155350953442223105788579255309489059305516294615582638131289957936510994823427568146364619408431406152824497850109860900306897347339317936754519369977675818209863626127897948548789832869882062118652344586511681031,
  73099570576041021105133104850364019900674653042797887174131742995652409630884895667879597841525857709427621114996456785391248759037810843907185976204060762383201317902961951621426198684304092098114678351890555688058526751231209292185792205404576720081218654440994007550346317945918951895835808772334277397921407982790612999570957,
  52036777743366500718504897143710530262377650796462200108323301189654010270985221837123712922625524824727328815638752189958077260543422821536927507193667981172627507804162622683055017633716352776727623521305908778178316404365671621770501101682943570370689244865732883409571914032326923111504012388719739256649268537274781376480779,
  47373285927832829305548326130423406881722253056558503772304343521300638337365390710327701891973518522202537815177867885070580533425366758751949450644480807942724400443902765362223293784468568457199214945417009410903686533779330135835602572984884294012547547471390465213117212463350687279173922268341568367071694843489453716571661,
  48979594486706607665052824597607574735608777606475400109125788120827608892523755423544359074610263273145094831634282575681086105463061575836548455811567639679091304092759208820629786675140856141579533885649612943388300091248703532925999406123073194544611652112761622785092147448859530228802130563511500117305962881009485377537555,
  51337247092878275701859907912077890996978604041537453284229334941354359355528623001604405060280892970361183980549634990640233527110601015267270580794584981069674186990624869978802776812662042762358181235509982113811563790892115949501493268278583334632641960293007385067287328319017227820674490999408591137357991586242433227916817,
  74266077242286261988816940142461513178308798308041560873221923309246679782779879893626402633343281626315359070668952976914033478340895996279182715824431259756482628359553574207799642760932899984646277651733241204480325005651731354754215609854489319742131623134047300250381217066815418076654993134913864598101994306768722648073747,
  73488832032528245471951063113501337578178294276054670526703636194719505931196219982710531133585158521757420151066866535207172545778694880953734063176487985209152066853387896166356861990199181165548434574947334129891785129440712502288320647733754421088918794840377078412288736853781102301293890628546174315192972521068447155586050,
  50948626069073841894261559386174965548397397316237908927539647160565062960200349789510791141248582787374835806405008907056830934692208569715391063440650532478856418168122586259555194868148866672903496577953977799965417707114430955813810228756787143281935099766943534439167759657031427992639163542050031013856425229627060065633795,
  50715446813322442454569333234632094875369238911459983870131744592259414299299388097072077904417593561607792367160175102674373443340997529997536088739580340463352351347214462297445102769369688678584299072656440944591207400102893834511212842674236495934364965240086511402258556946739166100316124083125498814635605451676855390340098,
  50534095975819747707101770797104434408670618145632727307183700452171938906741010699746468091509185837428498810920608317956391684893100763699443270106474633038490526962737573436339232424420231203618987036324084292496598770758347074216338539617764881037072694554053727498960507026416669926882596380653328717916647347241477468292611,
  74991511428607898447819704198556750608341204979081460863331780044353132227977998831340624744777173753216585354453778016738585555477236353515828451513706215077788906195981908573886938167310717564798187255790150104468710913145147351243876074992523474174664112722330201891861852080784316395494588550267792016957997476085633819510277,
  73255021040317918377734419770468421984182596644662645845636314916303542054330236764114972920669266484987069012434979595366021071429025343365239625744225140725579656997937866116078583916752342338806866151113410808219693884847802470099760966885171556486008886218082065258985331637658031437873366652938747221092856875837636259186183,
  50922710673781649084469225736916113746313135626832795606792681438641135450549669422499256221869429053542462568154552583681432012119015313078079354621184962568406409606825923675984396075850537330270887009943427446401315274307133148381629648248538603148390767324651010298007681091921422119100517918183845976722692196064069796922370,
  51570410535446900730168119609943563414547647732337439444947399317901227301157355056225095677903401061774062461134619364359899660080496877833874851592115013305733883670641372563997141872059185202850351835390818736032310876413293773648484526305310074128894994593138961313974361323194250185489552767205507495010337952050261535327747,
  47839632579249450277597879342355849305165037430670053791334109895904149160837036198929298248155943282191573537134434040321775702600131600001198990532903321724187771000077008051425698723671948133350144132022070084157974534633705800005789292183864721847151646678365002045276501764118139457668158484963197449919358035562987746919941,
  48746415231100017361568887098579989058405894866859026260265186488074338499564992331615800658178942573222733304182869238821147751790240736958735467668079026041769373846077289650135647352973776652302572083897894217994823041735820822529451740394454881771357935941951646981554431540045971401012375007518149922978950623425234874238471,
  50793178766680679324788542183896217100576129195490967569738499122847216961936154021633895243696023891385986143032702132445143807060259959723508941231992444418742727886396572703526826174136129332320445899381639075748156154456941040033059467909905317362561735076492609628993649942363498402470378148272557474093972101114101962671633,
  49005507509807853574703442028871806342585501911218896932541363271079752753259101486659850439447229896102917077474773199920161827131472195608726473106391948158863027980210886997738768416852891677454780176125215240827524925492933207135173859206363112947211200327156498700635241547161817855925894460711356462303415296216794732528642,
  50067744580383154157752454841479605583742438256479153210055528112116176694781486876527953232684274282393911902342195513378016592407768921969564684393180026868397309089198762298642867579296616701509645929285710807152873391080104064236769033502453589801441645194993934703688784569029837810820715738578176610929229499026885740758531,
  51466794022841871611334388449445005533692860347390721168885147368205391474946121670071900775369221080813679885872690319309953235123526212383873662122621641165720799349908740688834021842524670036699583006717147254065678465390993325896247514304047362129886150645720861071550226033447155802446222509714109023431151155353371462567429,
  73177289087876582184564564940347220837176483660080755555619255185192489824803480394184314546440779547835276600918464028044565868372854421868175890849661404215179077188282436971041285657835592892160852278704198398131810582590639584230855294302506972344585580954938820105384281100358556463039809570558028180101225550675994441451015,
  52166315185169499284948665893363496490548018996850777546862180172332839456612782636358477530273575463751137606793339797664495644073610022833641173580973148854567516870520126474072661294680692337387017208575118841514252712963041986683556630949452730188907836081257165640090328838935398773800067908311917517960557729913357279527938,
  51259527790215865455679749848433155098383126428673018296094287446479341084221558531099790184631049285987677142093534880393946701195194725857825236975762646228191806011548107739258970578974871669156851289322902357687488469286107205414302315711606446047586426475546767295083415420986914610988557863510013503633105292881737726395907,
  50793178766560025662114093173131010497337142152476388628730004830975352091815001093048133005784321983820591122169029966349542713605828622542648015296973952479074162741618796796937327773335027047350620210842993797971216560084288990492035611463216702331722103512213663367014968738991100404557644108906108858318413699825706522018818,
  52010865511260994213364353832333258624019973599623679213393239283457022218102855235733141145023861024256287042770001009120222734747020376439801667507966472172043508759790893376300003067184668145127413670806548674851315473806098014065860134702632953840174491329997853718855430162798332424571501627435877759590818398810379884135939,
  73747904544811350101774146738721299421795750388987175222752021122089032136049938580247834157047308131418092031809487493018176132861541199184464532840816290135468167213695539574678657529886152675221573338465229323377367337385187029594894973399493485519824072919791032736282873516333100797624836956634046988505379055272983116940805,
  73333376804276718474718459102097975411526622291686314460494004231817804097228476553452661222323428432583550116898973788675484950052316087044879707609357697307786548427251922679354079727215016852302037022430716391321290749284083626409176877528431503417557226963019607716911624607618090587280601438971267729039300925558389188297730,
  51078169836671111278792679653751602441483781224235278845420059138159130167999511667503211225973190300761759772245459499302429652094871791426077752435587684565082610340913022520357008182976068280032707267884289796220303361928021619282426763103981667619274312957534762285432913805215266450920257604251158293112604336914767695742467,
  50922716208797356647459429827003526239381028680903051771813738668669486462735569104788013295020375943867208965877017251915639868400150684138715044298338782346802726347110376734447165511736247060982132557800870967787368017544865572623905542961231597217849861814870483321678396085596217330003079648668824031977967897441119936808453,
  49005507510097401156972130906949164805193194993590732525226118918032690074953549964563278435283184159399336386074914824581261231028096830736592846765589736391082051394393258348720275506489807832494220432474448640961150625166954473179301491915754530536908893405536330610010090277938980189229691363718638775986584336685337581683714,
  51389062069724937647374774999021198709330860993940961091125366813411734106200326596574345006759270132067742568465847805844992812471297555298136659027453628987224783564308240657396878343778637412555782732883465173310954531376552177420970555655346192894792182924095850219462572805269868560995515213420142692573215029031855024866819,
  51570423976462824806989552028056931355556385345503613721579164268598083363585096227990498645487161273098995234189635761669275901370753499514284312521115741943060958245626770599142020309299646231675712114553966460460106274733287353850829984098794986035014399162740871650052041572054412317206602633874110720645518156165683674973701,
  47761910114124216791015200276929773767393980096135393794422943713466888735664099266719746248051811032640256987474831636844617524215461751548295349130622427366253761474084543401134614447200464498547576522068957423404912362561924987784032486026921652298764786242204928653683628242745389933108143491154904148291029709650926168868359,
  49756842859144604427178669278291463386285117593705371562920397490548200978891406764582217219123284345960479873489851382404630557866053011281150471074946355738406369815899596734666233402507780069440610576626167937601722204221646965212273363167697162078088688486124402896328251446222621077251578457443756422345715815652639059183147,
  51389067604330466793607942540462564548588933341094729055130201626519343787029094560325391887368236425303297076916001119476096225093728901243128553414272154285842752950440522369182065849055626614877509182711834965377708400068573945730977462812821587111733309668674641349021751470291353424764943673716192437362689278410073479611915,
  49394131696316401746905544209006474691131140606824388838114388399800868807343972350512654387459555603871782836613156466548980496862691032482997983451164041353016321438662799752356105582126589416789189373718659263695628804989881843826606277637021161498988010058783223055704166294058608977885147700404406066879359340764628007880205,
  48901867277633790706653003966316545015721380841293814122552797499016233366027757568821788643738582731060670031288948638097175428144087015171189961639751384004959881576825311932060500392768233334855659381662545415652546998730422334565529513742170384455065374045153616984460359640962459029246065415518852434963064868874213533910018,
  50482279417705477379717662722071398700146058064109816618959326063598800308376493588472149133101264352922837878505216673097835901823800604262621199318811715141725504334875669308905880783109863297796829547044131439816839951183240416131761308317411089725439295134910714647814590802408487068394065976267365139426331151841017853412867,
  50948626069001446162189951574845807600659960703107139847119936958176425682872242101052677073429004521847987146192743759714189626938627521750013245004523332142643277355955884914065108964492135047987942707515405137694773987788173169032207552025996238951544893007171358376770147971451287640640786527597181576601558630137461383267330,
  52399489697335225430308907176242423392005761680920387937632650485822434410203623751277245148946165717666086344031061834867291660752091116878120816237082822042417603372928586200500738297134259186797756128823868926308700765512409103023036029879040461286286026790189039162335268072804813180526616660888890254963727222592461747750403,
  75535580545222148637939278250641813874915496338043271420090263190734693941073309261389097867129179271564875921972970148478963510254089868359039997348012653626971377573082384768886565284725196780547518897008814341810215776405506762453144158525343635921673547761989408449922640124260073604447806975090233265471969316656852352337413,
  73255656711270044992631684395820855919879563820880197150302663013506069731693585662511591897579747324749718875715949636239636622528713638436218704108499751695780221326714915998668806107731903994432964508398919604507645457435807150790173485746098385495869435515544074004903446624417183035252565313346375848445816356674320269018114,
  50223184766903185091129790982284929287391445358641380697092927894188270872547672931538680674474674696591686315687996472614562721770948379170276683619546609434519834428540530273116485850934446375394304718764333755699865145988787307671835951631211274162108629739048864582935337876079015767444648393045446988568658559135214018659843,
  51881324116192469141081668000045881760873854129549267130093565158540951097747887883425310958061275685664911522705272103956476524886281573219313765435094671701483822767601117732899779494882242034550930056244855113127673067623899798331818631924756730576393925309270218897348423435508959646717882047862652719218730022848937389819397,
  50404542720399680601236229289204657644802546964340028702589247783802635830070819561016904277025224870009018974320615955312115446292378534518984133952297689043734179966087687436742975899664401765828172332286135423358150523443658550359848398637951265732180363765652958973939607694142493069805909961712522819986105482158874162332674,
  52399477837683426331346932077235773443032469200305903075619631790456252476139781180062250688893640330038579080964469289394297948330611595015799534362191059485858105568335347415685213505405316629833180549775343489746805938699202761942752102743876667165917206481346202999230792775052416795273503850904632304722985723006281514059267,
  50793178766608293165500299236100852043551966274162799841097177465664915745121991142678533867681439154245767882674032092738217960563507550655920397927430843619776231756564351439369954917940299550300914374689064248248506351085334574325370852978453189772039219399624699576263360669968334401674473811467713987347740641275455228708357,
  38745826621869608050147954232517534243060090391060277713782082709033180724028203384464581556930528118345690241188604599579971567516467418412743373732516210404571065845970778219559290975230123436707286742395115735340346223442495902446129262247740563891101251070589988285158237600476945191308234551732084674246655023752906635904519,
  47813726671997200412163764464170296234270501824570328409082324617822432236384138282812590073614581939813544065202492655475907573758390784374766683959214572452443225161826079240346249840885588288802908005115241366907024737488120904803394461783005629699995284442743892515502572153561485765859960331283990326000263043599498649830402,
  50534096766622451708626101032036967900799291841014964941179409999859384081154730330903325856579178706551510119668676779163193982382218799557694344988684026444647467949195329918454279969279096719006461889169022420590152196656469879167518828683594161494766423107167481036143336924380401252127541125079383610542994532106670134625795,
  51337252627266630906449488213621991413380060453937316437972888964538161708642190732693985962370837633745040086045704298557978948493112379723204223778840079761872274672020598719896872970353386806445411528355958332187011963939613373074423916811382047918905927387146831677389921197947735956845470801231732099472714206278324423394821,
  50456366394338816534516887163703305067401313791973195552386131527456753070885215917980282556701163625936865021319432025036846305327255792268562107971275142741531781080658409732223440110478998370213746816291496146019495519911056979022689127835511819830737951387422621610689626069469696510046336893912015057434841184369421152650242,
  51389069976062971455057237845058400515887579209255843271279659383447133464618733268725001540361915370065862528674157316837404690665876030362809670428970993283787034084049056919459755134844493306008221999259569044119361819426500414150525161820742526848450000868700369275862293472635351295594151816935022014576792333944120406476291,
  50404542720399680601101377615338753281253059928575463781942943437357168505691078809709988626278050579523154555252032092073353664809000958550014955065183277404535632299087114003141366063276140090178072562061418816303942014362516048369070985476247133579272980569369088629148269246229629786855441202579672140023434729538696102905349,
  50922710673926416248183107605769983482506318572080929204901456785386083533099561038514384401869525996293179398660822299847280716895283635282920077601176494970343555295290421905091145886192526578826315510512575063713414802736833360499014123303949642654950052052699853842503664269484136025326212993509768442419368835552567238231559,
  73747904525894824597587709031261177034706929432726058301805202800709142403610202863339166833141241489187502973806887667852164895815685814280064805378371059491117128184728876918137198938237361729473318923528277262663797314829349462067821211756931277910859458396201038929261939627393957530594372599545809356716842681928075535353367,
  50715449185223874907814366693003161302523377094860639293765328355881081676034809968323398458239922419739034407298266502301329911266876359165406291508846670893025552568813756688891409576104084862189090979155479780579292065603549139814545707660956669893421619721884302375633809916226146077090626206969194574203648905984462159382027]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem witnessRows_ok : checkRows 89 witnessRows = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem witnessRows_length : witnessRows.length = 417 := by decide +kernel

theorem middleOdd (H : ∀ x < 1369, smallPrime x = true → x.Prime)
    (j : ℕ) (hl : 89 ≤ j) (hu : j < 506) : 73 ≤ r3 (2*j+1) := by
  apply checkRows_bound H witnessRows 89 j witnessRows_ok hl
  · rw [witnessRows_length]
    omega
  · omega


theorem allWindow73 (n : ℕ) (hn : 506 ≤ n) :
    73 ≤ ((Ioc n (2*n-3)).filter Nat.Prime).card := by
  by_cases h : n < 50000
  · exact windowsLower n hn h
  by_cases h' : n < 262144
  · exact (by decide : 73 ≤ 4292).trans (windowsUpper n (by omega) h')
  exact (by decide : 73 ≤ 4292).trans (tailWindow n (by omega))

theorem allWindow4292 (n : ℕ) (hn : 50000 ≤ n) :
    4292 ≤ ((Ioc n (2*n-3)).filter Nat.Prime).card := by
  by_cases h : n < 262144
  · exact windowsUpper n hn h
  exact tailWindow n (by omega)

theorem oddWindow (g : Goldbach) (j : ℕ) :
    ((Ioc j (2*j-3)).filter Nat.Prime).card ≤ r3 (2*j+1) := by
  have h := windowToSplits g (2*j+1) ⟨j,rfl⟩
  rw [show (2*j+1-1)/2=j by omega, show 2*j+1-4=2*j-3 by omega] at h
  exact h

end A347436

open A347436 OMA.S_oeis_a347436 in
theorem OMA.solution : type_of% @OMA.S_oeis_a347436.main := by
  intro g
  refine ⟨goldbachBound g, ?_, ?_⟩
  · rintro _ ⟨j,rfl⟩ hk
    apply (allWindow4292 j ?_).trans (oddWindow g j)
    norm_num at hk
    omega
  · rintro x hx _ ⟨j,rfl⟩
    have hx' := zeroIdx_lt x hx
    by_cases hs : j < 89
    · intro he
      apply firstOdd hs
      rw [← smallCount_eq _ (by omega), he]
      exact hx
    by_cases hm : j < 506
    · have := middleOdd (fun _ h => (smallPrime_iff h).mp) j (by omega) hm
      omega
    have := (allWindow73 j (by omega)).trans (oddWindow g j)
    omega
