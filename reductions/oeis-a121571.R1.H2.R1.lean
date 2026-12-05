import OMAReductions.R_oeis_a121571_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-!
# Fourth powers of distinct primes above Noe's last proposed exception

The infinite assertion reduces to three finite claims with explicit endpoints.
First, a consecutive interval of length 827^4 can be represented using primes
at most 823. For primes above 823 a chain of 225 Lucas certificates supplies
enough earlier fourth powers to double or overlap that interval. Above 2^65
an elementary dyadic bound for primes gives the same extension indefinitely.

Two disjoint finite checks reach down to the last proposed exception. In eight
residue classes there is a choice between cardinalities k and k+65, because
3^4-2^4=65 and the same exchange works after adding 5^4. Describing those
cases in the quotient by 240 gives four shorter windows. Outside the windows
the last finite check concerns only primes at most 827.

Original conjecture: https://oeis.org/A121571.
-/

namespace OMA.R_oeis_a121571_R1_H2_R1

open Finset
open OMA.S_oeis_a121571 (Rep)

private theorem join_early {S : Finset ℕ} (pr : ∀ p ∈ S, p.Prime ∧ 7 ≤ p)
    {e : ℕ} (he : e=16 ∨ e=81 ∨ e=641 ∨ e=706) : Rep ((∑ p ∈ S,p^4)+e) := by
  obtain ⟨T,ht,wt⟩ : ∃ T ⊆ ({2,3,5} : Finset ℕ), (∑ p ∈ T,p^4)=e := by
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨{2},by decide,by decide⟩
    · exact ⟨{3},by decide,by decide⟩
    · exact ⟨{2,5},by decide,by decide⟩
    · exact ⟨{3,5},by decide,by decide⟩
  have small : ({2,3,5} : Finset ℕ) ⊆ (5 : ℕ).primesLE := by decide
  have separate : Disjoint S T := Finset.disjoint_left.mpr fun p hp hp' => by
    have h := (pr p hp).2
    have h' := Nat.le_of_mem_primesLE (small (ht hp'))
    omega
  refine ⟨S ∪ T, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (pr p h).1
    · exact Nat.prime_of_mem_primesLE (small (ht h))
  · rw [Finset.sum_union separate,wt]

private theorem bounded_window (windows : ∀ k q : ℕ, 5 ≤ k → k ≤ 8 → (if k ≤ 6 then 1417710522 else 1417710521) ≤ q →
    q ≤ (if k=5 then 1528486176 else if k=6 then 1659379393 else if k=7 then 1803159181 else 1949626369) →
    ∃ s : Finset ℕ, (∀ p ∈ s,p.Prime ∧ 7 ≤ p) ∧ (s.card=k ∨ s.card=k+65) ∧
       (∑ p ∈ s,p^4)=240*q+s.card) (m : ℕ) (hit : ∃ k q e : ℕ, 5 ≤ k ∧ k ≤ 8 ∧ (e=81 ∨ e=706) ∧
      (if k ≤ 6 then 1417710522 else 1417710521) ≤ q ∧ q ≤ (if k=5 then 1528486176 else if k=6 then 1659379393 else if k=7 then 1803159181 else 1949626369) ∧ m=240*q+k+e) : Rep m := by
  obtain ⟨k,q,e,lo,hi,choice,ql,qh,rfl⟩ := hit
  obtain ⟨S,pr,card,eq⟩ := windows k q lo hi ql qh
  rcases card with card | card
  · have h := join_early pr (e := e) (by omega)
    rwa [eq,card] at h
  · have h := join_early pr (e := e-65) (by omega)
    rw [eq,card] at h
    have switch : 240*q+(k+65)+(e-65)=240*q+k+e := by omega
    rwa [switch] at h


private theorem fourth_lcm_bound {n : ℕ} (hn : n ≠ 0) :
    Nat.lcmUpto n ≤ n ^ n.primesLE.card := by
  rw [Nat.lcmUpto_eq_prod_pow_log]
  calc
    ∏ p ∈ n.primesLE, p ^ p.log n ≤ ∏ _p ∈ n.primesLE, n :=
      Finset.prod_le_prod' (fun p _ => Nat.pow_log_le_self p hn)
    _ = _ := by simp

private theorem fourth_dyadic_prime_count (k : ℕ) :
    2 ^ k ≤ (k + 1) * ((2 ^ k : ℕ).primesLE.card + 1) := by
  have hpos : 0 < 2 ^ k := pow_pos (by decide) _
  have hn : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
  have hlcm := fourth_lcm_bound (n := 2^k) (by positivity)
  have h : 2 ^ (2 ^ k) ≤ (2 : ℕ) ^ ((k+1) + k * (2^k : ℕ).primesLE.card) := calc
    2 ^ (2 ^ k) ≤ (2 ^ k + 1) * Nat.lcmUpto (2 ^ k) := Chebyshev.two_pow_le_mul_lcmUpto _
    _ ≤ 2 ^ (k+1) * (2 ^ k) ^ (2 ^ k : ℕ).primesLE.card := Nat.mul_le_mul hn hlcm
    _ = _ := by rw [pow_add (2 : ℕ) (k+1) (k * (2^k : ℕ).primesLE.card), pow_mul]
  have hz := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  nlinarith

private theorem fourth_many_big_primes {t n : ℕ} (hc : 2*t ≤ n.primesLE.card) :
    t ≤ (n.primesLE.filter (fun p => t ≤ p)).card := by
  have hsub : (n.primesLE.filter (fun p => p < t)) ⊆ Finset.range t := by
    intro p hm
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
  have hsmall : (n.primesLE.filter (fun p => p < t)).card ≤ t := by
    simpa using Finset.card_le_card hsub
  have hpartition := Finset.card_filter_add_card_filter_not (s := n.primesLE) (fun p => t ≤ p)
  simp only [not_le] at hpartition
  omega

private theorem fourth_exponent_margin (l : ℕ) (hl : 13 ≤ l) :
    64 * (5*l + 1) ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih => rw [pow_succ]; omega

private theorem fourth_dyadic_mass {p : ℕ} (hp : 2^65 < p) :
    ∃ T : Finset ℕ, (∀ q ∈ T, q.Prime ∧ 4096 < q ∧ q < p) ∧
      p^4 ≤ ∑ q ∈ T, q^4 := by
  let k := Nat.log 2 (p-1)
  let l := k / 5
  have hk : 65 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  have hl : 13 ≤ l := by dsimp [l]; omega
  have hlk : 5*l ≤ k := by dsimp [l]; omega
  have hku : k+1 ≤ 5*l+5 := by dsimp [l]; omega
  have hsmall : 2^(5*l) ≤ p-1 :=
    (Nat.pow_le_pow_right (by decide) hlk).trans (Nat.pow_log_le_self _ (by omega))
  have hpmax : p ≤ 2^(5*l+5) := by
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p-1)
    change p-1 < 2^(k+1) at ht
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) hku
    omega
  let t := 2^(4*l+4)
  have ht : 4096 < t := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 13 ≤ 4*l+4 by omega)
    change 4096 < 2^(4*l+4)
    omega
  have cnt := fourth_dyadic_prime_count (5*l)
  have hg := fourth_exponent_margin l hl
  have hh : (5*l+1)*(2*t+1) ≤ 2^(5*l) := by
    have hi : 1 ≤ (2 : ℕ)^(4*l) := Nat.one_le_pow _ _ (by decide)
    have hi' : 2 * t + 1 ≤ 64 * 2^(4*l) := by
      dsimp [t]; rw [pow_add]; norm_num; omega
    calc
      _ ≤ (5*l+1) * (64 * 2^(4*l)) := Nat.mul_le_mul_left _ hi'
      _ = (64*(5*l+1))*2^(4*l) := by ring
      _ ≤ 2^l * 2^(4*l) := Nat.mul_le_mul_right _ hg
      _ = 2^(5*l) := by rw [← pow_add]; congr 1; omega
  have hCard : 2*t ≤ (2^(5*l) : ℕ).primesLE.card := by
    have hcomp := hh.trans cnt
    exact Nat.le_of_succ_le_succ ((Nat.le_of_mul_le_mul_left hcomp (by omega)))
  let T := (2^(5*l) : ℕ).primesLE.filter fun p => t ≤ p
  have hmany : t ≤ T.card := fourth_many_big_primes hCard
  refine ⟨T, ?_, ?_⟩
  · intro q hq
    obtain ⟨hqmem, hqt⟩ := Finset.mem_filter.mp hq
    exact ⟨Nat.prime_of_mem_primesLE hqmem, ht.trans_le hqt,
      by have := Nat.le_of_mem_primesLE hqmem; omega⟩
  · calc
      p^4 ≤ (2^(5*l+5))^4 := Nat.pow_le_pow_left hpmax _
      _ = t^5 := by dsimp [t]; rw [← pow_mul, ← pow_mul]; congr 1; omega
      _ = t * t^4 := by ring
      _ ≤ T.card * t^4 := Nat.mul_le_mul_right _ hmany
      _ = ∑ _q ∈ T, t^4 := by simp
      _ ≤ ∑ q ∈ T, q^4 := Finset.sum_le_sum fun q hq =>
        Nat.pow_le_pow_left (Finset.mem_filter.mp hq).2 _

private theorem fourth_fast_pow {M : Type*} [Monoid M] (a : M) (k : ℕ) :
    npowBinRec k a = a^k := by
  induction k with
  | zero => simp [npowBinRec_zero]
  | succ k ih => rw [npowBinRec_succ, ih, pow_succ]

private theorem fourth_test_prime (p a b c : ℕ)
    (cert : p - 1 = 2^b*c ∧ c ≠ 0 ∧
      npowBinRec (p-1) (a : ZMod p) = 1 ∧
      npowBinRec ((p-1)/2) (a : ZMod p) ≠ 1 ∧
      ∀ q ∈ c.primeFactors, npowBinRec ((p-1)/q) (a : ZMod p) ≠ 1) : p.Prime := by
  obtain ⟨hf, hc, ha, ht, H⟩ := cert
  apply lucas_primality p (a : ZMod p) (by simpa only [fourth_fast_pow] using ha)
  intro q hq hdiv
  rw [hf] at hdiv
  rcases hq.dvd_mul.mp hdiv with two | odd
  · have h2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow two)
    subst q
    simpa only [fourth_fast_pow] using ht
  · simpa only [fourth_fast_pow] using H q (Nat.mem_primeFactors.mpr ⟨hq,odd,hc⟩)


private theorem fourth_finite_budget (L : List ℕ) (t c w : ℕ)
    (pr : ∀ q ∈ L, q.Prime)
    (chain : (L.foldr (fun q f (c w : ℕ) => (decide (c < q) && decide (q^4 ≤ w)) && f q (w+q^4))
      (fun _ w => decide (t^4 ≤ w))) c w = true) :
    ∀ p, c < p → p ≤ t → p^4 ≤ w + ∑ q ∈ ((p-1).primesLE \ c.primesLE), q^4 := by
  induction L generalizing c w with
  | nil =>
    intro p _ hpt
    exact le_trans ((Nat.pow_le_pow_left hpt 4).trans (of_decide_eq_true chain)) (Nat.le_add_right _ _)
  | cons q tail ih =>
    change (decide (c < q) && decide (q^4 ≤ w) && _) = true at chain
    simp only [Bool.and_eq_true, decide_eq_true_eq] at chain
    obtain ⟨⟨hcq, hwq⟩, htail⟩ := chain
    intro p hp hpt
    by_cases hpq : p ≤ q
    · exact ((Nat.pow_le_pow_left hpq 4).trans hwq).trans (Nat.le_add_right _ _)
    have hqp : q < p := by omega
    have hind :=  ih q (w+q^4) (fun r hr => pr r (List.mem_cons_of_mem q hr)) htail p hqp hpt
    let U := (p-1).primesLE \ q.primesLE
    have hqU : q ∉ U := by
      intro member
      exact (Finset.mem_sdiff.mp member).2 (Nat.mem_primesLE.mpr ⟨le_rfl, pr q (by simp)⟩)
    have sub : insert q U ⊆ (p-1).primesLE \ c.primesLE := by
      intro r hr
      rcases Finset.mem_insert.mp hr with eq | hu
      · subst r
        apply Finset.mem_sdiff.mpr
        exact ⟨Nat.mem_primesLE.mpr ⟨by omega, pr q (by simp)⟩,
          fun hc => (Nat.le_of_mem_primesLE hc).not_gt hcq⟩
      · rw [Finset.mem_sdiff] at hu ⊢
        exact ⟨hu.1, fun h => hu.2 (Nat.primesLE_mono hcq.le h)⟩
    have mass := Finset.sum_le_sum_of_subset_of_nonneg (f := fun r : ℕ => r^4) sub
      (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert hqU] at mass
    change p^4 ≤ w + q^4 + ∑ r ∈ U, r^4 at hind
    omega

private theorem fourth_extend_block (P : Finset ℕ) (q a b : ℕ) (fresh : q ∉ P)
    (fits : a + q^4 ≤ b+1)
    (old : ∀ m, a ≤ m → m ≤ b → ∃ s ⊆ P, m = ∑ p ∈ s, p^4) :
    ∀ m, a ≤ m → m ≤ b+q^4 → ∃ s ⊆ insert q P, m = ∑ p ∈ s, p^4 := by
  intro m hlo hhi
  by_cases hm : m ≤ b
  · obtain ⟨s,hs,eq⟩ := old m hlo hm
    exact ⟨s, hs.trans (Finset.subset_insert _ _), eq⟩
  · obtain ⟨s,hs,eq⟩ := old (m-q^4) (by omega) (by omega)
    have hq : q ∉ s := fun h => fresh (hs h)
    exact ⟨insert q s, Finset.insert_subset_insert q hs, by rw [Finset.sum_insert hq, ← eq]; omega⟩

private theorem fourth_unbounded_coverage (c a b : ℕ) (hab : a ≤ b)
    (base : ∀ m, a ≤ m → m ≤ b → ∃ s ⊆ c.primesLE, m = ∑ p ∈ s, p^4)
    (budget : ∀ q, c < q → q.Prime →
      a + q^4 ≤ b+1 + ∑ p ∈ ((q-1).primesLE \ c.primesLE), p^4) :
    ∀ m, a ≤ m → ∃ s : Finset ℕ, (∀ p ∈ s, p.Prime) ∧ m = ∑ p ∈ s, p^4 := by
  have finite : ∀ n, c ≤ n → ∀ m, a ≤ m →
      m ≤ b + ∑ p ∈ (n.primesLE \ c.primesLE), p^4 →
      ∃ s ⊆ n.primesLE, m = ∑ p ∈ s, p^4 := by
    intro n hcn
    induction n, hcn using Nat.le_induction with
    | base => simpa using base
    | succ n hn ih =>
      by_cases hq : (n+1).Prime
      · have qold : n+1 ∉ n.primesLE := Nat.notMem_primesLE _
        have qc : n+1 ∉ c.primesLE := fun h => (Nat.le_of_mem_primesLE h).not_gt (by omega)
        have fits := budget (n+1) (by omega) hq
        simp only [Nat.add_sub_cancel] at fits
        have hext := fourth_extend_block n.primesLE (n+1) a
          (b + ∑ p ∈ (n.primesLE \ c.primesLE), p^4) qold (by omega) ih
        rw [Nat.primesLE_succ, if_pos hq]
        have hdiff : insert (n+1) n.primesLE \ c.primesLE =
            insert (n+1) (n.primesLE \ c.primesLE) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]; grind
        rw [hdiff, Finset.sum_insert (fun h => qold (Finset.mem_sdiff.mp h).1)]
        simpa only [add_assoc, add_left_comm, add_comm] using hext
      · simpa only [Nat.primesLE_succ, if_neg hq] using ih
  intro m ham
  obtain ⟨p,hpl,hprime⟩ := Nat.exists_infinite_primes (max (c+1) m)
  have cp : c < p := by omega
  have mp : m ≤ p := by omega
  have mem : p ∈ p.primesLE \ c.primesLE := Finset.mem_sdiff.mpr
    ⟨Nat.mem_primesLE.mpr ⟨le_rfl,hprime⟩, fun h => (Nat.le_of_mem_primesLE h).not_gt cp⟩
  have hmass := Finset.single_le_sum (f := fun p : ℕ => p^4) (fun r _ => Nat.zero_le _) mem
  have pm : p ≤ p^4 := Nat.le_self_pow (by decide) _
  obtain ⟨s,hs,eq⟩ := finite p cp.le m ham (by omega)
  exact ⟨s, fun q hq => Nat.prime_of_mem_primesLE (hs hq), eq⟩


private theorem fourth_certified_rows (xs : List (ℕ × ℕ × ℕ × ℕ))
    (h : ∀ x ∈ xs, let p := x.1; let a := x.2.1; let b := x.2.2.1; let c := x.2.2.2
      p - 1 = 2^b*c ∧ c ≠ 0 ∧
      npowBinRec (p-1) (a : ZMod p) = 1 ∧
      npowBinRec ((p-1)/2) (a : ZMod p) ≠ 1 ∧
      ∀ q ∈ c.primeFactors, npowBinRec ((p-1)/q) (a : ZMod p) ≠ 1) :
    ∀ p ∈ xs.map Prod.fst, p.Prime := by
  intro p hp
  obtain ⟨⟨q,g,b,c⟩,hrow,rfl⟩ := List.mem_map.mp hp
  exact fourth_test_prime q g b c (h _ hrow)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem fourth_concrete_budget :
    ∀ p, 823 < p → p ≤ 2^65 →
      p^4 ≤ 467758877041 + ∑ q ∈ ((p-1).primesLE \ (823 : ℕ).primesLE), q^4 := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (827,2,1,413),
    (983,5,1,491),
    (1163,5,1,581),
    (1381,2,2,345),
    (1637,2,2,409),
    (1951,3,1,975),
    (2311,3,1,1155),
    (2753,3,6,43),
    (3271,3,1,1635),
    (3889,11,4,243),
    (4621,2,2,1155),
    (5483,2,1,2741),
    (6529,7,7,51),
    (7759,3,1,3879),
    (9221,2,2,2305),
    (10957,5,2,2739),
    (13037,2,2,3259),
    (15497,3,3,1937),
    (18433,5,11,9),
    (21881,3,3,2735),
    (26041,13,3,3255),
    (30937,15,3,3867),
    (36721,37,4,2295),
    (43649,3,7,341),
    (51713,3,9,101),
    (61553,3,4,3847),
    (73121,3,5,2285),
    (86753,3,5,2711),
    (102913,5,9,201),
    (122561,3,6,1915),
    (145601,23,6,2275),
    (173249,3,6,2707),
    (205633,5,6,3213),
    (244481,3,8,955),
    (288257,3,9,563),
    (344321,3,8,1345),
    (409217,3,7,3197),
    (484609,19,8,1893),
    (577537,5,12,141),
    (686593,5,9,1341),
    (814337,3,8,3181),
    (967937,3,8,3781),
    (1146881,3,15,35),
    (1366529,3,9,2669),
    (1623553,10,9,3171),
    (1923073,5,11,939),
    (2288641,14,10,2235),
    (2721793,5,11,1329),
    (3237889,13,11,1581),
    (3850241,3,14,235),
    (4550657,3,12,1111),
    (5425153,5,11,2649),
    (6402049,7,12,1563),
    (7643137,5,13,933),
    (9080833,7,12,2217),
    (10780673,3,15,329),
    (12820481,3,13,1565),
    (15228929,3,13,1859),
    (18063361,11,13,2205),
    (21495809,3,19,41),
    (25550849,3,13,3119),
    (30375937,10,15,927),
    (35946497,3,15,1097),
    (42811393,5,14,2613),
    (50839553,5,14,3103),
    (60506113,5,14,3693),
    (71729153,3,15,2189),
    (85426177,5,15,2607),
    (101253121,11,16,1545),
    (120586241,6,20,115),
    (142344193,7,18,543),
    (169869313,5,21,81),
    (201916417,5,16,3081),
    (239861761,11,18,915),
    (284950529,3,18,1087),
    (337248257,3,17,2573),
    (401473537,5,17,3063),
    (475267073,3,18,1813),
    (564658177,5,19,1077),
    (666894337,5,22,159),
    (795082753,5,18,3033),
    (946339841,3,19,1805),
    (1122500609,3,19,2141),
    (1336410113,3,19,2549),
    (1583874049,17,19,3021),
    (1874329601,3,19,3575),
    (2233466881,11,21,1065),
    (2656043009,3,20,2533),
    (3140485121,3,20,2995),
    (3738173441,6,20,3565),
    (4410310657,10,21,2103),
    (5251268609,3,24,313),
    (6247415809,7,21,2979),
    (7430209537,10,21,3543),
    (8837398529,3,22,2107),
    (10485760001,3,24,625),
    (12457082881,7,23,1485),
    (14822670337,10,23,1767),
    (17356029953,3,23,2069),
    (20602421249,3,26,307),
    (24536678401,17,23,2925),
    (29158801409,3,25,869),
    (34527510529,13,25,1029),
    (41137733633,3,26,613),
    (48687480833,3,25,1451),
    (57898172417,3,24,3451),
    (68400709633,5,24,4077),
    (81637933057,5,25,2433),
    (96905199617,5,28,361),
    (114756157441,11,27,855),
    (136197439489,7,25,4059),
    (161732362241,3,27,1205),
    (192535330817,3,26,2869),
    (228975443969,3,28,853),
    (272260661249,3,26,4057),
    (320914587649,7,27,2391),
    (382386307073,6,27,2849),
    (454998097921,7,28,1695),
    (538347307009,13,27,4011),
    (641829175297,5,28,2391),
    (761014517761,23,28,2835),
    (906238099457,3,32,211),
    (1076963049473,3,30,1003),
    (1279900254209,3,33,149),
    (1518270939137,3,31,707),
    (1805496877057,7,29,3363),
    (2131914391553,3,29,3971),
    (2515777093633,5,30,2343),
    (3006477107201,12,34,175),
    (3570191564801,6,30,3325),
    (4246648913921,3,30,3955),
    (5022964252673,3,31,2339),
    (5937792286721,3,31,2765),
    (7080253587457,11,31,3297),
    (8426725834753,5,33,981),
    (9985798963201,7,32,2325),
    (11832634900481,3,32,2755),
    (14100377632769,3,32,3283),
    (16612933500929,3,34,967),
    (19756849561601,3,35,575),
    (23527830847489,7,33,2739),
    (27874337751041,6,33,3245),
    (33114197852161,7,33,3855),
    (39290360823809,3,34,2287),
    (46540265619457,20,34,2709),
    (55061480734721,3,34,3205),
    (65008624992257,3,37,473),
    (75969381531649,13,35,2211),
    (90881507983361,3,35,2645),
    (108198816120833,3,35,3149),
    (128711579926529,3,36,1873),
    (152625957830657,3,36,2221),
    (181488138059777,3,36,2641),
    (215504279044097,3,42,49),
    (256529806655489,3,36,3733),
    (302228258684929,7,37,2199),
    (359402863329281,3,37,2615),
    (423861732507649,13,39,771),
    (506325104590849,13,39,921),
    (600333348765697,17,41,273),
    (712758412705793,3,38,2593),
    (847173709201409,3,39,1541),
    (986261930115073,5,40,897),
    (1178676464975873,3,44,67),
    (1358446616117249,6,39,2471),
    (1636073302130689,17,44,93),
    (1947235092791297,3,40,1771),
    (2303476860190721,6,40,2095),
    (2728987860140033,3,41,1241),
    (3250156371705857,3,42,739),
    (3860385325121537,3,40,3511),
    (4480509883187201,3,40,4075),
    (5354621627269121,3,41,2435),
    (6377167441100801,3,43,725),
    (7505266371198977,3,41,3413),
    (8958820743118849,19,42,2037),
    (10652068649893889,3,43,1211),
    (12591607161290753,5,42,2863),
    (15006134695886849,3,44,853),
    (17710933300215809,3,42,4027),
    (20846740462632961,11,44,1185),
    (24954515904004097,3,43,2837),
    (29238213205819393,5,45,831),
    (35017246321410049,13,43,3981),
    (41130530971844609,3,45,1169),
    (48923869389520897,5,44,2781),
    (58159767062839297,5,45,1653),
    (68838223991799809,3,44,3913),
    (80431474595069953,5,46,1143),
    (96053335802511361,11,46,1365),
    (114384393660792833,3,45,3251),
    (135600570030358529,3,46,1927),
    (159033361841520641,3,48,565),
    (189784503047159809,7,46,2697),
    (223631868996616193,3,47,1589),
    (267260490386767873,10,47,1899),
    (316518611311132673,3,47,2249),
    (374924668978593793,7,50,333),
    (446700788039811073,5,48,1587),
    (529313693704388609,3,47,3761),
    (626844773134630913,3,48,2227),
    (744782788376395777,5,49,1323),
    (882705526964617217,5,54,49),
    (1052153462944432129,11,49,1869),
    (1246371196874784769,7,50,1107),
    (1458603329314619393,3,49,2591),
    (1749648455233437697,5,51,777),
    (2076722378171219969,3,49,3689),
    (2465720795985346561,19,51,1095),
    (2867667062728163329,11,50,2547),
    (3445253714938429441,13,52,765),
    (4097149761000308737,5,50,3639),
    (4854880398305394689,3,53,539),
    (5606981536076267521,13,52,1245),
    (6606780653352517633,10,52,1467),
    (7908320945662590977,3,54,439),
    (9380998023812743169,3,52,2083),
    (11177934275133571073,3,53,1241),
    (13177532509686071297,3,53,1463),
    (15717562699523031041,3,53,1745),
    (18698945652842299393,5,55,519),
    (21941537384549056513,5,55,609),
    (26120877838748876801,3,55,725),
    (30768592654195228673,3,56,427),
    (36749372959343247361,26,57,255)]
  have primes : ∀ q ∈ rows.map Prod.fst, q.Prime :=
    fourth_certified_rows rows (by dsimp only [rows]; decide +kernel)
  apply fourth_finite_budget (rows.map Prod.fst) (2^65) 823 467758877041 primes
  dsimp only [rows]
  decide +kernel


/-- A consecutive interval made only from primes up to 823. -/
def H1 : Prop := ∀ m : ℕ, 467910329514 ≤ m → m ≤ 935669206554 →
    ∃ s ⊆ (823 : ℕ).primesLE, m=∑ p ∈ s,p^4

/-- Below the consecutive interval, all cases outside the four quotient windows. -/
def H2 : Prop := ∀ m : ℕ, 340250525752 < m → m < 467910329514 →
    (¬ (∃ k q e : ℕ, 5 ≤ k ∧ k ≤ 8 ∧ (e=81 ∨ e=706) ∧
      (if k ≤ 6 then 1417710522 else 1417710521) ≤ q ∧ q ≤ (if k=5 then 1528486176 else if k=6 then 1659379393 else if k=7 then 1803159181 else 1949626369) ∧ m=240*q+k+e)) →
    ∃ s ⊆ (827 : ℕ).primesLE, m=∑ p ∈ s,p^4

/-- Each quotient in a window has a representation with either k or k+65
primes at least seven. The two possible cardinalities allow a 2-for-3 exchange. -/
def H3 : Prop := ∀ k q : ℕ, 5 ≤ k → k ≤ 8 → (if k ≤ 6 then 1417710522 else 1417710521) ≤ q →
    q ≤ (if k=5 then 1528486176 else if k=6 then 1659379393 else if k=7 then 1803159181 else 1949626369) →
    ∃ s : Finset ℕ, (∀ p ∈ s,p.Prime ∧ 7 ≤ p) ∧ (s.card=k ∨ s.card=k+65) ∧
       (∑ p ∈ s,p^4)=240*q+s.card

theorem main : H1 → H2 → H3 → OMA.R_oeis_a121571_R1.H2 := by
  intro core other windows m above
  by_cases early : m < 467910329514
  · by_cases hit : ∃ k q e : ℕ, 5 ≤ k ∧ k ≤ 8 ∧ (e=81 ∨ e=706) ∧
        (if k ≤ 6 then 1417710522 else 1417710521) ≤ q ∧ q ≤ (if k=5 then 1528486176 else if k=6 then 1659379393 else if k=7 then 1803159181 else 1949626369) ∧ m=240*q+k+e
    · exact bounded_window windows m hit
    · obtain ⟨s,hs,eq⟩ := other m above early hit
      exact ⟨s,fun p hp => Nat.prime_of_mem_primesLE (hs hp),eq⟩
  · apply fourth_unbounded_coverage 823 467910329514 935669206554 (by decide) core _ m (by omega)
    intro q hq _
    by_cases small : q ≤ 2^65
    · have h := fourth_concrete_budget q hq small
      omega
    · obtain ⟨T,hT,hw⟩ := fourth_dyadic_mass (p := q) (by omega)
      have sub : T ⊆ (q-1).primesLE \ (823 : ℕ).primesLE := by
        intro p hp
        obtain ⟨pr,hlo,hhi⟩ := hT p hp
        exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,pr⟩,
          fun h => by have ht := Nat.le_of_mem_primesLE h; omega⟩
      have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => p^4) sub
        (fun _ _ _ => Nat.zero_le _)
      omega

end OMA.R_oeis_a121571_R1_H2_R1
