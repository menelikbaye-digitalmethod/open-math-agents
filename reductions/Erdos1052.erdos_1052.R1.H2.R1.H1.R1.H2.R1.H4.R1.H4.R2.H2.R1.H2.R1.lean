import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Successors of the odd prime divisors of the nineteen source

In the sole-nineteen branch every odd core prime either has an ordinary simple successor or has the form 2·19^j−1. In the latter case its exponent is constrained between the dyadic and odd parts of the exponent of nineteen. Even in this case the primes of the lowest dyadic factor supply distinct simple successors outside both large sources.
-/

/- Prime divisors of successive powers of nineteen and their forced simple successors. -/
namespace NineteenDepth
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
-- Binary modular exponentiation and the Lucas test, following the verifier
-- in the merged reduction of MSE 4756846.
set_option maxRecDepth 12000 in
private theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

private theorem cert_iter (q v : ℕ) (L : List ℕ)
    (cert : List.IsChain (fun x y : ℕ => x*x%q=y) (v::L)) :
    ((fun x : ℕ => x*x%q)^[L.length]) v=L.getLastD v := by
  induction L generalizing v with
  | nil => rfl
  | cons y L ih =>
    obtain ⟨first,rest⟩ := List.isChain_cons_cons.mp cert
    rw [List.length_cons,Function.iterate_succ_apply, List.getLastD_cons]
    rw [first]; exact ih y rest

private theorem mod_witness (q k : ℕ) (hq : 1<q)
    (test : ((fun v : ℕ => v*v%q)^[k]) (19%q) = q-1) : q∣19^(2^k)+1 := by
  have h (j : ℕ) : ((fun v : ℕ => v*v%q)^[j]) (19%q) = 19^(2^j)%q := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',ih,pow_succ,pow_mul,pow_two]
      exact (Nat.mul_mod _ _ q).symm
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod,←h k,test,Nat.mod_eq_of_lt hq]
  have : q-1+1=q := by omega
  simp [this]

set_option maxRecDepth 10000 in
private theorem prime563377 : Nat.Prime 563377 := by
  apply prime_of_cert 563377 15 [2, 2, 2, 2, 3, 11, 11, 97] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime151681 : Nat.Prime 151681 := by
  apply prime_of_cert 151681 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 79] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime9509784532697089 : Nat.Prime 9509784532697089 := by
  apply prime_of_cert 9509784532697089 31 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 191, 631, 19819] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime1209139201 : Nat.Prime 1209139201 := by
  apply prime_of_cert 1209139201 31 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 41] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime206158430209 : Nat.Prime 206158430209 := by
  apply prime_of_cert 206158430209 22 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime25049627 : Nat.Prime 25049627 := by
  apply prime_of_cert 25049627 2 [2, 7, 379, 4721] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime310062279032833 : Nat.Prime 310062279032833 := by
  apply prime_of_cert 310062279032833 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 47] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime6755717 : Nat.Prime 6755717 := by
  apply prime_of_cert 6755717 2 [2, 2, 11, 19, 8081] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime4190030797741 : Nat.Prime 4190030797741 := by
  apply prime_of_cert 4190030797741 10 [2, 2, 3, 5, 10337, 6755717] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact prime6755717 | norm_num
set_option maxRecDepth 10000 in
private theorem prime259238453550514177 : Nat.Prime 259238453550514177 := by
  apply prime_of_cert 259238453550514177 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 307] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem exclude {n k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19) (h5n : 5∣n) (h13 : ¬13∣n)
    (hk : k∈({3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,22,23,26,30,32,35,39,40,43,44,48,50}:Finset ℕ)) :
    n.factorization 19 % (2*2^k) ≠ 2^k := by
  intro eq
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({19}:Finset ℕ))
  obtain ⟨hn19,thin⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 19),hn19,hn.2.ne'⟩) (by decide) thin
  obtain ⟨child,_,uniq,_,_,nosq,core,_⟩ := facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 19)) E
  have m5 : 5∈P := by
    simp only [P,Finset.mem_filter,Finset.mem_erase,Nat.mem_primeFactors,Finset.mem_singleton];exact ⟨⟨by decide,by decide,h5n,hn.2.ne'⟩,by decide⟩
  have ban (r : ℕ) (mem : r∈P) (r5 : r≠5) (r3 : r%3=2) : False :=
    r5 (uniq 3 (by decide) (by decide) (by decide) r mem 5 m5 (by omega) (by decide))
  have root (q : ℕ) (pr : q.Prime) (q2 : q≠2) (q19 : q≠19)
      (div : q∣19^(2^k)+1) : q∈P :=
    core q pr q2 (by simpa only [Finset.mem_singleton] using q19)
      ((by simpa only [Nat.add_comm] using div : q∣1+19^(2^k)).trans (one_add_pow_dvd_of_odd_mul eq))
  have bad (D : ℕ) (rd : D%3=2) (h2 : ¬2∣D) (h5 : ¬5∣D) (div : D∣19^(2^k)+1) : False := by
    obtain ⟨r,rp,hd,rm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 D rd
    exact ban r (root r rp (fun e => h2 (e ▸ hd)) (by omega) (hd.trans div)) (fun e => h5 (e ▸ hd)) rm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst k
  · have d := mod_witness 563377 3 (by decide) (cert_iter 563377 (19%563377) [361, 130321, 563376] (by decide +kernel))
    have m563377 := root 563377 prime563377 (by decide) (by decide) d
    have m101 := child 101 (by norm_num) (by decide) (by decide) 563377 m563377 (by decide)
    exact ban 101 m101 (by decide) (by decide)
  · have d := mod_witness 97 4 (by decide) (cert_iter 97 (19%97) [70, 50, 75, 96] (by decide +kernel))
    have m97 := root 97 (by norm_num) (by decide) (by decide) d
    exact nosq 7 (by norm_num) (by decide) (by decide) 97 m97 (by decide)
  · have d := mod_witness 151681 5 (by decide) (cert_iter 151681 (19%151681) [361, 130321, 144833, 25675, 151680] (by decide +kernel))
    have m151681 := root 151681 prime151681 (by decide) (by decide) d
    have m149 := child 149 (by norm_num) (by decide) (by decide) 151681 m151681 (by decide)
    exact ban 149 m149 (by decide) (by decide)
  · have d := mod_witness 36097 6 (by decide) (cert_iter 36097 (19%36097) [361, 22030, 32832, 11610, 5902, 36096] (by decide +kernel))
    have m36097 := root 36097 (by norm_num) (by decide) (by decide) d
    have m18049 := child 18049 (by norm_num) (by decide) (by decide) 36097 m36097 (by decide)
    exact nosq 5 (by norm_num) (by decide) (by decide) 18049 m18049 (by decide)
  · have d := mod_witness 257 7 (by decide) (cert_iter 257 (19%257) [104, 22, 227, 129, 193, 241, 256] (by decide +kernel))
    exact bad 257 (by decide) (by decide) (by decide) d
  · have d := mod_witness 295667201 8 (by decide) (cert_iter 295667201 (19%295667201) [361, 130321, 130532584, 198072901, 230432719, 209149726, 2899075, 295667200] (by decide +kernel))
    exact bad 295667201 (by decide) (by decide) (by decide) d
  · have d := mod_witness 2191178753 9 (by decide) (cert_iter 2191178753 (19%2191178753) [361, 130321, 1645311770, 767006494, 1279796580, 1487205638, 1842284257, 955188900, 2191178752] (by decide +kernel))
    exact bad 2191178753 (by decide) (by decide) (by decide) d
  · have d := mod_witness 3901455554561 10 (by decide) (cert_iter 3901455554561 (19%3901455554561) [361, 130321, 16983563041, 280439283297, 2989395470825, 3063427653731, 953957973868, 1573830425363, 1420402772779, 3901455554560] (by decide +kernel))
    exact bad 3901455554561 (by decide) (by decide) (by decide) d
  · have d := mod_witness 286721 11 (by decide) (cert_iter 286721 (19%286721) [361, 130321, 218048, 280642, 253953, 258400, 120404, 222735, 119037, 55549, 286720] (by decide +kernel))
    exact bad 286721 (by decide) (by decide) (by decide) d
  · have d := mod_witness 3141385388033 12 (by decide) (cert_iter 3141385388033 (19%3141385388033) [361, 130321, 16983563041, 960269445918, 3010011316069, 1025985725103, 1341075073610, 53112217877, 369384967512, 404267305289, 278238365458, 3141385388032] (by decide +kernel))
    exact bad 3141385388033 (by decide) (by decide) (by decide) d
  · have d := mod_witness 9509784532697089 13 (by decide) (cert_iter 9509784532697089 (19%9509784532697089) [361, 130321, 16983563041, 138906385761222, 5000357694570654, 1200929654115814, 7433030209187144, 7577803899391905, 354912621975870, 2745066014682833, 3871288288892587, 4127660882246535, 9509784532697088] (by decide +kernel))
    have m9509784532697089 := root 9509784532697089 prime9509784532697089 (by decide) (by decide) d
    have m269 := child 269 (by norm_num) (by decide) (by decide) 9509784532697089 m9509784532697089 (by decide)
    exact ban 269 m269 (by decide) (by decide)
  · have d := mod_witness 65537 14 (by decide) (cert_iter 65537 (19%65537) [361, 64784, 42713, 46900, 57206, 1878, 53423, 11653, 65282, 65025, 65533, 16, 256, 65536] (by decide +kernel))
    exact bad 65537 (by decide) (by decide) (by decide) d
  · have d := mod_witness 1209139201 15 (by decide) (cert_iter 1209139201 (19%1209139201) [361, 130321, 55614227, 442825559, 606803958, 724531278, 201761913, 120687151, 870114721, 791752226, 746022561, 247810474, 854814054, 883217263, 1209139200] (by decide +kernel))
    have m1209139201 := root 1209139201 prime1209139201 (by decide) (by decide) d
    have m47 := child 47 (by norm_num) (by decide) (by decide) 1209139201 m1209139201 (by decide)
    exact ban 47 m47 (by decide) (by decide)
  · have d := mod_witness 29616504833 16 (by decide) (cert_iter 29616504833 (19%29616504833) [361, 130321, 16983563041, 15995004450, 13201250548, 26617777244, 16382012883, 22582731884, 22736972826, 8631199561, 26592165030, 26308595011, 12539342245, 20311438511, 2519129769, 29616504832] (by decide +kernel))
    exact bad 29616504833 (by decide) (by decide) (by decide) d
  · have d := mod_witness 52166657 17 (by decide) (cert_iter 52166657 (19%52166657) [361, 130321, 29399516, 42197950, 37333071, 18226043, 31326911, 29654251, 13322233, 22160976, 2110123, 38400208, 17520755, 23820588, 32810754, 14202896, 52166656] (by decide +kernel))
    exact bad 52166657 (by decide) (by decide) (by decide) d
  · have d := mod_witness 1671522942977 18 (by decide) (cert_iter 1671522942977 (19%1671522942977) [361, 130321, 16983563041, 1277660488647, 219608452536, 519089923636, 632164345712, 513296237367, 1272335092843, 721507990271, 843516994304, 326564711009, 182865145744, 251947804393, 1126652396617, 209917686223, 717268115660, 1671522942976] (by decide +kernel))
    exact bad 1671522942977 (by decide) (by decide) (by decide) d
  · have d := mod_witness 645922817 22 (by decide) (cert_iter 645922817 (19%645922817) [361, 130321, 189569799, 221808942, 194512293, 420614946, 593671851, 138258968, 330321938, 456763791, 448497301, 375292734, 55660071, 21011039, 59507067, 37128749, 24115993, 610945870, 609046188, 560629312, 459679666, 645922816] (by decide +kernel))
    exact bad 645922817 (by decide) (by decide) (by decide) d
  · have d := mod_witness 1396216692737 23 (by decide) (cert_iter 1396216692737 (19%1396216692737) [361, 130321, 16983563041, 503673565809, 1377644550787, 594527066467, 1332276416566, 966416259450, 1019084067124, 784393998515, 973129975547, 584849761828, 71494532459, 553945997436, 259566467044, 547867686392, 195089299427, 1115034322016, 254804299821, 1268611110794, 1379738771876, 1020621786733, 1396216692736] (by decide +kernel))
    exact bad 1396216692737 (by decide) (by decide) (by decide) d
  · have d := mod_witness 14361296897 26 (by decide) (cert_iter 14361296897 (19%14361296897) [361, 130321, 2622266144, 12288639696, 5832180543, 329156012, 2779319873, 10813821028, 10912791321, 5712425273, 12255283231, 1848011442, 1797476707, 11132270204, 10044991688, 2193326785, 6858163077, 11129528477, 5848323747, 8965427130, 6946505257, 341420193, 2257181443, 7573790207, 11065830865, 14361296896] (by decide +kernel))
    exact bad 14361296897 (by decide) (by decide) (by decide) d
  · have d := mod_witness 40136847338242049 30 (by decide) (cert_iter 40136847338242049 (19%40136847338242049) [361, 130321, 16983563041, 18028595013803567, 25883138421221523, 33948283799561399, 35082479620940617, 27198059034671112, 9637253854977544, 4711939547882716, 30972419668772957, 37804845953168457, 31913154273531048, 14722913863972423, 5720546435005498, 24295893244739991, 16779762818709986, 37711871425549068, 35352750103343423, 2988899254532359, 22003338179187052, 31352769294690718, 24378312444782388, 10515687163727484, 7370634714625578, 7334619079623631, 21790523175270095, 26226107768736038, 630303200601881, 40136847338242048] (by decide +kernel))
    exact bad 40136847338242049 (by decide) (by decide) (by decide) d
  · have d := mod_witness 206158430209 32 (by decide) (cert_iter 206158430209 (19%206158430209) [361, 130321, 16983563041, 107612472890, 33480095084, 202011665358, 146113918503, 78671645073, 10763674592, 1667753438, 19230691087, 146282422021, 6830199518, 61393407630, 58475063608, 140964364218, 38194654797, 193602815887, 88578661682, 193655369779, 183203089702, 133524574517, 99212814560, 50203256669, 184286729850, 44394016489, 155712712611, 150583576955, 98425511888, 174345877870, 118568735544, 206158430208] (by decide +kernel))
    have m206158430209 := root 206158430209 prime206158430209 (by decide) (by decide) d
    have m25049627 := child 25049627 prime25049627 (by decide) (by decide) 206158430209 m206158430209 (by decide)
    exact ban 25049627 m25049627 (by decide) (by decide)
  · have d := mod_witness 95400706931949569 35 (by decide) (cert_iter 95400706931949569 (19%95400706931949569) [361, 130321, 16983563041, 45076512337620594, 68275905092621970, 45504084072346829, 60508065126507908, 3429989782136501, 58241941226362935, 39151261461881973, 62008852495398140, 81494131194103523, 73233584764940319, 85963930843594215, 52934643390561191, 21384738363468150, 6518740708404134, 87776819101147483, 75326625881028496, 7438430748653616, 15815034319354897, 15225864445642999, 95063922331790384, 34940358677387937, 74083639778994097, 34704808046749299, 15233976393328315, 58427217025631309, 60480110310881629, 22474292293697799, 28476448452682068, 17423792753086349, 25523920186472045, 72184432797646614, 95400706931949568] (by decide +kernel))
    exact bad 95400706931949569 (by decide) (by decide) (by decide) d
  · have d := mod_witness 225399883694081 39 (by decide) (cert_iter 225399883694081 (19%225399883694081) [361, 130321, 16983563041, 112602793735034, 114341707152238, 58207775990882, 3931445881282, 224559591401383, 41569273517287, 34255852239684, 135942189751707, 7841551597826, 213281008076616, 196032222389353, 206396305930802, 63363389216837, 113833831115947, 26280761380022, 50913253465299, 1043357785040, 32402912012134, 31990657018592, 52775532431647, 25497740675045, 116014365107022, 68724032963402, 94291672613417, 11370450019427, 30151644001277, 175470396664219, 45051477798352, 21694325478599, 123608070347208, 143452975411720, 206050635303745, 47068944083668, 22221394472306, 16088671686055, 225399883694080] (by decide +kernel))
    exact bad 225399883694081 (by decide) (by decide) (by decide) d
  · have d := mod_witness 310062279032833 40 (by decide) (cert_iter 310062279032833 (19%310062279032833) [361, 130321, 16983563041, 87314026645604, 36024701257967, 101820215209520, 94969885539422, 208467528412041, 15022192110956, 176850979017081, 92384836472462, 145105761992841, 217108787582900, 220288878305998, 266070384672029, 108857708624313, 215254288768818, 177395689061837, 240361759877175, 9192743550312, 76287728290113, 296535446313201, 301261684716161, 75625562973838, 100887868630182, 184943595495005, 238620257652100, 253067963667986, 246940947790699, 268761670331860, 295173476529798, 15042299456520, 150309413219059, 156193683451296, 123903128011588, 62201086548289, 306903785246575, 1877070115246, 278559356082322, 310062279032832] (by decide +kernel))
    have m310062279032833 := root 310062279032833 prime310062279032833 (by decide) (by decide) d
    have m4190030797741 := child 4190030797741 prime4190030797741 (by decide) (by decide) 310062279032833 m310062279032833 (by decide)
    have m653 := child 653 (by norm_num) (by decide) (by decide) 4190030797741 m4190030797741 (by decide)
    exact ban 653 m653 (by decide) (by decide)
  · have d := mod_witness 259238453550514177 43 (by decide) (cert_iter 259238453550514177 (19%259238453550514177) [361, 130321, 16983563041, 168253219449402857, 142526375487173437, 2957214180502597, 98692523452199010, 28948240124476312, 255960383082858190, 194067531488159504, 240418050766978393, 55221235232147420, 110431194675598206, 184009667769861334, 237663976315155892, 9503526182647453, 108420731810011612, 36489158791707448, 7501640471244145, 223640976421154730, 105877698743269310, 150365367885258551, 253964180702225254, 213260200576586798, 183570500621057588, 17835457455434602, 20676945165969941, 196210177722796877, 141181576369946012, 129511466514154207, 119531113147116994, 160717762132992291, 95667213769890166, 201194068020085441, 90941416756811225, 131781218342728453, 84785179354011544, 169119393345679229, 18040128006266561, 7049993073981020, 113217528285821626, 240443002927122120, 259238453550514176] (by decide +kernel))
    have m259238453550514177 := root 259238453550514177 prime259238453550514177 (by decide) (by decide) d
    have m13 := child 13 (by norm_num) (by decide) (by decide) 259238453550514177 m259238453550514177 (by decide)
    exact h13 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (show 13∈P from m13)).1))
  · have d := mod_witness 2732629442651226113 44 (by decide) (cert_iter 2732629442651226113 (19%2732629442651226113) [361, 130321, 16983563041, 1515322089242425816, 1621116299390366235, 2187871311158730934, 1927756566280920396, 2716378815814265148, 2383561370864933302, 747180029720390097, 511559535672621755, 2047249354050893133, 1973045122891066998, 451841291296750753, 705963736839756713, 2071961589563258324, 194314346686391084, 2420262851588556563, 2417385582166455376, 879158645766891307, 317651542907436053, 533219413026237515, 2018354510364840633, 2601977190357613241, 436280370348799182, 465718048883871473, 231857143920408872, 4479113588715710, 2533062500716680848, 1610009836454538475, 1056875838807122845, 378096074475300445, 341155859791942409, 2689997006844862118, 1234686661356350576, 1258561685641264399, 1991221586878846652, 1200500476901997239, 1232679136714128319, 13026398861468838, 1400045846212652248, 2424206998902300408, 1686519060792200825, 2732629442651226112] (by decide +kernel))
    exact bad 2732629442651226113 (by decide) (by decide) (by decide) d
  · have d := mod_witness 7881299347898369 48 (by decide) (cert_iter 7881299347898369 (19%7881299347898369) [361, 130321, 16983563041, 1620033236659019, 1344388258437196, 6580437400671927, 6448184482169362, 958027297687891, 4983701244096737, 5365486275272935, 2633278428022224, 2711215797126038, 6312983263122515, 1679119006205117, 7470841222119919, 1698110058461856, 7858787322194195, 216205359949139, 3688080598302202, 68686311981220, 7110214784255226, 6705275495909633, 4466367515665414, 3932603236792462, 4539843707943241, 5970786204116815, 2590811106062391, 1874353849889362, 7342208828070976, 7595212625672084, 212841794194887, 7296890827263591, 494612481084935, 4274148829811435, 3934886772521408, 6779273088943800, 2760111347797767, 1190351250947875, 2444194180122650, 4927965427010604, 518535074106883, 6787107095106898, 1856960706421821, 2980083215312821, 4983846101435091, 1057325529943083, 3155418632819211, 7881299347898368] (by decide +kernel))
    exact bad 7881299347898369 (by decide) (by decide) (by decide) d
  · have d := mod_witness 31525197391593473 50 (by decide) (cert_iter 31525197391593473 (19%31525197391593473) [361, 130321, 16983563041, 17382631932483204, 3976893527983772, 22402590369478382, 399270127299751, 6930811248333, 26801656315890224, 3997136294045767, 14837303569819408, 1973755347509923, 16393349991693975, 17161049675873799, 20787909921950678, 1522322812186515, 9466153203139512, 13739764817691971, 7482100563505028, 25454074655538070, 17943115067172789, 31269982518514087, 5319867029491553, 30642629060489416, 14735165253883171, 20382911028749117, 13463373380799064, 12157802289834387, 1040660470794143, 23508655663063610, 9675418877815462, 6350254742879659, 17336698186778506, 9795603291424695, 11212550335677554, 11614751921618868, 21685430202658861, 693201370354899, 17820182277197035, 30867566501610651, 755320428846925, 20037408102636093, 3614348668441271, 11620035974896902, 7735870881784538, 4075412844127833, 29733660276792380, 3499134924986659, 26525331066978915, 31525197391593472] (by decide +kernel))
    exact bad 31525197391593473 (by decide) (by decide) (by decide) d
private lemma lift_two {a d : ℕ} (hd : d∣a) (hr : a % (d*2) ≠ d) : d*2∣a := by
  obtain ⟨k,rfl⟩ := hd
  rw [Nat.mul_mod_mul_left] at hr
  have even : k%2=0 := by
    by_contra h
    exact hr (by simp [show k%2=1 by omega])
  exact ⟨k/2,by rw [Nat.mul_assoc, show 2*(k/2)=k by omega]⟩

set_option maxHeartbeats 1200000 in
theorem exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19) (h5 : 5∣n) (h13 : ¬13∣n)
    (he : n.factorization 19%8=0) : 524288∣n.factorization 19 := by
  have b3 : 8∣n.factorization 19 := Nat.dvd_of_mod_eq_zero he
  have b4 : 16∣n.factorization 19 := lift_two (d:=8) b3 (exclude (k:=3) hn hs h5 h13 (by decide))
  have b5 : 32∣n.factorization 19 := lift_two (d:=16) b4 (exclude (k:=4) hn hs h5 h13 (by decide))
  have b6 : 64∣n.factorization 19 := lift_two (d:=32) b5 (exclude (k:=5) hn hs h5 h13 (by decide))
  have b7 : 128∣n.factorization 19 := lift_two (d:=64) b6 (exclude (k:=6) hn hs h5 h13 (by decide))
  have b8 : 256∣n.factorization 19 := lift_two (d:=128) b7 (exclude (k:=7) hn hs h5 h13 (by decide))
  have b9 : 512∣n.factorization 19 := lift_two (d:=256) b8 (exclude (k:=8) hn hs h5 h13 (by decide))
  have b10 : 1024∣n.factorization 19 := lift_two (d:=512) b9 (exclude (k:=9) hn hs h5 h13 (by decide))
  have b11 : 2048∣n.factorization 19 := lift_two (d:=1024) b10 (exclude (k:=10) hn hs h5 h13 (by decide))
  have b12 : 4096∣n.factorization 19 := lift_two (d:=2048) b11 (exclude (k:=11) hn hs h5 h13 (by decide))
  have b13 : 8192∣n.factorization 19 := lift_two (d:=4096) b12 (exclude (k:=12) hn hs h5 h13 (by decide))
  have b14 : 16384∣n.factorization 19 := lift_two (d:=8192) b13 (exclude (k:=13) hn hs h5 h13 (by decide))
  have b15 : 32768∣n.factorization 19 := lift_two (d:=16384) b14 (exclude (k:=14) hn hs h5 h13 (by decide))
  have b16 : 65536∣n.factorization 19 := lift_two (d:=32768) b15 (exclude (k:=15) hn hs h5 h13 (by decide))
  have b17 : 131072∣n.factorization 19 := lift_two (d:=65536) b16 (exclude (k:=16) hn hs h5 h13 (by decide))
  have b18 : 262144∣n.factorization 19 := lift_two (d:=131072) b17 (exclude (k:=17) hn hs h5 h13 (by decide))
  have b19 : 524288∣n.factorization 19 := lift_two (d:=262144) b18 (exclude (k:=18) hn hs h5 h13 (by decide))
  exact b19
end NineteenDepth

namespace NineteenLeaf

private theorem v19_sub {j : ℕ} (hj : 0 < j) (heven : Even j) :
    padicValNat 2 (19^j-1)+1 = 2+1+padicValNat 2 j := by
  have hval := padicValNat.pow_two_sub_one (by decide : 1<19) (by decide) hj.ne' heven
  have v20 : padicValNat 2 (19+1) = 2 := by 
    change padicValNat 2 20 = 2
    have lo := (padicValNat_dvd_iff_le (by decide : 20 ≠ 0)).mp (by decide : 2^2 ∣ 20)
    have hi := mt (padicValNat_dvd_iff_le (by decide : 20 ≠ 0)).mpr (by decide : ¬ 2^3 ∣ 20)
    omega
  have v18 : padicValNat 2 (19-1) = 1 := by 
    change padicValNat 2 18 = 1
    have lo := (padicValNat_dvd_iff_le (by decide : 18 ≠ 0)).mp (by decide : 2^1 ∣ 18)
    have hi := mt (padicValNat_dvd_iff_le (by decide : 18 ≠ 0)).mpr (by decide : ¬ 2^2 ∣ 18)
    omega
  simpa only [v20,v18] using hval

theorem dyadic_order {p k : ℕ} [Fact p.Prime] {w : ZMod p}
    (hp : p ≠ 2) (hw : w ^ (2^k) = -1) : 2^(k+1) ∣ p-1 := by
  have hp' : p.Prime := Fact.out
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    intro h
    exact hp ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hne : (-1 : ZMod p) ≠ 1 := fun h => htwo (by linear_combination -h)
  have horder : orderOf w = 2^(k+1) := orderOf_eq_prime_pow (p := 2) (n := k)
    (by rw [hw]; exact hne) (by rw [pow_succ,pow_mul,hw]; norm_num)
  have h0 : w ≠ 0 := by
    intro h; rw [h,zero_pow (pow_ne_zero k (by decide : (2:ℕ) ≠ 0))] at hw
    exact one_ne_zero (neg_eq_zero.mp hw.symm)
  rw [←horder]; exact ZMod.orderOf_dvd_card_sub_one h0


theorem binary_resonance_plus {r k m j : ℕ} (hr : r.Prime) (hm : Odd m)
    (hdj : 2^k ∣ j) (hroot : r ∣ 19^(2^(k+2)*m)+1)
    (hleaf : r+1 = 2*19^j) : Odd (j / 2^k) ∧ r ∣ 2^(4*m)+1 := by
  let : Fact r.Prime := ⟨hr⟩
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hr2 := hr.two_le
  have hj : 0<j := by
    by_contra! h
    simp [show j=0 by omega] at hleaf
    omega
  obtain ⟨c,hc⟩ := (show Odd ((19:ℕ)^j) from (by decide : Odd (19:ℕ)).pow)
  have hr4 : r%4=1 := by omega
  have htwo : (2:ZMod r)≠0 := by
    change ((2:ℕ):ZMod r)≠0
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp h)
    omega
  have hz := (ZMod.natCast_eq_zero_iff _ r).mpr hroot
  push_cast at hz
  have hz' : (19:ZMod r)^(2^(k+2)*m) = -1 := eq_neg_of_add_eq_zero_left hz
  obtain ⟨h,hh⟩ := hdj
  have ho : Odd h := by
    rcases Nat.even_or_odd h with he|ho
    · exfalso
      have hmult : 2^(k+1) ∣ j := by
        obtain ⟨b,hb⟩ := he
        refine ⟨b, ?_⟩
        rw [hh,hb,pow_succ]
        ring
      have hjeven : Even j := even_iff_two_dvd.mpr
        ((show 2^1 ∣ 2^(k+1) from pow_dvd_pow _ (by omega)).trans hmult)
      have hgt : 1 < (19:ℕ)^j := Nat.one_lt_pow hj.ne' (by decide)
      have hval := v19_sub hj hjeven
      have hle := (padicValNat_dvd_iff_le hj.ne').mp hmult
      have hdhigh : 2^(k+3) ∣ 19^j-1 := (padicValNat_dvd_iff_le (by omega : 19^j-1 ≠ 0)).mpr (by omega)
      obtain ⟨v, hv⟩ := hdhigh
      have hhalf : r/2 = 2^(k+3)*v := by omega
      have hrmod : (r:ZMod 19) = -1 := by
        apply eq_neg_of_add_eq_zero_left
        have hcast := congrArg (fun x : ℕ => (x:ZMod 19)) hleaf
        push_cast at hcast
        simpa [show (19:ZMod 19)=0 by decide, zero_pow hj.ne'] using hcast
      have hnonsq : ¬IsSquare ((19:ℕ):ZMod r) := by
        intro hsq
        have hsq' := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=r) (q:=19) hr4 (by decide)).mp hsq
        rw [hrmod] at hsq'
        obtain ⟨x,hx⟩ := hsq'
        exact (by decide +kernel : ∀ x:ZMod 19, (-1:ZMod 19)≠x*x) x hx
      have hleg := (legendreSym.eq_neg_one_iff' r).mpr hnonsq
      have heul := legendreSym.eq_pow r (19:ℤ)
      norm_num only [Nat.cast_ofNat] at hleg
      rw [hleg] at heul
      norm_num only [Int.cast_neg, Int.cast_one, Int.cast_ofNat] at heul
      have hres := congrArg (fun x : ZMod r => x^m) heul
      rw [hm.neg_one_pow, ←pow_mul, hhalf,
        show 2^(k+3)*v*m = (2^(k+2)*m)*(2*v) by rw [show k+3=k+2+1 by omega,pow_succ]; ring,
        pow_mul (19:ZMod r) _ (2*v), hz', (show Even (2*v) from ⟨v,by omega⟩).neg_one_pow] at hres
      exact htwo (by linear_combination -hres)
    · exact ho
  refine ⟨by simpa only [hh,Nat.mul_div_cancel_left _ (show 0<2^k by positivity)] using ho,?_⟩
  have ha := congrArg (fun x : ℕ => (x:ZMod r)) hleaf
  push_cast at ha
  rw [ZMod.natCast_self,zero_add] at ha
  have hpow := congrArg (fun x : ZMod r => x^(4*m)) ha
  simp only [one_pow,mul_pow,←pow_mul] at hpow
  rw [show j*(4*m)=(2^(k+2)*m)*h by rw [hh,pow_add]; ring, pow_mul (19:ZMod r) _ h, hz', ho.neg_one_pow] at hpow
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination hpow

/-- A core prime charging only nineteen has a positive charge between the dyadic and odd parts. -/
theorem leaf_charge {r k m j : ℕ} (hr : r.Prime) (hodd : r ≠ 2) (hm : Odd m)
    (hroot : r ∣ 19^(2^(k+2)*m)+1) (hleaf : r+1 = 2*19^j) :
    2^k ∣ j ∧ Odd (j / 2^k) ∧ 2^k ≤ j ∧ j < m ∧ r ∣ 2^(4*m)+1 := by
  let : Fact r.Prime := ⟨hr⟩
  have hj : 0 < j := by
    by_contra! he
    have := hr.two_le
    simp [show j=0 by omega] at hleaf
    omega
  have hz := (ZMod.natCast_eq_zero_iff _ r).mpr hroot
  push_cast at hz
  have hz' : (19 : ZMod r)^(2^(k+2)*m) = -1 := eq_neg_of_add_eq_zero_left hz
  have hd := dyadic_order (w:=(19:ZMod r)^m) (k:=k+2) hodd (by rw [←pow_mul,mul_comm m]; exact hz')
  have ha : 2^(k+2) ∣ 19^j-1 := by
    obtain ⟨b,hb⟩ := hd
    refine ⟨b, ?_⟩
    rw [pow_succ, mul_assoc, mul_comm 2 b, ←mul_assoc] at hb
    have := hr.two_le
    omega
  have hd4 : 4 ∣ 19^j-1 := (show 2^2 ∣ 2^(k+2) from pow_dvd_pow _ (by omega)).trans ha
  have hg : 1 < (19:ℕ)^j := Nat.one_lt_pow (by omega) (by decide)
  have heven : Even j := by
    rcases Nat.even_or_odd j with H|H
    · exact H
    have he : (19:ℕ)^j ≡ 1 [MOD 4] := by change 19^j%4=1%4; omega
    have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
    push_cast at hz
    rw [show (19:ZMod 4) = -1 by decide,H.neg_one_pow] at hz
    exact False.elim ((by decide : (-1:ZMod 4)≠1) hz)
  have hval := v19_sub hj heven
  have hbound := (padicValNat_dvd_iff_le (by omega : 19^j-1 ≠ 0)).mp ha
  have hdj : 2^k ∣ j := (padicValNat_dvd_iff_le hj.ne').mpr (by omega)
  obtain ⟨hoddj,hbinary⟩ := binary_resonance_plus hr hm hdj hroot hleaf
  refine ⟨hdj,hoddj,Nat.le_of_dvd hj hdj,?_,hbinary⟩
  have hu := Nat.le_of_dvd (by positivity) hbinary
  by_contra! hmj
  have hsmall : (2:ℕ)^(4*m) ≤ 19^j := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (by decide : 2^4 ≤ 19) m).trans (Nat.pow_le_pow_right (by decide) hmj)
  have hbig : 19 ≤ (19:ℕ)^j := by simpa using (Nat.pow_le_pow_right (by decide : 0<19) hj : 19^1 ≤ 19^j)
  omega

end NineteenLeaf

namespace NineteenLeaf

theorem ordinary_child {r : ℕ} (hr : r.Prime) (hfour : 4 ∣ r - 1)
    (hno : ¬ ∃ j : ℕ, r + 1 = 2 * 19 ^ j) :
    ∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ 19 ∧ s ∣ r + 1 := by
  obtain ⟨k, hk⟩ := hfour
  have hr2 := hr.two_le
  have heq : r + 1 = 2 * (2*k + 1) := by omega
  by_contra h
  have uniq {s : ℕ} (hprime : s.Prime) (hd : s ∣ 2*k+1) : s = 19 := by
    by_contra h19
    have h2 : s ≠ 2 := by
      rintro rfl
      omega
    apply h
    refine ⟨s, hprime, h2, h19, ?_⟩
    rw [heq]
    exact dvd_mul_of_dvd_right hd 2
  have hp := Nat.eq_prime_pow_of_unique_prime_dvd (by omega : 2*k+1 ≠ 0) uniq
  exact hno ⟨_, heq.trans (congrArg (2 * ·) hp)⟩

end NineteenLeaf

/- Ordinary simple successors of distinct primes of the repeated component are distinct
and avoid both the binary and repeated components. -/
namespace NineteenSuccessor

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem select {n a e : ℕ} {R : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19)
    (ha : a = padicValNat 2 n) (he : e = n.factorization 19)
    (hR : ∀ r∈R, r.Prime ∧ r ≠ 2 ∧ r ∣ 19^e+1)
    (succ : ∀ r∈R, ∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ 19 ∧ s ∣ r+1) :
    ∃ f : ℕ → ℕ, Set.InjOn f (↑R : Set ℕ) ∧
      ∀ r ∈ R, (f r).Prime ∧ f r ≠ 2 ∧ f r ≠ 19 ∧ f r ∣ r+1 ∧
        f r ∣ n ∧ ¬(f r)^2 ∣ n ∧ ¬f r ∣ 2^a+1 ∧ ¬f r ∣ 19^e+1 := by
  classical
  subst a
  subst e
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({19}:Finset ℕ))
  obtain ⟨h19,thin⟩ := simple_of_unique_repeated hn.2.ne' hs
  have rp19 : Nat.Prime 19 := by decide
  obtain ⟨hp,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨rp19,h19,hn.2.ne'⟩) (by decide) thin
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨child,_,uniq,bin,_,_,core,off⟩ := facts hp (prime_dvd_prime_pow rp19) E
  have inside (r : ℕ) (mem : r∈R) : r ∈ P := by
    obtain ⟨hr,h2,hd⟩ := hR r mem
    have hne : r ≠ 19 := by
      intro eq
      rw [eq] at hd
      have pos := rp19.factorization_pos_of_dvd hn.2.ne' h19
      exact (by decide : ¬(19:ℕ)∣1) ((Nat.dvd_add_right (dvd_pow_self 19 pos.ne')).mp hd)
    exact core r hr h2 (by simpa only [Finset.mem_singleton] using hne) (by rwa [Nat.add_comm])
  let f (r : ℕ) := if m : r∈R then Classical.choose (succ r m) else 0
  have spec (r : ℕ) (m : r∈R) : (f r).Prime ∧ f r≠2 ∧ f r≠19 ∧ f r∣r+1 := by
    simpa only [f,dif_pos m] using Classical.choose_spec (succ r m)
  refine ⟨f,?_,?_⟩
  · intro r mr t mt eq
    obtain ⟨sp,s2,s19,dr⟩ := spec r mr
    have dt := (spec t mt).2.2.2
    rw [←eq] at dt
    exact uniq (f r) sp s2 (by simpa only [Finset.mem_singleton] using s19)
      r (inside r mr) t (inside t mt) dr dt
  · intro r mr
    obtain ⟨sp,s2,s19,dr⟩ := spec r mr
    have out : f r ∉ ({19}:Finset ℕ) := by simpa only [Finset.mem_singleton] using s19
    have pr := inside r mr
    have sm : f r ∈ P := child _ sp s2 out r pr dr
    exact ⟨sp,s2,s19,dr,Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp sm).1),
      fun h => s19 ((hs _).mp ⟨sp,s2,h⟩), fun h => bin _ sp s2 out h _ pr dr,
      fun h => off _ sp s2 out (by rwa [Nat.add_comm]) _ pr dr⟩

end NineteenSuccessor

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H2_R1

/-- Bound the binary exponent when all odd core primes supply distinct simple primes. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n k m : ℕ, (Erdos1052.IsUnitaryPerfect n ∧ (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 19) ∧
  n.factorization 19 = 2^(k+2)*m ∧ 17 ≤ k ∧ Odd m ∧
  k+2 ∉ ({22,23,26,30,32,35,39,40,43,44,48,50} : Finset ℕ) ∧
  padicValNat 2 n % 4 = 2 ∧ padicValNat 2 n % 20 ≠ 10 ∧ padicValNat 2 n % 28 ≠ 14 ∧
  3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ ¬13 ∣ n ∧
  (∀ p : ℕ, p.Prime → Odd p → p ∣ padicValNat 2 n → 131 ≤ p)) →
    (∃ f : ℕ → ℕ, Set.InjOn f (↑((19^(n.factorization 19)+1).primeFactors.erase 2) : Set ℕ) ∧ ∀ r ∈ ((19^(n.factorization 19)+1).primeFactors.erase 2),
    (f r).Prime ∧ f r ≠ 2 ∧ f r ≠ 19 ∧ f r ∣ r+1 ∧ f r ∣ n ∧
      ¬ (f r)^2 ∣ n ∧ ¬ f r ∣ 2^(padicValNat 2 n)+1 ∧ ¬ f r ∣ 19^(n.factorization 19)+1) →
    padicValNat 2 n ≤ A

/-- Bound the binary exponent in the presence of a terminal core prime. Its successor
contains a large power of nineteen and the prime divides a binary power of bounded index. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n k m r j : ℕ, (Erdos1052.IsUnitaryPerfect n ∧ (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 19) ∧
  n.factorization 19 = 2^(k+2)*m ∧ 17 ≤ k ∧ Odd m ∧
  k+2 ∉ ({22,23,26,30,32,35,39,40,43,44,48,50} : Finset ℕ) ∧
  padicValNat 2 n % 4 = 2 ∧ padicValNat 2 n % 20 ≠ 10 ∧ padicValNat 2 n % 28 ≠ 14 ∧
  3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ ¬13 ∣ n ∧
  (∀ p : ℕ, p.Prime → Odd p → p ∣ padicValNat 2 n → 131 ≤ p)) →
    (∃ f : ℕ → ℕ, Set.InjOn f (↑((19^(2^(k+2))+1).primeFactors.erase 2) : Set ℕ) ∧ ∀ r ∈ ((19^(2^(k+2))+1).primeFactors.erase 2),
    (f r).Prime ∧ f r ≠ 2 ∧ f r ≠ 19 ∧ f r ∣ r+1 ∧ f r ∣ n ∧
      ¬ (f r)^2 ∣ n ∧ ¬ f r ∣ 2^(padicValNat 2 n)+1 ∧ ¬ f r ∣ 19^(n.factorization 19)+1) →
    r.Prime → r ∣ 19^(n.factorization 19)+1 → r+1=2*19^j →
    2^k ∣ j → Odd (j / 2^k) → 2^k ≤ j → j < m → r ∣ 2^(4*m)+1 → padicValNat 2 n ≤ A

private theorem root_mem {N r : ℕ} (h : r ∈ N.primeFactors.erase 2) : r.Prime ∧ r ≠ 2 ∧ r ∣ N :=
  ⟨Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp h).2,
   (Finset.mem_erase.mp h).1, Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp h).2⟩

private theorem four {r k m : ℕ} (hr : r.Prime) (h2 : r ≠ 2) (h : r ∣ 19^(2^(k+2)*m)+1) :
    4 ∣ r-1 := by
  let : Fact r.Prime := ⟨hr⟩
  have hz := (ZMod.natCast_eq_zero_iff _ r).mpr h
  push_cast at hz
  have hp : ((19:ZMod r)^m)^(2^(k+2)) = -1 := by
    rw [← pow_mul, mul_comm m]; exact eq_neg_of_add_eq_zero_left hz
  have hd := NineteenLeaf.dyadic_order h2 hp
  exact (show 2^2 ∣ 2^(k+2+1) from pow_dvd_pow _ (by omega)).trans hd

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn hs he8 ha h20 h28 h3 h5 h7 h13 hi
  let e := n.factorization 19
  have hepos : 0 < e := by
    have he := (show Nat.Prime 19 by decide).pow_dvd_iff_le_factorization (k:=2) hn.2.ne'
    exact lt_of_lt_of_le (by decide : 0<2) (he.mp ((hs 19).mpr rfl).2.2)
  have h19 : 19 ≤ e.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hepos.ne').mp (NineteenDepth.exponent hn hs h5 h13 he8)
  let k := e.factorization 2-2
  let m := ordCompl[2] e
  have hk : k+2 = e.factorization 2 := by dsimp [k]; omega
  have hem : e = 2^(k+2)*m := by rw [hk]; exact (Nat.ordProj_mul_ordCompl_eq_self e 2).symm
  have hodd : Odd m := Nat.odd_iff.mpr (by have := Nat.not_dvd_ordCompl Nat.prime_two hepos.ne'; change ¬2∣m at this; omega)
  have avoid : k+2 ∉ ({22,23,26,30,32,35,39,40,43,44,48,50} : Finset ℕ) := by
    intro hmem
    have mem : k+2 ∈ ({3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,22,23,26,30,32,35,39,40,43,44,48,50} : Finset ℕ) := by
      have sub : ({22,23,26,30,32,35,39,40,43,44,48,50} : Finset ℕ) ⊆
          {3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,22,23,26,30,32,35,39,40,43,44,48,50} := by decide
      exact sub hmem
    apply NineteenDepth.exclude hn hs h5 h13 mem
    change e % (2*2^(k+2)) = 2^(k+2)
    obtain ⟨v,hv⟩ := hodd
    rw [hem,hv,show 2^(k+2)*(2*v+1) = 2^(k+2)+ (2*2^(k+2))*v by ring,Nat.add_mul_mod_self_left]
    have hpos : 0 < (2:ℕ)^(k+2) := pow_pos (by decide) _
    exact Nat.mod_eq_of_lt (by omega)
  have reg : Erdos1052.IsUnitaryPerfect n ∧ (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 19) ∧
  n.factorization 19 = 2^(k+2)*m ∧ 17 ≤ k ∧ Odd m ∧
  k+2 ∉ ({22,23,26,30,32,35,39,40,43,44,48,50} : Finset ℕ) ∧
  padicValNat 2 n % 4 = 2 ∧ padicValNat 2 n % 20 ≠ 10 ∧ padicValNat 2 n % 28 ≠ 14 ∧
  3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ ¬13 ∣ n ∧
  (∀ p : ℕ, p.Prime → Odd p → p ∣ padicValNat 2 n → 131 ≤ p) :=
    ⟨hn,hs,hem,by dsimp [k]; omega,hodd,avoid,ha,h20,h28,h3,h5,h7,h13,hi⟩
  by_cases hall : ∀ r ∈ (19^e+1).primeFactors.erase 2, ¬ ∃ j : ℕ, r+1=2*19^j
  · apply le_trans (hA n k m reg ?_) (le_max_left _ _)
    apply NineteenSuccessor.select hn hs rfl rfl (fun _ hr => root_mem hr)
    intro r hr
    obtain ⟨hp,h2,hd⟩ := root_mem hr
    change r ∣ 19^e+1 at hd
    rw [hem] at hd
    exact NineteenLeaf.ordinary_child hp (four hp h2 hd) (hall r hr)
  · push Not at hall
    obtain ⟨r,hr,j,hj⟩ := hall
    obtain ⟨hp,h2,hd⟩ := root_mem hr
    have hroot := hd
    rw [hem] at hroot
    obtain ⟨hdiv,hodj,hlo,hlt,hbinary⟩ := NineteenLeaf.leaf_charge hp h2 hodd hroot hj
    apply le_trans (hB n k m r j reg ?_ hp hd hj hdiv hodj hlo hlt hbinary) (le_max_right _ _)
    have hh : 19^(2^(k+2))+1 ∣ 19^e+1 := by
      rw [hem,pow_mul]
      simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow (19^(2^(k+2))) 1
    apply NineteenSuccessor.select hn hs rfl rfl (fun r hr => by
      obtain ⟨hp,h2,hd⟩ := root_mem hr
      exact ⟨hp,h2,hd.trans hh⟩)
    intro q hq
    obtain ⟨hq,h2,hd⟩ := root_mem hq
    have hd1 : q ∣ 19^(2^(k+2)*1)+1 := by simpa using hd
    apply NineteenLeaf.ordinary_child hq (four hq h2 hd1)
    rintro ⟨l,hl⟩
    obtain ⟨_,_,low,high,_⟩ := NineteenLeaf.leaf_charge hq h2 (by decide : Odd (1:ℕ)) hd1 hl
    have : 0 < 2^k := by positivity
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H2_R1
