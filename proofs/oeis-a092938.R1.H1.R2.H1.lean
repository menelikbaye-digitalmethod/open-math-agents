import OMAReductions.R_oeis_a092938_R1_H1_R2
import Mathlib

/-!
# The sharp least endpoint through one million

For each midpoint `q = 6j+1`, a short list of candidate left primes through
601 supplies a witness. Trial division for the right endpoint is reduced to one
gcd with the least common multiple of the integers from 1 to 1414. Small inputs
use the same test with 37 factorial. Blocks of 1024 bound individual reductions. The unique extremal midpoint is itself prime.
-/

-- Credit: @csjune

namespace FiniteMidpoints92938

private def wheel : ℕ := 69478916547453836079617337319545692849112758785231368635678470783536342880365610212790855937975231257024781624480405098717403553332190381073548662239614664527579689837979133525355954676084543868869762064409872065588276571855524386035265634914419260985962338377729487958625902511219548250413692073343567369926990045708382069965001725522396933811772471951233726492482225097154687110345879388150016502726973313563097027275376642208982755513743266682229102474633844232793717020694776734348720107100498496323549154560486180721262494489917252098640652841927073328558340151140610632556306630866966016203328640000

set_option maxRecDepth 4096 in
private theorem small_divides : ∀ d : Fin 1415, 0 < d.val → d.val ∣ wheel := by decide +kernel

private theorem wheel_dvd : wheel ∣ Nat.factorial 1414 := by
  rw [Nat.factorial_eq_factorialBinarySplitting]
  decide +kernel

private def isPrime (n : ℕ) : Bool :=
  if n ≤ 37 then decide n.Prime
  else if n ≤ 1414 then decide (n.gcd (Nat.factorialBinarySplitting 37) = 1)
  else decide (n.gcd wheel = 1)

/-- Trial division via a multiple of all positive integers through the square root. -/
private theorem trial {n bound w : ℕ} (hn : 2 ≤ n) (lo : bound < n) (hi : n < (bound+1)^2)
    (covers : ∀ d, 0 < d → d ≤ bound → d ∣ w) (divides : w ∣ bound.factorial) :
    n.gcd w = 1 ↔ n.Prime := by
  constructor
  · intro hg
    by_contra hnot
    have hfac := Nat.minFac_prime (show n ≠ 1 by omega)
    have hroot := Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hnot)
    have hsr : n.sqrt < bound+1 := Nat.sqrt_lt'.mpr hi
    have hgcd := Nat.dvd_gcd (Nat.minFac_dvd n) (covers _ hfac.pos (by omega))
    rw [hg,Nat.dvd_one] at hgcd
    exact hfac.ne_one hgcd
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le_of_gt lo) (hp.dvd_factorial.mp (h.trans divides)))

private theorem isPrime_iff {n : ℕ} (hcap : n < 1415^2) : isPrime n = true ↔ n.Prime := by
  by_cases h : n ≤ 37
  · simp [isPrime,h]
  rw [isPrime,if_neg h]
  by_cases hsmall : n ≤ 1414
  · rw [if_pos hsmall,decide_eq_true_eq,← Nat.factorial_eq_factorialBinarySplitting]
    exact trial (by omega) (by omega : 37 < n) (by omega) (fun _ pos le => Nat.dvd_factorial pos le) dvd_rfl
  · rw [if_neg hsmall,decide_eq_true_eq]
    exact trial (by omega) (by omega : 1414 < n) hcap
      (fun d pos le => small_divides ⟨d,by omega⟩ pos) wheel_dvd

private def endpoints : List ℕ := [3, 7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601]

private theorem allowed (p : ℕ) (hp : p ∈ endpoints) : p.Prime ∧ p ≤ 601 := by
  have ok : endpoints.all (fun t => isPrime t && decide (t ≤ 601)) = true := by decide +kernel
  obtain ⟨prime,le⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok p hp)
  have bound := of_decide_eq_true le
  exact ⟨(isPrime_iff (by omega)).mp prime, bound⟩

private def hit (q : ℕ) : Bool := endpoints.any fun p =>
  decide (p < q ∧ (q = 538711 ∨ p < 601)) && isPrime (2*q-p)

private def block : ℕ → ℕ → Bool
  | 0, j => if 0 < j ∧ j ≤ 166666 then hit (6*j+1) else true
  | k+1, j => block k j && block k (j+2^k)

private theorem block_sound {k j v : ℕ} (ok : block k j = true) (lo : j ≤ v)
    (hi : v < j+2^k) (hv : 0 < v ∧ v ≤ 166666) : hit (6*v+1) = true := by
  induction k generalizing j with
  | zero =>
    have he : v=j := by norm_num at hi; omega
    subst j
    simpa [block,hv] using ok
  | succ k ih =>
    obtain ⟨hleft,hright⟩ := Bool.and_eq_true_iff.mp ok
    rw [pow_succ] at hi
    by_cases h : v < j+2^k
    · exact ih hleft lo h
    · exact ih hright (by omega) (by omega)

-- Bounded blocks keep kernel reduction caches small.
private theorem row_0 (i : ℕ) (hi : i < 8) : block 10 (0+1024*i) = true := by
  interval_cases i <;> decide +kernel

private theorem row_1 (i : ℕ) (hi : i < 8) : block 10 (8192+1024*i) = true := by
  interval_cases i <;> decide +kernel

private theorem row_2 (i : ℕ) (hi : i < 8) : block 10 (16384+1024*i) = true := by
  interval_cases i <;> decide +kernel

private theorem row_3 (i : ℕ) (hi : i < 8) : block 10 (24576+1024*i) = true := by
  interval_cases i <;> decide +kernel

private theorem row_4 (i : ℕ) (hi : i < 8) : block 10 (32768+1024*i) = true := by
  interval_cases i <;> decide +kernel

private theorem row_5 (i : ℕ) (hi : i < 8) : block 10 (40960+1024*i) = true := by
  interval_cases i <;> decide +kernel

private theorem row_6 (i : ℕ) (hi : i < 8) : block 10 (49152+1024*i) = true := by
  interval_cases i <;> decide +kernel

private theorem row_7 (i : ℕ) (hi : i < 8) : block 10 (57344+1024*i) = true := by
  interval_cases i <;> decide +kernel

private theorem row_8 (i : ℕ) (hi : i < 8) : block 10 (65536+1024*i) = true := by
  interval_cases i <;> decide +kernel

private theorem row_9 (i : ℕ) (hi : i < 8) : block 10 (73728+1024*i) = true := by
  interval_cases i <;> decide +kernel

private theorem row_10 (i : ℕ) (hi : i < 8) : block 10 (81920+1024*i) = true := by
  interval_cases i <;> decide +kernel

private theorem row_11 (i : ℕ) (hi : i < 8) : block 10 (90112+1024*i) = true := by
  interval_cases i <;> decide +kernel

private theorem row_12 (i : ℕ) (hi : i < 8) : block 10 (98304+1024*i) = true := by
  interval_cases i <;> decide +kernel

private theorem row_13 (i : ℕ) (hi : i < 8) : block 10 (106496+1024*i) = true := by
  interval_cases i <;> decide +kernel

private theorem row_14 (i : ℕ) (hi : i < 8) : block 10 (114688+1024*i) = true := by
  interval_cases i <;> decide +kernel

private theorem row_15 (i : ℕ) (hi : i < 8) : block 10 (122880+1024*i) = true := by
  interval_cases i <;> decide +kernel

private theorem row_16 (i : ℕ) (hi : i < 8) : block 10 (131072+1024*i) = true := by
  interval_cases i <;> decide +kernel

private theorem row_17 (i : ℕ) (hi : i < 8) : block 10 (139264+1024*i) = true := by
  interval_cases i <;> decide +kernel

private theorem row_18 (i : ℕ) (hi : i < 8) : block 10 (147456+1024*i) = true := by
  interval_cases i <;> decide +kernel

private theorem row_19 (i : ℕ) (hi : i < 8) : block 10 (155648+1024*i) = true := by
  interval_cases i <;> decide +kernel

private theorem row_20 (i : ℕ) (hi : i < 8) : block 10 (163840+1024*i) = true := by
  interval_cases i <;> decide +kernel

private theorem checked (b : ℕ) (hb : b ≤ 162) : block 10 (1024*b) = true := by
  have index : 1024*b = 8192*(b/8)+1024*(b%8) := by omega
  rw [index]
  have ok (g r : ℕ) (hg : g ≤ 20) (hr : r < 8) : block 10 (8192*g+1024*r) = true := by
    interval_cases g
    · exact row_0 r hr
    · exact row_1 r hr
    · exact row_2 r hr
    · exact row_3 r hr
    · exact row_4 r hr
    · exact row_5 r hr
    · exact row_6 r hr
    · exact row_7 r hr
    · exact row_8 r hr
    · exact row_9 r hr
    · exact row_10 r hr
    · exact row_11 r hr
    · exact row_12 r hr
    · exact row_13 r hr
    · exact row_14 r hr
    · exact row_15 r hr
    · exact row_16 r hr
    · exact row_17 r hr
    · exact row_18 r hr
    · exact row_19 r hr
    · exact row_20 r hr
  exact ok (b/8) (b%8) (by omega) (by omega)

/-- No prime below 601 can be the left endpoint for the unique exceptional midpoint. -/
theorem sharp : Nat.Prime 538711 ∧ Nat.Prime 601 ∧ Nat.Prime (2*538711-601) ∧
    ∀ p < 601, p.Prime → ¬(2*538711-p).Prime := by
  refine ⟨(isPrime_iff (by decide)).mp (by decide +kernel), (by norm_num),
    (isPrime_iff (by decide)).mp (by decide +kernel), ?_⟩
  have all : ∀ p : Fin 601, isPrime p.val = true → isPrime (2*538711-p.val) = false := by decide +kernel
  intro p hp hprime hright
  have hsmall := (isPrime_iff (n:=p) (by omega)).mpr hprime
  have he := all ⟨p,hp⟩ hsmall
  have hlarge := (isPrime_iff (n:=2*538711-p) (by omega)).mpr hright
  simp_all

end FiniteMidpoints92938

theorem OMA.solution : OMA.R_oeis_a092938_R1_H1_R2.H1 := by
  intro q lo hi res
  let j := q/6
  have eq : q=6*j+1 := by dsimp [j]; omega
  have hj : 0 < j ∧ j ≤ 166666 := by omega
  let b := j/1024
  have hb : b ≤ 162 := by dsimp [b]; omega
  have ok := FiniteMidpoints92938.block_sound (FiniteMidpoints92938.checked b hb)
    (show 1024*b ≤ j by dsimp [b]; omega) (show j < 1024*b+2^10 by dsimp [b]; omega) hj
  rw [← eq] at ok
  obtain ⟨p,hp,hdata⟩ := List.any_eq_true.mp ok
  obtain ⟨hshort,hprime⟩ := Bool.and_eq_true_iff.mp hdata
  obtain ⟨hlt,he⟩ := of_decide_eq_true hshort
  obtain ⟨hpp,h601⟩ := FiniteMidpoints92938.allowed p hp
  exact ⟨p,hpp,hlt,(FiniteMidpoints92938.isPrime_iff (by omega)).mp hprime,h601,by omega⟩
