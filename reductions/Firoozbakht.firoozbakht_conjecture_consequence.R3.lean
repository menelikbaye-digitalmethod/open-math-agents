import FormalConjectures.Wikipedia.Firoozbakht
import Mathlib

/-! # Firoozbakht's gap bound from Dusart's inequality `x / (log x - 1) ≤ π(x)`

The only analytic input is Dusart's lower bound for the prime counting function on natural
numbers from 5393 on (P. Dusart, Estimates of some functions over primes without R.H., 2010,
inequality (6.6)). It is used at one point only: the integer just below the next prime.
Compared with the count at `p` itself, that point gains about `log p` primes' worth of room when
the gap is long, which is what lets the plain `x / (log x - 1)` bound suffice.

If `p < q` are consecutive primes, `k = π(p) = π(q - 1)` and `q^(1/(k+1)) < p^(1/k)`, then
`k * (log q - log p) < log p`. With `q - 1 ≤ k * (log q - 1)` this gives
`(log q - log p) * (q - 1 - log p) < (log p)^2 - log p`, while
`2 * (q - p) / (q + p) < log q - log p`. A gap of at least `(log p)^2 - log p` would then force
`q - p < 2 + 2 * log p`, which is false once `log p ≥ 4`.

The finite part below 5393 is the integer certificate shape of the first reduction, and the two
lemmas `root_log` and `finite_gap` follow the merged file
reductions/Firoozbakht.firoozbakht_conjecture_consequence.R1.lean (Apache-2.0). -/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3

open Real

/-- Dusart's explicit lower bound for the prime counting function on natural inputs. -/
def H1 : Prop := ∀ n : ℕ, 5393 ≤ n → (n:ℝ)/(log (n:ℝ)-1) ≤ n.primeCounting

/-- An integer-only finite certificate below 5393: a nearby prime bounds the next gap. -/
def H2 : Prop := ∀ p : ℕ, 11 ≤ p → p < 5393 → p.Prime →
    let u := 6931 * (p^256).log2
    ∃ q : ℕ, p < q ∧ q.Prime ∧
      2560000^2*(q-p) + 2560000*u < u^2

lemma root_log {p q k : ℝ} (hp : 0<p) (hq : p<q) (hk : 0<k)
    (roots : q^(1/(k+1)) < p^(1/k)) :
    k*(log q-log p) < log p := by
  have qp := hp.trans hq
  have lg := log_lt_log (rpow_pos_of_pos qp _) roots
  rw [log_rpow qp,log_rpow hp] at lg
  field_simp at lg
  linarith

lemma log_ge_four {p : ℝ} (large : 5393 ≤ p) : 4 ≤ log p := by
  have pos : 0<p := by linarith
  have e1 : exp 1 < 3 := exp_one_lt_d9.trans (by norm_num)
  have e4 : exp 4 ≤ p := by
    rw [show exp 4 = (exp 1)^4 by simp [← exp_nat_mul]]
    exact (pow_le_pow_left₀ (exp_pos 1).le e1.le 4).trans (by norm_num; linarith)
  exact (le_log_iff_exp_le pos).2 e4

lemma large_gap {p q k : ℝ} (cut : 5393 ≤ p) (pq : p+1 ≤ q) (kp : 0 < k)
    (count : (q-1)/(log (q-1)-1) ≤ k) (roots : q^(1/(k+1)) < p^(1/k)) :
    q-p < (log p)^2-log p := by
  have pp : 0<p := by linarith
  have plt : p<q := by linarith
  have qpos : 0<q := pp.trans plt
  have big := log_ge_four cut
  have q1 : 5393 ≤ q-1 := by linarith
  have big1 := log_ge_four q1
  have mono : log (q-1) ≤ log q := log_le_log (by linarith) (by linarith)
  have dpos : 0 < log q-log p := sub_pos.mpr (log_lt_log pp plt)
  have r := root_log pp plt kp roots
  have c1 : q-1 ≤ k*(log (q-1)-1) := (div_le_iff₀ (by linarith)).mp count
  have c2 : q-1 ≤ k*(log q-1) := c1.trans (mul_le_mul_of_nonneg_left (by linarith) kp.le)
  have key : (log q-log p)*(q-1) < log p*(log q-1) := by
    have a := mul_le_mul_of_nonneg_left c2 dpos.le
    have b := mul_lt_mul_of_pos_right r (show 0 < log q-1 by linarith)
    nlinarith only [a,b]
  have ypos : 0 < (q-p)/p := div_pos (by linarith) pp
  have lower := lt_log_one_add_of_pos ypos
  rw [show 1+(q-p)/p = q/p by rw [add_div' _ _ _ pp.ne']; congr 1; ring,
    log_div qpos.ne' pp.ne',div_lt_iff₀ (by positivity)] at lower
  have lower := mul_lt_mul_of_pos_right lower pp
  rw [show 2*((q-p)/p)*p = 2*(q-p) by field_simp,
    show (log q-log p)*((q-p)/p+2)*p = (log q-log p)*(q+p) by field_simp; ring] at lower
  by_contra! hg
  nlinarith only [key,lower,hg,big,dpos,mul_pos dpos (show 0 < log p by linarith)]

lemma finite_gap {p q : ℕ} (hp : 11 ≤ p) (pq : p < q)
    (cert : 2560000^2*(q-p) + 2560000*(6931*(p^256).log2) < (6931*(p^256).log2)^2) :
    (q:ℝ)-p < (log p)^2-log p := by
  let h := (p^256).log2
  let u : ℝ := 6931*(h:ℝ)/2560000
  have pp : 0<p := by omega
  have pr : 0<(p:ℝ) := by exact_mod_cast pp
  have pw : 2^h ≤ p^256 := Nat.log2_self_le (pow_ne_zero 256 pp.ne')
  have a : (2:ℝ)^h ≤ (p:ℝ)^256 := by exact_mod_cast pw
  have l := Real.log_le_log (by positivity) a
  rw [Real.log_pow,Real.log_pow] at l
  norm_num1 at l
  have ll : u ≤ log p := by
    have log2 : (6931/10000:ℝ) < log 2 := (by norm_num : (6931/10000:ℝ)<0.6931471803).trans Real.log_two_gt_d9
    have b := mul_le_mul_of_nonneg_left log2.le (Nat.cast_nonneg h)
    dsimp [u]
    linarith
  have base : 1 ≤ log (p:ℝ) := (le_log_iff_exp_le pr).mpr (by
    have b : (11:ℝ) ≤ p := by exact_mod_cast hp
    linarith [exp_one_lt_d9])
  have un : 0 ≤ u := by dsimp [u]; positivity
  have cv : (2560000:ℝ)^2*((q:ℝ)-p) + 2560000*(6931*(h:ℝ)) < (6931*(h:ℝ))^2 := by
    have c : ((2560000^2*(q-p)+2560000*(6931*h):ℕ):ℝ) < ((6931*h:ℕ):ℝ)^2 := by exact_mod_cast cert
    push_cast [Nat.cast_sub pq.le] at c
    norm_num1
    exact c
  have tiny : (q:ℝ)-p < u^2-u := by dsimp [u]; linarith
  nlinarith only [tiny,mul_nonneg (sub_nonneg.mpr ll) (show 0 ≤ log p + u - 1 by linarith)]

theorem main : H1 → H2 → type_of% @Firoozbakht.firoozbakht_conjecture_consequence := by
  intro dusart finiteCert n hn P
  let p := Nat.nth Nat.Prime n
  let q := Nat.nth Nat.Prime (n+1)
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have prime : p.Prime := Nat.prime_nth_prime n
  have pq : p<q := mono (Nat.lt_succ_self n)
  have minp : 11 ≤ p := Nat.nth_prime_four_eq_eleven ▸ mono.monotone (show 4 ≤ n by omega)
  have same : (_root_.Prime : ℕ → Prop) = Nat.Prime := funext (fun _ => propext Nat.prime_iff.symm)
  rw [same]
  change (q:ℝ) - (p:ℝ) < (log (p:ℝ))^2-log p
  by_cases cut : 5393 ≤ p
  · have ind : (q-1).primeCounting = n+1 := by
      rw [Nat.primeCounting_sub_one]
      exact Nat.primeCounting'_nth_eq (n+1)
    let k : ℝ := (n:ℝ)+1
    have cast : ((q-1:ℕ):ℝ) = (q:ℝ)-1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    have mass : ((q:ℝ)-1)/(log ((q:ℝ)-1)-1) ≤ k := by
      have d := dusart (q-1) (by omega)
      rw [ind,cast] at d
      simpa only [Nat.cast_add,Nat.cast_one,k] using d
    have rt := P n
    unfold Firoozbakht.firoozbakhtSeq at rt
    rw [same] at rt
    apply large_gap (by exact_mod_cast cut) (by exact_mod_cast pq) (show 0<k by dsimp [k]; positivity) mass
    simpa only [q,p,k,Nat.cast_add,Nat.cast_one] using rt
  · obtain ⟨v,hv,vp,size⟩ := finiteCert p minp (by omega) prime
    obtain ⟨i,_,e⟩ := Nat.exists_lt_card_nth_eq vp
    have lt : n < i := mono.lt_iff_lt.mp (by change p < Nat.nth Nat.Prime i; rw [e]; exact hv)
    have next : q ≤ v := e ▸ mono.monotone lt
    have qreal : (q:ℝ) ≤ v := by exact_mod_cast next
    exact lt_of_le_of_lt (sub_le_sub_right qreal _) (finite_gap minp hv size)

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3
