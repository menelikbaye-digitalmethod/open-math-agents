import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# The least multiplier in a governor window of coupled length

For a fixed first offset a and length L, put
D(a,L) = lcm_{0 ≤ j < L} (x / gcd(x,C(2x,x))), with x=a+j+1.
The admissible multipliers of that fixed window are exactly the multiples
of D(a,L). The parent's multiplier d also determines the length r*d.
At fixed a,r the *coupled* feasible multipliers are closed under gcd. If
any exist there is a least one, it divides all the others, and it equals
D(a,r*d) at its own window length. For r ≥ 3 a Bertrand prime also forces r*d < a, and every prime above a lies beyond a+r*d. Thus the test needs no external cap: a alone, or any specified prime to its right, supplies one. Starting with 1 and repeatedly replacing
d by D(a,r*d) gives a decision criterion for the existence of a feasible
multiplier at most B after floor(log₂ B)+1 iterations.

H1 is the fixed-window divisibility equivalence, proved in this file. H2
asks only for an ordinary length L large enough relative to its computable
least multiplier for each r > 18. Its equivalence with the parent is proved.

Credit to @bennybuoy for the parent #67097 and to @Salofe for the length-18
witness in #58665. The Lucas prime table and its modular checker are adapted
from @kumagi's #67557. We apply Kummer's theorem independently to each of
the eighteen sites, with each site using its own central binomial. The
existing total-product certificate uses the binomial at a single endpoint.
The alignment construction in #67097 and the valuation rewrites in #81134
and #82639 are separate from the least-multiplier argument here.
Mathematical derivation and Lean formalization: GPT-6.2 Astra via Codex.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R3
open Finset

private def residual (n : ℕ) := n / n.gcd n.centralBinom
private noncomputable def multiplier (a L : ℕ) :=
  (range L).lcm (fun j => residual (a+j+1))

private lemma pointwise {x d : ℕ} (hx : 0<x) :
    x∣d*x.centralBinom ↔ residual x∣d := by
  let g := x.gcd x.centralBinom
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ hx
  have ex : g*(x/g)=x := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have eb : g*(x.centralBinom/g)=x.centralBinom := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hc := Nat.coprime_div_gcd_div_gcd gp
  change x∣d*x.centralBinom ↔ x/g∣d
  have eq : g*(d*(x.centralBinom/g))=d*x.centralBinom := calc
    _ = d*(g*(x.centralBinom/g)) := by ring
    _ = _ := congrArg (d*·) eb
  constructor
  · intro h
    apply hc.dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_left gp
    change g*(x/g) ∣ g*(d*(x.centralBinom/g))
    rwa [ex,eq]
  · intro h
    have h' := Nat.mul_dvd_mul_left g (dvd_mul_of_dvd_left h (x.centralBinom/g))
    simpa only [ex,eq] using h'

private theorem fixed (a L d : ℕ) :
    (∀ j<L, a+j+1 ∣ d*(a+j+1).centralBinom) ↔ multiplier a L ∣ d := by
  rw [multiplier,Finset.lcm_dvd_iff]
  constructor
  · intro h j hj
    exact (pointwise (by omega : 0<a+j+1)).mp (h j (mem_range.mp hj))
  · intro h j hj
    exact (pointwise (by omega : 0<a+j+1)).mpr (h j (mem_range.mpr hj))

private lemma multiplier_pos (a L : ℕ) : 0 < multiplier a L := by
  apply Nat.pos_of_ne_zero
  intro hz
  obtain ⟨j,_,bad⟩ := Finset.lcm_eq_zero_iff.mp hz
  have x : 0<a+j+1 := by omega
  have pos : 0<residual (a+j+1) := Nat.div_pos (Nat.gcd_le_left _ x)
    (Nat.gcd_pos_of_pos_left _ x)
  omega

private def Parent : Prop := ∀ r : ℕ, ∃ a d : ℕ, 0<d ∧
    ∀ j : ℕ, j<r*d → a+j+1 ∣ d*(a+j+1).centralBinom

private def Open : Prop := ∀ r : ℕ, 18<r → ∃ a L : ℕ, r*multiplier a L ≤ L

private lemma necessary (h : Parent) : Open := by
  intro r _
  obtain ⟨a,d,dp,hit⟩ := h r
  have dvd := (fixed a (r*d) d).mp hit
  exact ⟨a,r*d,Nat.mul_le_mul_left r (Nat.le_of_dvd dp dvd)⟩

private lemma sufficient (low : ∀ r : ℕ, r≤18 → ∃ a : ℕ,
    ∀ j<r, a+j+1 ∣ (a+j+1).centralBinom)
    (hh : ∀ a L d : ℕ, (∀ j<L, a+j+1∣d*(a+j+1).centralBinom) ↔ multiplier a L∣d)
    (h : Open) : Parent := by
  intro r
  by_cases small : r≤18
  · obtain ⟨a,ha⟩ := low r small
    exact ⟨a,1,by decide,by simpa using ha⟩
  · obtain ⟨a,L,hL⟩ := h r (by omega)
    refine ⟨a,multiplier a L,multiplier_pos a L,?_⟩
    intro j hj
    exact (hh a L (multiplier a L)).mpr dvd_rfl j (hj.trans_le hL)

private lemma multiplier_mono (a : ℕ) {l L : ℕ} (h : l≤L) :
    multiplier a l ∣ multiplier a L := by
  apply Finset.lcm_dvd_iff.mpr
  intro j hj
  exact Finset.dvd_lcm (mem_range.mpr ((mem_range.mp hj).trans_le h))

private def feasible (a r d : ℕ) : Prop := 0<d ∧ multiplier a (r*d)∣d

private lemma gcd_feasible {a r d e : ℕ} (hd : feasible a r d) (he : feasible a r e) :
    feasible a r (d.gcd e) := by
  refine ⟨Nat.gcd_pos_of_pos_left e hd.1,Nat.dvd_gcd ?_ ?_⟩
  · exact (multiplier_mono a (Nat.mul_le_mul_left r (Nat.gcd_le_left e hd.1))).trans hd.2
  · exact (multiplier_mono a (Nat.mul_le_mul_left r (Nat.gcd_le_right d he.1))).trans he.2

private lemma least_feasible {a r : ℕ} (h : ∃ d, feasible a r d) :
    ∃ d : ℕ, feasible a r d ∧ multiplier a (r*d)=d ∧
      ∀ e : ℕ, feasible a r e → d∣e := by
  classical
  let d := Nat.find h
  have good : feasible a r d := Nat.find_spec h
  have smallest {e : ℕ} (he : feasible a r e) : d≤e := Nat.find_min' h he
  let m := multiplier a (r*d)
  have mp : 0 < m := multiplier_pos .. 
  have md : m≤d := Nat.le_of_dvd good.1 good.2
  have stable : feasible a r m :=
    ⟨mp,multiplier_mono a (Nat.mul_le_mul_left r md)⟩
  refine ⟨d,good,le_antisymm md (smallest stable),?_⟩
  intro e he
  have eq : d.gcd e = d := le_antisymm (Nat.gcd_le_left _ good.1) (smallest (gcd_feasible good he))
  exact eq ▸ Nat.gcd_dvd_right d e

private noncomputable def orbit (a r t : ℕ) : ℕ :=
  (fun d : ℕ => multiplier a (r*d))^[t] 1

private lemma orbit_succ (a r t : ℕ) :
    orbit a r (t+1) = multiplier a (r*orbit a r t) :=
  Function.iterate_succ_apply' _ _ _

private lemma orbit_pos (a r t : ℕ) : 0 < orbit a r t := by
  cases t with
  | zero => exact Nat.zero_lt_one
  | succ t => rw [orbit_succ]; exact multiplier_pos .. 

private lemma orbit_chain (a r t : ℕ) : orbit a r t ∣ orbit a r (t+1) := by
  induction t with
  | zero => exact one_dvd _
  | succ t ih =>
    rw [orbit_succ a r (t+1),orbit_succ a r t]
    apply multiplier_mono a
    apply Nat.mul_le_mul_left
    simpa only [←orbit_succ] using Nat.le_of_dvd (orbit_pos a r (t+1)) ih

private lemma orbit_divides {a r d : ℕ} (hd : feasible a r d) (t : ℕ) :
    orbit a r t ∣ d := by
  induction t with
  | zero => exact one_dvd _
  | succ t ih =>
    rw [orbit_succ]
    exact (multiplier_mono a (Nat.mul_le_mul_left r (Nat.le_of_dvd hd.1 ih))).trans hd.2

private lemma double_of_change {x y : ℕ} (_xp : 0<x) (yp : 0<y) (h : x∣y) (ne : x≠y) :
    2*x≤y := by
  obtain ⟨b,rfl⟩ := h
  have : 2≤b := by
    by_contra! small
    have hb : b=0 ∨ b=1 := by omega
    rcases hb with rfl|rfl <;> simp_all
  simpa [Nat.mul_comm] using Nat.mul_le_mul_left x this

/-- Starting at one and replacing d with the least multiplier of the first
r*d sites stabilizes within log base 2 of any feasible cap. -/
private theorem orbit_stops {a r cap : ℕ} (cap_bound : orbit a r (Nat.log 2 cap+1) ≤ cap) :
    ∃ t ≤ Nat.log 2 cap, orbit a r (t+1) = orbit a r t := by
  by_contra! changes
  let b := Nat.log 2 cap
  have grows (t : ℕ) (ht : t≤b+1) : 2^t ≤ orbit a r t := by
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left 2 (ih (by omega))).trans
        (double_of_change (orbit_pos a r t) (orbit_pos a r (t+1)) (orbit_chain a r t)
          (Ne.symm (changes t (by change t≤b; omega))))
  have growth := grows (b+1) le_rfl
  exact (Nat.lt_pow_succ_log_self (by decide : 1<2) cap).not_ge (growth.trans cap_bound)


private lemma capped {a r cap : ℕ} :
    (∃ d≤cap, feasible a r d) ↔ orbit a r (Nat.log 2 cap+1) ≤ cap := by
  constructor
  · rintro ⟨d,dc,hd⟩
    exact (Nat.le_of_dvd hd.1 (orbit_divides hd _)).trans dc
  · intro hc
    obtain ⟨t,ht,eq⟩ := orbit_stops hc
    have mon : Monotone (orbit a r) := monotone_nat_of_le_succ
      (fun i => Nat.le_of_dvd (orbit_pos a r (i+1)) (orbit_chain a r i))
    refine ⟨orbit a r t,(mon (Nat.le_succ_of_le ht)).trans hc,orbit_pos a r t,?_⟩
    rw [←orbit_succ,eq]

-- The witness is @Salofe's (#58665). The modular exponentiation,
-- Lucas certificates and prime table below are due to @kumagi (#67557),
-- based on the factorization certificates from @Salofe and #66186.
-- The final per-site checks concern eighteen separate central binomials.
-- Binary modular exponentiation with fuel: erdos396_pm m a f e = a ^ e % m when e < 2 ^ f.
private def erdos396_pm (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e => if e = 0 then 1 % m else
      ((erdos396_pm m a f (e / 2)) ^ 2 % m) * (if e % 2 = 1 then a else 1) % m

private lemma erdos396_pm_eq (m a : ℕ) : ∀ f e : ℕ, e < 2 ^ f → erdos396_pm m a f e = a ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro e he
    have h0 : e = 0 := by simpa using he
    subst h0
    simp [erdos396_pm]
  | succ f ih =>
    intro e he
    have he2 : e / 2 < 2 ^ f := by
      have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
      omega
    by_cases h0 : e = 0
    · subst h0
      simp [erdos396_pm]
    · have hstep : erdos396_pm m a (f + 1) e =
          ((erdos396_pm m a f (e / 2)) ^ 2 % m) * (if e % 2 = 1 then a else 1) % m := by
        simp [erdos396_pm, h0]
      rw [hstep, ih _ he2, ← Nat.pow_mod]
      by_cases h1 : e % 2 = 1
      · have hk : e = 2 * (e / 2) + 1 := by omega
        rw [if_pos h1, Nat.mod_mul_mod]
        conv_rhs => rw [hk, pow_succ, pow_mul']
      · have hk : e = 2 * (e / 2) := by omega
        rw [if_neg h1, mul_one, Nat.mod_mod]
        conv_rhs => rw [hk, pow_mul']

private lemma erdos396_lucas (p a : ℕ) (hp1 : 1 < p) (hp2 : p - 1 < 2 ^ 64)
    (ha : erdos396_pm p a 64 (p - 1) = 1)
    (hd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → erdos396_pm p a 64 ((p - 1) / q) ≠ 1) : p.Prime := by
  have h1 : (1 : ℕ) % p = 1 := Nat.mod_eq_of_lt hp1
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · have h : ((a ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [ZMod.natCast_eq_natCast_iff', ← erdos396_pm_eq p a 64 (p - 1) hp2, ha, h1]
    simpa using h
  · intro q hq hqd h
    apply hd q hq hqd
    have h3 : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
    rw [ZMod.natCast_eq_natCast_iff', h1] at h3
    rw [erdos396_pm_eq p a 64 _ (lt_of_le_of_lt (Nat.div_le_self _ _) hp2), h3]

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
    41, 43, 47, 71, 79, 89, 107, 127, 137, 151,
    157, 163, 191, 293, 347, 379, 563, 829, 1373, 4201,
    5009, 5351, 5503, 6481, 7129, 8963, 10301, 11489, 12583, 22907,
    35083, 40639, 41023, 51383, 53309, 95717, 140729, 144103, 150077, 184157,
    227719, 230203, 390809, 407707, 667103, 1051277, 1183993, 2279447, 4036171, 4814779,
    9531773, 11461433, 15754457, 97, 49549, 242621, 9811, 83, 245321, 37,
    81551, 72019, 463, 4861, 2407469, 1447, 19157, 3085547, 421, 18553,
    15236357, 2081, 3719, 149, 5153, 18077, 3541, 1627, 30941, 853,
    877, 2699, 2630399, 6011, 223, 92413, 733, 1519423]

private theorem smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  simp only [smallPrimes, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals norm_num

/-- Each row gives a candidate, a Lucas witness, and the factorization of the candidate minus one. -/
private def lucasRows : List (ℕ × ℕ × List (ℕ × ℕ)) :=
  [(28837519, 7, [(2, 1), (3, 1), (97, 1), (49549, 1)]),
    (31055489, 3, [(2, 7), (242621, 1)]),
    (56040433, 5, [(2, 4), (3, 1), (7, 1), (17, 1), (9811, 1)]),
    (203616431, 7, [(2, 1), (5, 1), (83, 1), (245321, 1)]),
    (416399407, 3, [(2, 1), (3, 1), (23, 1), (37, 1), (81551, 1)]),
    (489009011, 7, [(2, 1), (5, 1), (7, 1), (97, 1), (72019, 1)]),
    (499642747, 3, [(2, 1), (3, 1), (37, 1), (463, 1), (4861, 1)]),
    (1040026609, 7, [(2, 4), (3, 3), (2407469, 1)]),
    (221761433, 3, [(2, 3), (1447, 1), (19157, 1)]),
    (1330568599, 3, [(2, 1), (3, 1), (221761433, 1)]),
    (2579517293, 2, [(2, 2), (11, 1), (19, 1), (3085547, 1)]),
    (31243253, 2, [(2, 2), (421, 1), (18553, 1)]),
    (2811892771, 2, [(2, 1), (3, 2), (5, 1), (31243253, 1)]),
    (4205234533, 2, [(2, 2), (3, 1), (23, 1), (15236357, 1)]),
    (216698693, 2, [(2, 2), (7, 1), (2081, 1), (3719, 1)]),
    (5634166019, 2, [(2, 1), (13, 1), (216698693, 1)]),
    (428523481, 17, [(2, 3), (3, 3), (5, 1), (7, 1), (11, 1), (5153, 1)]),
    (127699997339, 2, [(2, 1), (149, 1), (428523481, 1)]),
    (152601406289, 3, [(2, 4), (149, 1), (3541, 1), (18077, 1)]),
    (341614073503, 3, [(2, 1), (3, 2), (13, 1), (29, 1), (1627, 1), (30941, 1)]),
    (3416140735031, 13, [(2, 1), (5, 1), (341614073503, 1)]),
    (3759509492579, 6, [(2, 1), (7, 2), (19, 1), (853, 1), (877, 1), (2699, 1)]),
    (3763096156583, 5, [(2, 1), (7, 1), (17, 1), (6011, 1), (2630399, 1)]),
    (82432397, 2, [(2, 2), (223, 1), (92413, 1)]),
    (93478338199, 12, [(2, 1), (3, 4), (7, 1), (82432397, 1)]),
    (6543483673931, 2, [(2, 1), (5, 1), (7, 1), (93478338199, 1)]),
    (6832281470059, 2, [(2, 1), (3, 3), (11, 1), (19, 1), (4201, 1), (144103, 1)]),
    (10228561149857, 3, [(2, 5), (7, 1), (41, 1), (733, 1), (1519423, 1)])]

private def factorProduct (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun (p, e) => p^e).prod

private def lucasCheck (known : List ℕ) (p a : ℕ) (factors : List (ℕ × ℕ)) : Bool :=
  decide (1 < p ∧ p - 1 < 2 ^ 64 ∧ p - 1 = factorProduct factors ∧
    erdos396_pm p a 64 (p - 1) = 1) &&
  factors.all (fun (q, _) => decide (q ∈ known ∧ erdos396_pm p a 64 ((p - 1) / q) ≠ 1))

private theorem lucasCheck_prime {known : List ℕ} (hk : ∀ p ∈ known, p.Prime)
    {p a : ℕ} {factors : List (ℕ × ℕ)} (h : lucasCheck known p a factors = true) : p.Prime := by
  obtain ⟨conditions, tests⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp, size, factor, full⟩ := of_decide_eq_true conditions
  refine erdos396_lucas p a hp size full (fun q hq hdiv => ?_)
  rw [factor] at hdiv
  obtain ⟨_, hm, hd⟩ := (Prime.dvd_prod_iff hq.prime).mp hdiv
  obtain ⟨⟨r, e⟩, hr, rfl⟩ := List.mem_map.mp hm
  obtain ⟨mem, remainder⟩ := of_decide_eq_true (List.all_eq_true.mp tests (r, e) hr)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hk r mem)).mp (hq.dvd_of_dvd_pow hd)
  exact remainder

private def extendPrimes (known : List ℕ) : List (ℕ × ℕ × List (ℕ × ℕ)) → List ℕ
  | [] => known
  | (p, a, factors) :: rest =>
    extendPrimes (if lucasCheck known p a factors then p :: known else known) rest

private theorem extendPrimes_prime (rows : List (ℕ × ℕ × List (ℕ × ℕ))) (known : List ℕ)
    (hk : ∀ p ∈ known, p.Prime) : ∀ p ∈ extendPrimes known rows, p.Prime := by
  induction rows generalizing known with
  | nil => exact hk
  | cons row rest ih =>
    obtain ⟨p, a, factors⟩ := row
    unfold extendPrimes
    apply ih
    split
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact lucasCheck_prime hk ‹_›
      · exact hk q hq
    · exact hk


private def sites : List (ℕ × List (ℕ × ℕ)) :=
  [(70020105129170771310930235, [(5,1), (43,2), (47,1), (15754457,1), (10228561149857,1)]),
   (70020105129170771310930236, [(2,2), (7,1), (17,1), (23,1), (293,1), (227719,1), (230203,1), (416399407,1)]),
   (70020105129170771310930237, [(3,1), (563,1), (5351,1), (1183993,1), (6543483673931,1)]),
   (70020105129170771310930238, [(2,1), (11,1), (151,1), (157,1), (5009,1), (9531773,1), (2811892771,1)]),
   (70020105129170771310930239, [(71,1), (79,1), (8963,1), (407707,1), (3416140735031,1)]),
   (70020105129170771310930240, [(2,6), (3,2), (5,1), (35083,1), (184157,1), (3763096156583,1)]),
   (70020105129170771310930241, [(41,1), (191,1), (5503,1), (22907,1), (53309,1), (1330568599,1)]),
   (70020105129170771310930242, [(2,1), (163,1), (1373,1), (10301,1), (31055489,1), (489009011,1)]),
   (70020105129170771310930243, [(3,1), (7,1), (140729,1), (4205234533,1), (5634166019,1)]),
   (70020105129170771310930244, [(2,2), (107,1), (12583,1), (95717,1), (667103,1), (203616431,1)]),
   (70020105129170771310930245, [(5,1), (127,1), (150077,1), (4814779,1), (152601406289,1)]),
   (70020105129170771310930246, [(2,1), (3,1), (13,1), (379,1), (40639,1), (56040433,1), (1040026609,1)]),
   (70020105129170771310930247, [(829,1), (7129,1), (390809,1), (1051277,1), (28837519,1)]),
   (70020105129170771310930248, [(2,3), (89,1), (6481,1), (4036171,1), (3759509492579,1)]),
   (70020105129170771310930249, [(3,3), (11,1), (19,1), (4201,1), (41023,1), (144103,1), (499642747,1)]),
   (70020105129170771310930250, [(2,1), (5,3), (7,1), (51383,1), (2279447,1), (341614073503,1)]),
   (70020105129170771310930251, [(29,1), (137,1), (2579517293,1), (6832281470059,1)]),
   (70020105129170771310930252, [(2,2), (3,1), (347,1), (11489,1), (11461433,1), (127699997339,1)])]

private def firstIndex : ℕ := 70020105129170771310930234

private def localCheck (n : ℕ) (pe : ℕ × ℕ) : Bool :=
  decide (pe.1 ∈ extendPrimes smallPrimes lucasRows ∧ ¬pe.1^(pe.2+1) ∣ n ∧
    pe.2 ≤ ((Finset.Ico 1 (Nat.log pe.1 (n+n)+1)).filter fun j =>
      pe.1^j ≤ n%pe.1^j + n%pe.1^j).card)

private def siteCheck (row : ℕ × List (ℕ × ℕ)) : Bool :=
  decide (0<row.1 ∧ row.1=factorProduct row.2) && row.2.all (localCheck row.1)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem all_checks : sites.all siteCheck=true := by decide +kernel

private lemma grows_at_own_center {n : ℕ} {fs : List (ℕ × ℕ)}
    (hs : siteCheck (n,fs)=true) : n∣n.centralBinom := by
  obtain ⟨data_ok,checks⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨nz,prod⟩ := of_decide_eq_true data_ok
  change n = factorProduct fs at prod
  change 0<n at nz
  change fs.all (localCheck n) = true at checks
  rw [←Nat.factorization_prime_le_iff_dvd nz.ne' (Nat.centralBinom_pos n).ne']
  intro p prime
  by_cases divides : p∣n
  · rw [prod] at divides
    obtain ⟨_,mem,dp⟩ := (Prime.dvd_prod_iff prime.prime).mp divides
    obtain ⟨⟨q,e⟩,memq,rfl⟩ := List.mem_map.mp mem
    obtain ⟨known,top,carries⟩ := of_decide_eq_true (List.all_eq_true.mp checks (q,e) memq)
    have qp := extendPrimes_prime lucasRows smallPrimes smallPrimes_prime q known
    obtain rfl := (Nat.prime_dvd_prime_iff_eq prime qp).mp (prime.dvd_of_dvd_pow dp)
    have bound : n.factorization p ≤ e := by
      by_contra! high
      exact top ((prime.pow_dvd_iff_le_factorization nz.ne').2 (by omega))
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' prime (Nat.lt_succ_self _)]
    exact bound.trans carries
  · rw [Nat.factorization_eq_zero_of_not_dvd divides]
    exact Nat.zero_le _

private theorem eighteen (j : ℕ) (hj : j<18) :
    firstIndex+j+1 ∣ (firstIndex+j+1).centralBinom := by
  have cover : ∀ k : Fin 18, firstIndex+k.val+1 ∈ sites.map Prod.fst := by decide +kernel
  obtain ⟨⟨n,fs⟩,mem,eq⟩ := List.mem_map.mp (cover ⟨j,hj⟩)
  change n=firstIndex+j+1 at eq
  subst n
  exact grows_at_own_center (List.all_eq_true.mp all_checks _ mem)



def H1 : Prop :=
  ∀ a L d : ℕ,
    (∀ j < L, a+j+1 ∣ d*(a+j+1).centralBinom) ↔
    (Finset.range L).lcm (fun j =>
      (a+j+1)/((a+j+1).gcd (a+j+1).centralBinom)) ∣ d

def H2 : Prop :=
  ∀ r : ℕ, 18 < r → ∃ a L : ℕ,
    r*((Finset.range L).lcm (fun j =>
      (a+j+1)/((a+j+1).gcd (a+j+1).centralBinom))) ≤ L

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2.H2 := by
  intro hh h
  apply sufficient _ hh h
  intro r hr
  exact ⟨firstIndex,fun j hj => eighteen j (hj.trans_le hr)⟩

theorem fixed_window_criterion : H1 := fixed

theorem unbounded_criterion : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2.H2 ↔ H2 :=
  ⟨necessary,main fixed_window_criterion⟩

theorem eighteen_governors (j : ℕ) (hj : j < 18) :
    70020105129170771310930234+j+1 ∣ (70020105129170771310930234+j+1).centralBinom :=
  eighteen j hj

theorem coupled_gcd_closure {a r d e : ℕ} (dp : 0 < d) (ep : 0 < e)
    (hd : ∀ j < r*d, a+j+1 ∣ d*(a+j+1).centralBinom)
    (he : ∀ j < r*e, a+j+1 ∣ e*(a+j+1).centralBinom) :
    ∀ j < r*(d.gcd e), a+j+1 ∣ (d.gcd e)*(a+j+1).centralBinom := by
  have one : feasible a r d := ⟨dp,(fixed ..).mp hd⟩
  have two : feasible a r e := ⟨ep,(fixed ..).mp he⟩
  exact (fixed ..).mpr (gcd_feasible one two).2

theorem least_coupled_multiplier (a r : ℕ)
    (exists_good : ∃ d : ℕ, 0<d ∧ ∀ j < r*d, a+j+1 ∣ d*(a+j+1).centralBinom) :
    ∃ d : ℕ, 0<d ∧ (∀ j < r*d, a+j+1 ∣ d*(a+j+1).centralBinom) ∧
      d=(Finset.range (r*d)).lcm (fun j => (a+j+1)/((a+j+1).gcd (a+j+1).centralBinom)) ∧
      ∀ e : ℕ, 0<e → (∀ j < r*e, a+j+1 ∣ e*(a+j+1).centralBinom) → d∣e := by
  obtain ⟨c,cp,hit⟩ := exists_good
  have hc : feasible a r c := ⟨cp,(fixed ..).mp hit⟩
  obtain ⟨d,hd,eq,least⟩ := least_feasible ⟨c,hc⟩
  exact ⟨d,hd.1,(fixed ..).mpr hd.2,eq.symm,fun e ep hit =>
    least e ⟨ep,(fixed ..).mp hit⟩⟩

theorem bounded_multiplier_search (a r B : ℕ) :
    (∃ d ≤ B, 0<d ∧ ∀ j < r*d, a+j+1 ∣ d*(a+j+1).centralBinom) ↔
    let F := fun d : ℕ => (Finset.range (r*d)).lcm
      (fun j => (a+j+1)/((a+j+1).gcd (a+j+1).centralBinom))
    F^[Nat.log 2 B+1] 1 ≤ B := by
  change _ ↔ orbit a r (Nat.log 2 B+1) ≤ B
  rw [←capped]
  constructor
  · rintro ⟨d,db,dp,hit⟩
    exact ⟨d,db,dp,(fixed ..).mp hit⟩
  · rintro ⟨d,db,hd⟩
    exact ⟨d,db,hd.1,(fixed ..).mpr hd.2⟩

private lemma odd_prime_misses_own_binomial {p : ℕ} (hp : p.Prime) (odd : 2<p) :
    ¬p ∣ p.centralBinom := by
  intro hd
  have hpos := hp.factorization_pos_of_dvd (Nat.centralBinom_pos p).ne' hd
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self _),Finset.card_pos] at hpos
  obtain ⟨j,hj⟩ := hpos
  obtain ⟨jr,carry⟩ := mem_filter.mp hj
  have one := (mem_Ico.mp jr).1
  by_cases eq : j=1
  · subst j
    simp only [pow_one,Nat.mod_self,Nat.add_zero] at carry
    omega
  · have hsq : p^2 ≤ p^j := Nat.pow_le_pow_right hp.pos (by omega)
    have hmax := Nat.mod_le p (p^j)
    nlinarith

/-- Bertrand's theorem prevents any coupled window of length r*d from
reaching the double of its left endpoint when r ≥ 3. -/
theorem bertrand_length_obstruction {a r d : ℕ} (hr : 3≤r) (dp : 0<d)
    (hit : ∀ j < r*d, a+j+1 ∣ d*(a+j+1).centralBinom) :
    r*d<a := by
  by_contra! long
  let b := max a d
  have db : d≤b := le_max_right .. 
  have ab : a≤b := le_max_left .. 
  have bb : 0<b := lt_of_lt_of_le dp db
  have three := Nat.mul_le_mul_right d hr
  have ex : ∃ p : ℕ, p.Prime ∧ 2<p ∧ a<p ∧ d<p ∧ p≤a+r*d := by
    by_cases small : b≤1
    · exact ⟨3,by decide,by decide,by omega,by omega,by omega⟩
    obtain ⟨p,hp,bp,hi⟩ := Nat.exists_prime_lt_and_le_two_mul b bb.ne'
    refine ⟨p,hp,by omega,by omega,by omega,?_⟩
    dsimp [b] at hi
    rcases le_total a d with ge|ge
    · rw [max_eq_right ge] at hi; omega
    · rw [max_eq_left ge] at hi; omega
  obtain ⟨p,prime,odd,ap,pd,hi⟩ := ex
  have hh := hit (p-a-1) (by omega)
  rw [show a+(p-a-1)+1=p by omega] at hh
  rcases prime.dvd_mul.mp hh with h|h
  · exact (not_le_of_gt pd) (Nat.le_of_dvd dp h)
  · exact (odd_prime_misses_own_binomial prime odd) h

/-- With r ≥ 3, feasibility at a *fixed start* has a finite decision
bound that uses the start alone. No externally supplied cap is needed. -/
theorem fixed_start_decision (a r : ℕ) (hr : 3≤r) :
    (∃ d : ℕ, 0<d ∧ ∀ j < r*d, a+j+1 ∣ d*(a+j+1).centralBinom) ↔
    let B := (a-1)/r
    let F := fun d : ℕ => (Finset.range (r*d)).lcm
      (fun j => (a+j+1)/((a+j+1).gcd (a+j+1).centralBinom))
    F^[Nat.log 2 B+1] 1 ≤ B := by
  rw [←bounded_multiplier_search]
  constructor
  · rintro ⟨d,dp,hit⟩
    have lt := bertrand_length_obstruction hr dp hit
    have bd : d≤(a-1)/r := by
      apply (Nat.le_div_iff_mul_le (by omega)).2
      rw [Nat.mul_comm]; omega
    exact ⟨d,bd,dp,hit⟩
  · rintro ⟨d,_,dp,hit⟩; exact ⟨d,dp,hit⟩

/-- The unbounded parent is equivalent to searching only over a single
starting index for each r > 18, with the test at every start finite. -/
theorem single_start_criterion : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2.H2 ↔
    ∀ r : ℕ, 18<r → ∃ a : ℕ,
      let B := (a-1)/r
      let F := fun d : ℕ => (Finset.range (r*d)).lcm
        (fun j => (a+j+1)/((a+j+1).gcd (a+j+1).centralBinom))
      F^[Nat.log 2 B+1] 1 ≤ B := by
  constructor
  · intro all r hr
    obtain ⟨a,d,dp,hit⟩ := all r
    exact ⟨a,(fixed_start_decision a r (by omega)).mp ⟨d,dp,hit⟩⟩
  · intro search r
    by_cases low : r≤18
    · refine ⟨firstIndex,1,by decide,?_⟩
      simpa using fun j (hj : j<r) => eighteen j (hj.trans_le low)
    obtain ⟨a,cert⟩ := search r (by omega)
    obtain ⟨d,dp,hit⟩ := (fixed_start_decision a r (by omega)).mpr cert
    exact ⟨a,d,dp,hit⟩

/-- The whole feasible window is strictly to the left of every prime above
a. Thus the distance to the next prime gives an effective local cap. -/
theorem prime_gap_obstruction {a r d q : ℕ} (hr : 3≤r) (dp : 0<d)
    (hit : ∀ j < r*d, a+j+1 ∣ d*(a+j+1).centralBinom)
    (hq : q.Prime) (aq : a<q) : a+r*d<q := by
  have small := bertrand_length_obstruction hr dp hit
  have dsmall : d≤r*d := Nat.le_mul_of_pos_left d (by omega)
  have odd : 2<q := by
    have := Nat.mul_le_mul_left 3 dp
    have := Nat.mul_le_mul_right d hr
    omega
  by_contra! inwin
  have h := hit (q-a-1) (by omega)
  rw [show a+(q-a-1)+1=q by omega] at h
  rcases hq.dvd_mul.mp h with div|div
  · have := Nat.le_of_dvd dp div; omega
  · exact odd_prime_misses_own_binomial hq odd div

theorem prime_gap_decision (a r q : ℕ) (hr : 3≤r) (hp : q.Prime) (aq : a<q) :
    (∃ d : ℕ, 0<d ∧ ∀ j < r*d, a+j+1 ∣ d*(a+j+1).centralBinom) ↔
    let B := (q-a-1)/r
    let F := fun d : ℕ => (Finset.range (r*d)).lcm
      (fun j => (a+j+1)/((a+j+1).gcd (a+j+1).centralBinom))
    F^[Nat.log 2 B+1] 1 ≤ B := by
  rw [←bounded_multiplier_search]
  constructor
  · rintro ⟨d,dp,hit⟩
    have lt := prime_gap_obstruction hr dp hit hp aq
    have bd : d≤(q-a-1)/r := by
      apply (Nat.le_div_iff_mul_le (by omega)).2
      rw [Nat.mul_comm]; omega
    exact ⟨d,bd,dp,hit⟩
  · rintro ⟨d,_,dp,hit⟩; exact ⟨d,dp,hit⟩


end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R3
