import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
# The small prime divisors of the dyadic component

Write M = 2^a+1. The product of all primes p dividing M with p² ≤ a³ is at
most 2^s(a) for large a, where s(a) = o(a). The threshold is uniform in S
and the estimate uses only properties of M.

For each multiplicative order d dividing 2a, take r on the scale a^(3/4).
If d ≤ r, the entire product in that class divides 2^d-1. If d > r, the
integers (p-1)/d are distinct and at most r. Summing the binary logarithms
over the divisors of 2a and using the elementary divisor bound gives the result.

After dividing 2^(a/2) by the exact product of the small primes outside S,
let B be the integer quotient. It is at least 2^(a/2-s(a)). The open steps
exclude an individual prime above B and a squarefree divisor p*d crossing B
with p the least prime and √B < d ≤ B. Multiplying the large primes in
descending order proves the converse without a loss at the endpoint.

The divisor-count proof is due to @JaviSoto (PR #4898), as reused by
@ppleskov (PR #19690). The order partition for this seed also appears in
@CBaquero's PR #43411. The parent reduction is due to @proxical (PR #53618).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Finset

-- Divisor bound of @JaviSoto, PR #4898, via @ppleskov, PR #19690.
private lemma exponential_majorant (k : ℕ) :
    ∃ C : ℕ, 0<C ∧ ∀ e : ℕ, (e+1)^k ≤ C*2^e := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ)<2)
  obtain ⟨N,tail⟩ := Filter.eventually_atTop.mp
    (lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  refine ⟨max 2 ((N+1)^k),by positivity,?_⟩
  intro e
  by_cases early : e<N
  · calc
      _ ≤ (N+1)^k := Nat.pow_le_pow_left (by omega) _
      _ ≤ max 2 ((N+1)^k) := le_max_right ..
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
  · have frac := tail (e+1) (by omega)
    change ((e+1:ℕ):ℝ)^k/(2:ℝ)^(e+1)<1 at frac
    have small : (e+1)^k ≤ (2:ℕ)^(e+1) := by
      exact_mod_cast ((div_lt_one (by positivity)).mp frac).le
    rw [pow_succ,mul_comm] at small
    exact small.trans (Nat.mul_le_mul_right _ (le_max_left ..))

/-- Elementary divisor bound: any fixed power of the divisor count grows at most
linearly. Splitting primes at 2^k pays a constant only for a fixed finite set. -/
private theorem divisor_subpower (k : ℕ) : ∃ C : ℕ, 0<C ∧ ∀ t : ℕ, 0<t →
    t.divisors.card^k ≤ C*t := by
  obtain ⟨B,bp,exp⟩ := exponential_majorant k
  refine ⟨B^(2^k),pow_pos bp _,?_⟩
  intro t tp
  have fac (p : ℕ) (hp:p∈t.primeFactors) : (t.factorization p+1)^k ≤
      (if p<2^k then B else 1)*p^(t.factorization p) := by
    let e := t.factorization p
    have pp := (Nat.prime_of_mem_primeFactors hp).two_le
    split_ifs with small
    · exact (exp e).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pp e))
    · rw [one_mul]
      calc
        (e+1)^k ≤ (2^e)^k := Nat.pow_le_pow_left (show e<2^e from Nat.lt_two_pow_self) _
        _ = (2^k)^e := by rw [←pow_mul,←pow_mul,Nat.mul_comm e k]
        _ ≤ p^e := Nat.pow_le_pow_left (by omega) _
  calc
    _ = ∏ p ∈ t.primeFactors, (t.factorization p+1)^k := by
      rw [Nat.card_divisors tp.ne',prod_pow]
    _ ≤ ∏ p ∈ t.primeFactors, ((if p<2^k then B else 1)*p^(t.factorization p)) :=
      prod_le_prod' fac
    _ = B^(t.primeFactors.filter (·<2^k)).card*t := by
      rw [prod_mul_distrib,←Nat.prod_primeFactors_pow_factorization tp.ne']
      congr 1
      rw [←prod_const]
      exact (prod_filter _ _).symm
    _ ≤ _ := by
      apply Nat.mul_le_mul_right t
      apply Nat.pow_le_pow_right bp
      exact (card_le_card (t:=range (2^k)) (fun p hp => mem_range.mpr (mem_filter.mp hp).2)).trans_eq
        (card_range _)

/-- The standard order partition of the seed, also used by @CBaquero in PR #43411. -/
private lemma period_data {a p : ℕ} (ha : 0 < a) (hp : p ∈ (2^a+1).primeFactors) :
    (orderOf (2 : ZMod p)) ∈ (2*a).divisors ∧ (orderOf (2 : ZMod p)) ∣ p-1 ∧ p ∣ 2^((orderOf (2 : ZMod p)))-1 := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have dv := Nat.dvd_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨pp⟩
  have p2 : p ≠ 2 := by
    intro e
    have h := dvd_pow_self 2 ha.ne'
    simp [e, Nat.dvd_add_right h] at dv
  have nz : (2 : ZMod p) ≠ 0 := by
    intro eqn
    exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast eqn)))
  have neg : (2 : ZMod p)^a = -1 := by
    have zero := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr dv
    push_cast at zero
    exact eq_neg_of_add_eq_zero_left zero
  refine ⟨Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one ?_, by positivity⟩,
    ZMod.orderOf_dvd_card_sub_one nz, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  · rw [Nat.mul_comm, pow_mul, neg]
    norm_num
  · rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_one,
      Nat.cast_ofNat, pow_orderOf_eq_one, sub_self]

/-- In one order class, either the product divides a short Mersenne number, or
the distinct positive integers (p-1)/d fit in a short interval. -/
private lemma row_bound {d r L : ℕ} {F : Finset ℕ} (hd : 0 < d) (hr : 1 ≤ r)
    (size : r*r ≤ 2^L) (logSize : r ≤ L*(r+1))
    (data : ∀ p ∈ F, p.Prime ∧ p ≤ r*r ∧ d ∣ p-1 ∧ p ∣ 2^d-1) :
    ∏ p ∈ F, p ≤ 2^(L*(r+1)) := by
  by_cases short : d ≤ r
  · have pos : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
    have sub : F ⊆ (2^d-1).primeFactors := fun p h =>
      Nat.mem_primeFactors.mpr ⟨(data p h).1, (data p h).2.2.2, by omega⟩
    have div : (∏ p ∈ F, p) ∣ 2^d-1 :=
      (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) sub).trans (Nat.prod_primeFactors_dvd _)
    exact (Nat.le_of_dvd (by omega) div).trans
      ((Nat.sub_le ..).trans (Nat.pow_le_pow_right (by decide) (short.trans logSize)))
  · let f := fun p : ℕ => (p-1)/d
    have rep (p : ℕ) (h : p ∈ F) : f p * d + 1 = p := by
      have ht := (data p h).1.two_le
      dsimp [f]
      rw [Nat.div_mul_cancel (data p h).2.2.1]
      omega
    have incl (p : ℕ) (h : p ∈ F) : f p ∈ range (r+1) := by
      apply mem_range.mpr
      by_contra! bad
      have big := Nat.mul_le_mul bad (show r ≤ d by omega)
      have eqn := rep p h
      have bound := (data p h).2.1
      nlinarith
    have inj : Set.InjOn f F := by
      intro p hp q hq eqn
      rw [← rep p hp, ← rep q hq, eqn]
    have card := Finset.card_le_card_of_injOn f incl inj
    rw [card_range] at card
    calc
      ∏ p ∈ F, p ≤ ∏ _p ∈ F, 2^L := Finset.prod_le_prod' fun p h => (data p h).2.1.trans size
      _ = 2^(L*F.card) := by simp [pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left L card)

/-- Every collection of seed primes with p² ≤ a³ has a logarithmic product
bound obtained by summing the estimates for its multiplicative order classes. -/
private lemma smooth_bound {a k : ℕ} (ha : 0 < a) (hk : 0 < k) (top : a ≤ 2^(16*k))
    (F : Finset ℕ) (sub : F ⊆ (2^a+1).primeFactors) (small : ∀ p ∈ F, p^2 ≤ a^3) :
    ∏ p ∈ F, p ≤ 2^((24*k*(2^(12*k)+1))*(2*a).divisors.card) := by
  let r := 2^(12*k)
  have rr : r*r = 2^(24*k) := by dsimp [r]; rw [← pow_add]; congr 1; omega
  have mp (p : ℕ) (hp : p ∈ F) := period_data ha (sub hp)
  have mapsto : ∀ p ∈ F, (orderOf (2 : ZMod p)) ∈ (2*a).divisors := fun p hp => (mp p hp).1
  rw [← Finset.prod_fiberwise_of_maps_to mapsto (fun p : ℕ => p)]
  calc
    _ ≤ ∏ _d ∈ (2*a).divisors, 2^(24*k*(r+1)) := by
      apply Finset.prod_le_prod'
      intro d hd
      apply row_bound (Nat.pos_of_mem_divisors hd) (show 1 ≤ r from Nat.one_le_pow _ _ (by decide))
        rr.le (by nlinarith [show 1 ≤ 24*k by omega])
      intro p hp
      obtain ⟨mem, eqn⟩ := mem_filter.mp hp
      obtain ⟨_, step, mersenne⟩ := mp p mem
      refine ⟨Nat.prime_of_mem_primeFactors (sub mem), ?_, eqn ▸ step, eqn ▸ mersenne⟩
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      calc
        p^2 ≤ a^3 := small p mem
        _ ≤ (2^(16*k))^3 := Nat.pow_le_pow_left top _
        _ = (r*r)^2 := by rw [rr, ← pow_mul, ← pow_mul]; congr 1; omega
    _ = _ := by simp [r, pow_mul]

/-- A sublinear bound on the binary logarithm of the small-prime product. -/
theorem smallExponent_sublinear (N : ℕ) :
    ∃ A : ℕ, ∀ a ≥ A, N*(2^(15*(Nat.log 2 a / 16 + 1))) ≤ a := by
  refine ⟨2^(16*(N+16)), ?_⟩
  intro a ha
  have ha' := Nat.le_log_of_pow_le (by decide : 1 < 2) ha
  let t := Nat.log 2 a / 16
  have ht : N+16 ≤ t := by dsimp [t]; omega
  have hn : N ≤ 2^(t-15) := (show N ≤ t-15 by omega).trans (Nat.lt_two_pow_self.le)
  have ap : 0 < a := (pow_pos (by decide : 0 < 2) _).trans_le ha
  calc
    N*(2^(15*(Nat.log 2 a / 16 + 1))) ≤ 2^(t-15)*2^(15*(t+1)) := Nat.mul_le_mul_right _ hn
    _ = 2^(16*t) := by rw [← pow_add]; congr 1; omega
    _ ≤ a := Nat.pow_le_of_le_log ap.ne' (by dsimp [t]; omega)

private lemma linear_bound {k : ℕ} (hk : 10 ≤ k) : 48*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

theorem small_prime_product :
    ∃ A : ℕ, ∀ a ≥ A, ∀ F : Finset ℕ, F ⊆ (2^a+1).primeFactors →
      (∀ p ∈ F, p^2 ≤ a^3) → ∏ p ∈ F, p ≤ 2^((2^(15*(Nat.log 2 a / 16 + 1)))) := by
  obtain ⟨C, _, tau⟩ := divisor_subpower 16
  refine ⟨2^(16*(C+10)), ?_⟩
  intro a ha F sub small
  let k := Nat.log 2 a / 16 + 1
  have base := Nat.le_log_of_pow_le (by decide : 1 < 2) ha
  have hk : C + 10 ≤ k := by dsimp [k]; omega
  have ap : 0 < a := (pow_pos (by decide : 0 < 2) _).trans_le ha
  have top : a ≤ 2^(16*k) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a).le.trans
    (Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega))
  have count : (2*a).divisors.card ≤ 2^(2*k) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 16 ≠ 0)).mp
    calc
      (2*a).divisors.card^16 ≤ C*(2*a) := tau _ (by positivity)
      _ ≤ 2^k*(2*2^(16*k)) := Nat.mul_le_mul
        ((show C ≤ k by omega).trans Nat.lt_two_pow_self.le) (Nat.mul_le_mul_left 2 top)
      _ = 2^(k+(16*k+1)) := by rw [pow_add, pow_succ]; ring
      _ ≤ (2^(2*k))^16 := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have size : 24*k*(2^(12*k)+1) ≤ 2^(13*k) := by
    calc
      24*k*(2^(12*k)+1) ≤ (48*k)*2^(12*k) := by
        have one : 1 ≤ (2:ℕ)^(12*k) := Nat.one_le_pow _ _ (by decide)
        nlinarith [Nat.mul_le_mul_left (24*k) one]
      _ ≤ 2^k*2^(12*k) := Nat.mul_le_mul_right _ (linear_bound (by omega))
      _ = 2^(13*k) := by rw [←pow_add]; congr 1; omega
  apply (smooth_bound ap (by omega) top F sub small).trans
  apply Nat.pow_le_pow_right (by decide)
  calc _ ≤ 2^(13*k)*2^(2*k) := Nat.mul_le_mul size count
       _ = (2^(15*(Nat.log 2 a / 16 + 1))) := by change _ = 2^(15*k); rw [←pow_add]; congr 1; omega

/-- The exact quotient after removing primes with p² ≤ a³ still has
a binary logarithm of at least a/2 − o(a). -/
theorem quotient_lower : ∃ A : ℕ, ∀ a ≥ A, ∀ S : Finset ℕ,
    let Q := (2^a+1).primeFactors.filter fun p => p ∉ S
    let m := ∏ p ∈ Q.filter (fun p => p^2 ≤ a^3), p
    2^(a/2-2^(15*(Nat.log 2 a/16+1))) ≤ 2^(a/2)/m := by
  obtain ⟨A, mass⟩ := small_prime_product
  obtain ⟨D, sublinear⟩ := smallExponent_sublinear 2
  refine ⟨max A D, ?_⟩
  intro a ha S
  let Q := (2^a+1).primeFactors.filter fun p => p ∉ S
  let F := Q.filter (fun p => p^2 ≤ a^3)
  let s := 2^(15*(Nat.log 2 a/16+1))
  have exponent := sublinear a ((le_max_right _ _).trans ha)
  have inc : F ⊆ (2^a+1).primeFactors := fun p h => (mem_filter.mp (mem_filter.mp h).1).1
  have bound : (∏ p ∈ F, p) ≤ 2^s := mass a ((le_max_left _ _).trans ha)
    F inc (fun _ h => (mem_filter.mp h).2)
  have pos : 0 < ∏ p ∈ F, p := prod_pos fun p h => (Nat.prime_of_mem_primeFactors (inc h)).pos
  apply (Nat.le_div_iff_mul_le pos).mpr
  calc
    _ ≤ 2^(a/2-s)*2^s := Nat.mul_le_mul_left _ bound
    _ = 2^(a/2) := by rw [←pow_add]; congr 1; dsimp [s]; omega

/-- A first crossing in descending prime order is witnessed by a single prime
or by a squarefree cofactor in (√B,B]. Conversely every such violation forces
the full product above B. -/
theorem product_iff {M B : ℕ} {T : Finset ℕ} (seed : T ⊆ M.primeFactors) (one : 1 ≤ B) :
    (∏ p ∈ T, p ≤ B) ↔
      (∀ p ∈ T, p ≤ B) ∧
      (∀ p ∈ T, p ≤ B → ∀ d : ℕ, Squarefree d → p*d ∣ M →
        (∀ q ∈ d.primeFactors, p < q ∧ q ∈ T) → d ≤ B → B < d^2 → p*d ≤ B) := by
  have primes (p : ℕ) (h : p ∈ T) : p.Prime := Nat.prime_of_mem_primeFactors (seed h)
  have pos : 0 < ∏ p ∈ T, p := prod_pos fun p h => (primes p h).pos
  constructor
  · intro total
    constructor
    · intro p hp
      exact (Nat.le_of_dvd pos (Finset.dvd_prod_of_mem (fun x : ℕ => x) hp)).trans total
    · intro p hp _ d sq _ bigger _ _
      have incl : insert p d.primeFactors ⊆ T :=
        insert_subset hp (fun q h => (bigger q h).2)
      have pn : p ∉ d.primeFactors := fun h => (lt_irrefl _) (bigger p h).1
      have divides := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) incl
      rw [prod_insert pn, Nat.prod_primeFactors_of_squarefree sq] at divides
      exact (Nat.le_of_dvd pos divides).trans total
  · rintro ⟨single, interval⟩
    suffices aux : ∀ U : Finset ℕ, U ⊆ T → ∏ p ∈ U, p ≤ B from aux T (Subset.refl T)
    intro U
    induction U using Finset.induction_on_min with
    | empty => simp [one]
    | insert p U least ih =>
      intro sub
      have pin := sub (mem_insert_self p U)
      have rest : U ⊆ T := fun q h => sub (mem_insert_of_mem h)
      have le := ih rest
      have pn : p ∉ U := fun h => (lt_irrefl _) (least p h)
      rw [prod_insert pn]
      let d := ∏ q ∈ U, q
      have individual := single p pin
      change p*d ≤ B
      by_contra! excess
      have ne : U.Nonempty := by
        by_contra no
        have eqn := not_nonempty_iff_eq_empty.mp no
        simp [d, eqn] at excess
        omega
      obtain ⟨q, hq⟩ := ne
      have uPrime (q : ℕ) (h : q ∈ U) := primes q (rest h)
      have dp : 0 < d := Finset.prod_pos fun q h => (uPrime q h).pos
      have pd : p < d := (least q hq).trans_le
        (Nat.le_of_dvd dp (Finset.dvd_prod_of_mem (fun x : ℕ => x) hq))
      have sq : Squarefree d := by
        apply Finset.squarefree_prod_of_pairwise_isCoprime
        · intro v hv w hw hne
          exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (uPrime v hv) (uPrime w hw)).mpr hne)
        · intro v hv
          exact (uPrime v hv).prime.squarefree
      have div : p*d ∣ M := by
        have full := (Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) (sub.trans seed)).trans
          (Nat.prod_primeFactors_dvd M)
        simpa [d, prod_insert pn] using full
      have bigger (q : ℕ) (hq : q ∈ d.primeFactors) : p < q ∧ q ∈ T := by
        change q ∈ (∏ x ∈ U, x).primeFactors at hq
        rw [Nat.primeFactors_prod uPrime] at hq
        exact ⟨least q hq, rest hq⟩
      exact excess.not_ge (interval p pin individual d sq div bigger le
        (excess.trans_le (by simpa [pow_two] using Nat.mul_le_mul_right d pd.le)))

/-- Exclude a single large simple prime above the quotient. -/
def H1 : Prop :=
  ∀ j : Fin 45 × Fin 1738537, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    128 ∣ n.factorization 65537 →
    A ≤ padicValNat 2 n →
    let a := padicValNat 2 n
    let Q := (2^a+1).primeFactors.filter fun p => p ∉ S
    let m := ∏ p ∈ Q.filter (fun p => p^2 ≤ a^3), p
    let B := 2^(a/2)/m
    let T := Q.filter fun p => a^3 < p^2
    2^(a/2-2^(15*(Nat.log 2 a/16+1))) ≤ B →
    ∀ p ∈ T, p ≤ B

/-- Exclude a squarefree cofactor crossing the quotient after multiplication by its smaller prime. -/
def H2 : Prop :=
  ∀ j : Fin 45 × Fin 1738537, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    128 ∣ n.factorization 65537 →
    A ≤ padicValNat 2 n →
    let a := padicValNat 2 n
    let Q := (2^a+1).primeFactors.filter fun p => p ∉ S
    let m := ∏ p ∈ Q.filter (fun p => p^2 ≤ a^3), p
    let B := 2^(a/2)/m
    let T := Q.filter fun p => a^3 < p^2
    2^(a/2-2^(15*(Nat.log 2 a/16+1))) ≤ B →
    ∀ p ∈ T, p ≤ B → ∀ d : ℕ, Squarefree d → p*d ∣ 2^a+1 →
      (∀ q ∈ d.primeFactors, p < q ∧ q ∈ T) → d ≤ B → B < d^2 → p*d ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ j
  obtain ⟨A, first⟩ := h₁ j
  obtain ⟨D, second⟩ := h₂ j
  obtain ⟨K, lower⟩ := quotient_lower
  refine ⟨max K (max A D), ?_⟩
  intro n perfect nonsq S repeatSet admissible upper four three five seven nineteen
    extensions sixteen mod64 thirtyOne smallPrimes p223 p607 fortyEight thick two
    mod32 fermat threeCard card mem other exponent threshold
  let a := padicValNat 2 n
  let Q := (2^a+1).primeFactors.filter fun p => p ∉ S
  let F := Q.filter fun p => p^2 ≤ a^3
  let m := ∏ p ∈ F, p
  let T := Q.filter fun p => a^3 < p^2
  let B := 2^(a/2)/m
  have hk : K ≤ a := (le_max_left ..).trans threshold
  have both : max A D ≤ a := (le_max_right ..).trans threshold
  have bound := lower a hk S
  have pos : 1 ≤ B := (Nat.one_le_pow _ _ (by decide)).trans bound
  have seed : T ⊆ (2^a+1).primeFactors := fun p h => (mem_filter.mp (mem_filter.mp h).1).1
  have remaining := (product_iff seed pos).mpr
    ⟨first n perfect nonsq S repeatSet admissible upper four three five seven nineteen
      extensions sixteen mod64 thirtyOne smallPrimes p223 p607 fortyEight thick two
      mod32 fermat threeCard card mem other exponent ((le_max_left ..).trans both) bound,
    second n perfect nonsq S repeatSet admissible upper four three five seven nineteen
      extensions sixteen mod64 thirtyOne smallPrimes p223 p607 fortyEight thick two
      mod32 fermat threeCard card mem other exponent ((le_max_right ..).trans both) bound⟩
  have part : m*(∏ p ∈ T, p) = ∏ p ∈ Q, p := by
    have eqn : (Q.filter fun p => ¬p^2 ≤ a^3) = T := by ext p; simp [T]
    have split := Finset.prod_filter_mul_prod_filter_not Q (fun p => p^2 ≤ a^3) (fun p => p)
    rw [eqn] at split
    exact split
  change ∏ p ∈ Q, p ≤ 2^(a/2)
  rw [←part, Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le (show 0 < m from prod_pos (fun p h =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp h).1).1).pos))).mp remaining

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
