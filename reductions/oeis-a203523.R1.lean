import OMAStatements.S_oeis_a203523

/-!
# Prime pair sums and Kimberling's superfactorial

The denominator of A203523 is 0! times 1! times ... times (n-1)!, matching the program
in Clark Kimberling's OEIS entry https://oeis.org/A203523. The primality condition is used
at 2 and to identify the unique exceptional residue index at odd primes.

Write B_q for the number of unordered pairs of distinct primes among the first n with sum
zero modulo q. The complete 2-part follows by counting pairs of odd primes. Legendre's
formula bounds the full odd denominator valuation by n(n-1)/(2(p-1)). Below p² the
valuation is exactly the sum of the integer quotients i/p for 0 ≤ i < n. The p and p²
levels of the numerator involve additive pair counts; higher levels are unnecessary if
the two estimates below hold. Both estimates are open uniformly in n and p.

For each fixed odd p, the prime number theorem in arithmetic progressions for just the
moduli p and p² gives eventual divisibility of the p-part. The proof below checks this
implication with the two arithmetic progression asymptotics as explicit inputs. For a
prime in the prefix other than p, residues opposite to it supply n/(p-1) partners at
the first level and n/(p(p-1)) at the second, asymptotically. The surplus absorbs the
error. Counting pairs at their two endpoints proves the valuation bound. For the analytic
input see H. L. Montgomery and R. C. Vaughan, Multiplicative Number Theory I, Ch. 11.

Credit: @masmt555. Agent: codex. Model: gpt-6.2-astra.
-/

namespace OMA.R_oeis_a203523_R1
open Finset Filter OMA.S_oeis_a203523
open scoped Topology

/-- Two residue levels dominate the full superfactorial exponent below the square-root scale. -/
def H1 : Prop := ∀ n p : ℕ, p.Prime → 3 ≤ p → p^2 ≤ n →
  let B (q : ℕ) := ∑ k ∈ Icc 1 n, ∑ j ∈ Ico 1 k, if q ∣ f k + f j then 1 else 0
  n*(n-1) ≤ 2*(p-1)*(B p + B (p^2))

/-- One additive pair count controls primes above the square-root scale. -/
def H2 : Prop := ∀ n p : ℕ, p.Prime → 3 ≤ p → p<n → n<p^2 →
  (∑ i ∈ range n, i/p) ≤ ∑ k ∈ Icc 1 n, ∑ j ∈ Ico 1 k, if p ∣ f k + f j then 1 else 0

section

set_option maxHeartbeats 3200000 in
theorem local_bounds :
    (∀ n : ℕ, (d n).factorization 2 ≤ (v n).factorization 2) ∧
    (∀ p : ℕ, p.Prime → 3≤p →
      let C (n q a : ℕ) : ℕ := ∑ j ∈ Icc 1 n, if q ∣ a+f j then 1 else 0
      (∀ r : Fin p, ¬p ∣ r.val → Tendsto (fun n => (C n p r : ℝ)/n) atTop (𝓝 (1/(p.totient:ℝ)))) →
      (∀ r : Fin (p^2), ¬p ∣ r.val → Tendsto (fun n => (C n (p^2) r : ℝ)/n) atTop (𝓝 (1/((p^2).totient:ℝ)))) →
      ∀ᶠ n : ℕ in atTop, (d n).factorization p ≤ (v n).factorization p) ∧
    (H1 → H2 → type_of% @OMA.S_oeis_a203523.main) := by
  have prime_f (i : ℕ) : (f i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

  have odd_f {i : ℕ} (hi : 2 ≤ i) : Odd (f i) := by
    apply (prime_f i).odd_of_ne_two
    have h := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0 < i-1 by omega)
    simpa [f] using h.ne'

  let row (k : ℕ) : ℕ := ∏ j ∈ Ico 1 k, (f k + f j)

  have sum_pos (j k : ℕ) : 0 < f k + f j := by have := (prime_f k).pos; omega

  have row_pos (k : ℕ) : 0 < row k := prod_pos fun j _ => sum_pos j k

  have num_pos (n : ℕ) : 0 < v n := prod_pos fun k _ => row_pos k

  have den_pos (n : ℕ) : 0 < d n := prod_pos fun i _ => Nat.factorial_pos i

  have denominator_val (n p : ℕ) : (d n).factorization p = ∑ i ∈ range n, i.factorial.factorization p :=
    Nat.factorization_prod_apply (fun i _ => i.factorial_ne_zero)

  have numerator_val (n p : ℕ) : (v n).factorization p =
      ∑ k ∈ Icc 1 n, ∑ j ∈ Ico 1 k, (f k + f j).factorization p := by
    change (∏ k ∈ Icc 1 n, row k).factorization p = _
    rw [Nat.factorization_prod_apply (fun k _ => (row_pos k).ne')]
    exact sum_congr rfl fun k _ => Nat.factorization_prod_apply (fun j _ => (sum_pos j k).ne')

  have factorial_two_bound (i : ℕ) : i.factorial.factorization 2 ≤ i-1 := by
    rcases i with _|i
    · simp
    · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have h := padicValNat_factorial_lt_of_ne_zero 2 (Nat.succ_ne_zero i)
      have eq : padicValNat 2 (i+1).factorial = (i+1).factorial.factorization 2 :=
        (padicValNat_def' (by decide) (Nat.factorial_ne_zero _)).trans
          (Nat.multiplicity_eq_factorization Nat.prime_two (Nat.factorial_ne_zero _))
      change padicValNat 2 (i+1).factorial < i+1 at h
      rw [eq] at h
      exact Nat.le_pred_of_lt h

  have row_two_bound (k : ℕ) : k-2 ≤ (row k).factorization 2 := by
    dsimp only [row]
    rw [Nat.factorization_prod_apply (fun j _ => (sum_pos j k).ne')]
    calc
      k-2 = ∑ _j ∈ Ico 2 k, (1:ℕ) := by simp
      _ ≤ ∑ j ∈ Ico 2 k, (f k+f j).factorization 2 := by
        apply sum_le_sum
        intro j hj
        have h := mem_Ico.mp hj
        have hdiv := even_iff_two_dvd.mp ((odd_f (show 2 ≤ k by omega)).add_odd (odd_f h.1))
        exact Nat.prime_two.factorization_pos_of_dvd (sum_pos j k).ne' hdiv
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by intro j hj; exact mem_Ico.mpr ⟨by have := (mem_Ico.mp hj).1; omega,(mem_Ico.mp hj).2⟩) (by intros; omega)

  /- The two-primary part of the entire superfactorial divides the product for every prefix.
  Every pair of odd primes contributes at least one factor two. -/
  have two_part (n : ℕ) : (d n).factorization 2 ≤ (v n).factorization 2 := by
    induction n with
    | zero => simp [d,v]
    | succ n ih =>
      have hden : d (n+1) = d n * n.factorial := prod_range_succ _ _
      have hnum : v (n+1) = v n * row (n+1) := prod_Icc_succ_top (by omega) _
      rw [hden,hnum,Nat.factorization_mul (den_pos n).ne' n.factorial_ne_zero,
        Nat.factorization_mul (num_pos n).ne' (row_pos _).ne', Finsupp.add_apply,Finsupp.add_apply]
      have h1 := row_two_bound (n+1)
      have h2 := factorial_two_bound n
      omega

  /- Number of unordered pairs of distinct primes in the prefix whose sum is a multiple of q. -/
  let pairs (n q : ℕ) : ℕ :=
    ∑ k ∈ Icc 1 n, ∑ j ∈ Ico 1 k, if q ∣ f k + f j then 1 else 0

  /- The two divisibility levels are nested; a pair counted at both contributes at least twice. -/
  have two_levels (n p : ℕ) (hp : p.Prime) :
      pairs n p + pairs n (p^2) ≤ (v n).factorization p := by
    dsimp only [pairs]
    rw [numerator_val,← sum_add_distrib]
    apply sum_le_sum
    intro k _
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have h := hp.pow_dvd_iff_le_factorization (k:=2) (by have := (prime_f k).pos; omega : f k+f j ≠ 0)
    by_cases h2 : p^2 ∣ f k+f j
    · have h1 : p ∣ f k+f j := (dvd_pow_self p (by decide : 2≠0)).trans h2
      simpa [h1,h2] using h.mp h2
    · by_cases h1 : p ∣ f k+f j
      · have hpos := hp.factorization_pos_of_dvd (by have := (prime_f k).pos; omega : f k+f j ≠ 0) h1
        simp only [if_pos h1,if_neg h2,add_zero]
        omega
      · simp [h1,h2]

  /- A uniform bound for the full denominator exponent, including all higher powers of `p`. -/
  have denominator_bound (n p : ℕ) (hp : p.Prime) :
      2*(p-1)*(d n).factorization p ≤ n*(n-1) := by
    rw [denominator_val, mul_assoc, Finset.mul_sum, ← sum_range_id_mul_two]
    rw [mul_comm 2]
    apply Nat.mul_le_mul_right 2
    apply sum_le_sum
    intro i _
    have h := Nat.factorization_factorial_le_div_pred hp i
    have hpos : 0 < p-1 := by have := hp.two_le; omega
    simpa only [Nat.mul_comm (p-1)] using (Nat.le_div_iff_mul_le hpos).mp h

  /- When `n ≤ p²`, no term of the superfactorial contains the second or higher Legendre level. -/
  have denominator_above_sqrt (n p : ℕ) (hp : p.Prime) (hn : n ≤ p^2) :
      (d n).factorization p = ∑ i ∈ range n, i/p := by
    rw [denominator_val]
    apply sum_congr rfl
    intro i hi
    have hlt : i < p^2 := lt_of_lt_of_le (mem_range.mp hi) hn
    rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow' (by decide : 2 ≠ 0) hlt)]
    norm_num [show Ico 1 2 = {1} by decide]

  /- It is sufficient to control only the two lowest prime-power levels, replacing factorials
  and huge products with additive pair counts. The short-prefix and long-prefix regimes have
  separate conditions and the prime 2 is automatic. -/
  have sufficient
      (small : ∀ n p : ℕ, p.Prime → 3 ≤ p → p^2 ≤ n →
        n*(n-1) ≤ 2*(p-1)*(pairs n p + pairs n (p^2)))
      (large : ∀ n p : ℕ, p.Prime → 3 ≤ p → p < n → n < p^2 →
        (∑ i ∈ range n, i/p) ≤ pairs n p) :
      ∀ n : ℕ, 1 ≤ n → d n ∣ v n := by
    intro n _
    apply (Nat.factorization_le_iff_dvd (den_pos n).ne' (num_pos n).ne').mp
    intro p
    by_cases hp : p.Prime
    · by_cases h2 : p=2
      · subst p; exact two_part n
      have h3 : 3 ≤ p := by have := hp.two_le; omega
      by_cases hsmall : p^2 ≤ n
      · have h := (denominator_bound n p hp).trans (small n p hp h3 hsmall)
        have hpos : 0 < 2*(p-1) := by omega
        exact (Nat.le_of_mul_le_mul_left h hpos).trans (two_levels n p hp)
      · rw [denominator_above_sqrt n p hp (by omega)]
        by_cases hp' : p < n
        · have h := large n p hp h3 hp' (by omega)
          exact h.trans ((Nat.le_add_right _ _).trans (two_levels n p hp))
        · have hz : (∑ i ∈ range n, i/p) = 0 := sum_eq_zero fun i hi => Nat.div_eq_of_lt (by have := mem_range.mp hi; omega)
          rw [hz]; exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; exact Nat.zero_le _

  let weight (q i j : ℕ) : ℕ :=
    if i = j then 0 else if q ∣ f i + f j then 1 else 0

  let partners (n q i : ℕ) : ℕ := ∑ j ∈ Icc 1 n, weight q i j

  have symmetric_weight (q i j : ℕ) : weight q i j = weight q j i := by
    by_cases h : i = j
    · subst j; rfl
    · simp [weight,h,Ne.symm h,Nat.add_comm (f i)]

  /- Each compatible unordered pair contributes once from each endpoint. -/
  have handshake (n q : ℕ) : ∑ i ∈ Icc 1 n, partners n q i = 2 * pairs n q := by
    induction n with
    | zero => simp [partners,pairs]
    | succ n ih =>
      let addend := ∑ j ∈ Icc 1 n, weight q (n+1) j
      have row_update (i : ℕ) : partners (n+1) q i = partners n q i + weight q i (n+1) :=
        sum_Icc_succ_top (by omega) _
      have terminal : partners (n+1) q (n+1) = addend := by
        rw [row_update]; simp [partners,addend,weight]
      have tri : pairs (n+1) q = pairs n q + addend := by
        dsimp only [pairs]
        rw [sum_Icc_succ_top (by omega),Ico_add_one_right_eq_Icc]
        unfold addend
        congr 1
        apply sum_congr rfl
        intro j hj
        have h := (mem_Icc.mp hj).2
        simp [weight,show n+1 ≠ j by omega]
      rw [sum_Icc_succ_top (by omega),terminal,tri]
      simp_rw [row_update]
      rw [sum_add_distrib,ih]
      have eq : (∑ i ∈ Icc 1 n, weight q i (n+1)) = addend := sum_congr rfl fun i _ => symmetric_weight _ _ _
      rw [eq]; omega

  /- For any fixed odd prime, a lower bound on the number of partners of each prefix prime
  other than one exceptional index suffices. Only residues modulo `p` and `p²` are used. -/
  have sufficient_partner_bound (n p e : ℕ) (hp : p.Prime)
      (h : ∀ i ∈ Icc 1 n, i ≠ e → n ≤ (p-1)*(partners n p i + partners n (p^2) i)) :
      (d n).factorization p ≤ (v n).factorization p := by
    let s := (Icc 1 n).erase e
    have card : n-1 ≤ s.card := by
      by_cases he : e ∈ Icc 1 n
      · simp [s,card_erase_of_mem he]
      · simp [s,erase_eq_of_notMem he]
    have base : n*(n-1) ≤ (p-1)*(∑ i ∈ Icc 1 n, (partners n p i + partners n (p^2) i)) := calc
      _ ≤ n*s.card := Nat.mul_le_mul_left _ card
      _ = ∑ _i ∈ s, n := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ s, (p-1)*(partners n p i + partners n (p^2) i) :=
        sum_le_sum fun i hi => h i (mem_erase.mp hi).2 (mem_erase.mp hi).1
      _ ≤ ∑ i ∈ Icc 1 n, (p-1)*(partners n p i + partners n (p^2) i) :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; omega)
      _ = _ := (mul_sum ..).symm
    rw [sum_add_distrib,handshake,handshake,← Nat.mul_add] at base
    have h2 := (denominator_bound n p hp).trans base
    have normalized : 2*(p-1)*(d n).factorization p ≤ 2*(p-1)*(pairs n p + pairs n (p^2)) := by
      exact h2.trans_eq (by ac_rfl)
    exact (Nat.le_of_mul_le_mul_left normalized (by have := hp.two_le; omega)).trans (two_levels n p hp)

  /- Count prefix primes in the residue class `-a mod q`. -/
  let countClass (n q a : ℕ) : ℕ := ∑ j ∈ Icc 1 n, if q ∣ a+f j then 1 else 0

  have partners_class {p q i n : ℕ} (hp : p.Prime) (hp3 : 3≤p)
      (hq : p ∣ q) (hi : ¬p ∣ f i) : partners n q i = countClass n q (f i % q) := by
    apply sum_congr rfl
    intro j _
    have hmod := Nat.mod_add_div (f i) q
    have eq : (q ∣ f i % q + f j) ↔ q ∣ f i + f j := by
      have he : f i + f j = (f i%q+f j)+q*(f i/q) := by omega
      rw [he,Nat.dvd_add_iff_left (Nat.dvd_mul_right q _)]
    by_cases hij : i=j
    · subst j
      have hh : ¬ q ∣ f i+f i := by
        intro h
        have h' : p ∣ 2*f i := by simpa only [two_mul] using hq.trans h
        exact (hp.dvd_mul.mp h').elim (fun h2 => by have := Nat.le_of_dvd (by decide : 0<2) h2; omega) hi
      simp [weight,eq,hh]
    · simp [weight,hij,eq]

  have class_lower {q p s t : ℕ} {L : ℝ} (ht : 0 < t) (hL : (s:ℝ)/t < L)
      (h : ∀ r : Fin q, ¬p ∣ r.val → Tendsto (fun n => (countClass n q r : ℝ)/n) atTop (𝓝 L)) :
      ∀ᶠ n : ℕ in atTop, ∀ r : Fin q, ¬p ∣ r.val → s*n ≤ t*countClass n q r := by
    apply eventually_all.mpr
    intro r
    by_cases hr : p ∣ r.val
    · exact Eventually.of_forall (fun _ hno => (hno hr).elim)
    filter_upwards [(h r hr).eventually (lt_mem_nhds hL), eventually_gt_atTop (0:ℕ)] with n hn hn0
    intro _
    have hlt := (div_lt_div_iff₀ (by exact_mod_cast ht : 0 < (t:ℝ)) (by exact_mod_cast hn0 : 0 < (n:ℝ))).mp hn
    have k : s*n < countClass n q r*t := by exact_mod_cast hlt
    simpa [Nat.mul_comm t] using k.le

  /- Prime-number-theorem frequencies in the reduced classes of `p` and `p²` imply
  that any fixed odd prime eventually ceases to be an obstruction. The two ordinary
  PNT-in-arithmetic-progressions inputs are explicit. -/
  have fixed_prime_tail (p : ℕ) (hp : p.Prime) (hp3 : 3≤p)
      (h1 : ∀ r : Fin p, ¬p ∣ r.val → Tendsto (fun n => (countClass n p r : ℝ)/n) atTop (𝓝 (1/(p.totient:ℝ))))
      (h2 : ∀ r : Fin (p^2), ¬p ∣ r.val → Tendsto (fun n => (countClass n (p^2) r : ℝ)/n) atTop (𝓝 (1/((p^2).totient:ℝ)))) :
      ∀ᶠ n : ℕ in atTop, (d n).factorization p ≤ (v n).factorization p := by
    let D := (p+1)*(p-1)
    have hd : 0<D := by dsimp [D]; exact Nat.mul_pos (by omega) (by omega)
    have hpR : (1:ℝ)<p := by exact_mod_cast hp.one_lt
    have hden : (D:ℝ)=(p+1:ℝ)*(p-1) := by simp [D,Nat.cast_sub (by omega : 1≤p)]
    have hlow1 : (p:ℝ)/D < 1/(p.totient:ℝ) := by
      rw [hden,Nat.totient_prime hp,Nat.cast_sub (by omega : 1≤p),Nat.cast_one]
      apply (div_lt_div_iff₀ (by positivity) (by linarith)).mpr; nlinarith
    have hlow2 : (1:ℝ)/D < 1/((p^2).totient:ℝ) := by
      rw [hden,Nat.totient_prime_pow hp (by decide : 0<2)]
      simp only [show 2-1=1 by decide,pow_one,Nat.cast_mul,Nat.cast_sub (by omega : 1≤p),Nat.cast_one]
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr; nlinarith
    have hL1 := class_lower (p:=p) (q:=p) (s:=p) hd hlow1 h1
    have hL2 := class_lower (p:=p) (q:=p^2) (s:=1) hd (by simpa using hlow2) h2
    filter_upwards [hL1,hL2] with n hn1 hn2
    apply sufficient_partner_bound n p (Nat.count Nat.Prime p + 1) hp
    intro i hir hie
    have hi1 := (mem_Icc.mp hir).1
    have hn := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (i-1)
    change Nat.count Nat.Prime (f i) = i-1 at hn
    have hi : ¬ p ∣ f i := by
      intro hv
      have e := (Nat.prime_dvd_prime_iff_eq hp (prime_f i)).mp hv
      rw [←e] at hn; omega
    have mods {q : ℕ} (hq : p ∣ q) : ¬p ∣ f i % q := by
      intro hh
      have h := Nat.dvd_add hh (hq.trans (Nat.dvd_mul_right q (f i/q)))
      rw [Nat.mod_add_div] at h
      exact hi h
    have hq : p ∣ p^2 := dvd_pow_self p (by decide : 2≠0)
    have h1' := hn1 ⟨f i%p,Nat.mod_lt _ hp.pos⟩ (mods (dvd_refl p))
    have h2' := hn2 ⟨f i%(p^2),Nat.mod_lt _ (pow_pos hp.pos _)⟩ (mods hq)
    simp only [one_mul] at h2'
    rw [partners_class hp hp3 (dvd_refl p) hi,partners_class hp hp3 hq hi]
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < p+1 by omega)
    dsimp only at h1' h2'
    dsimp [D] at h1' h2'
    nlinarith [Nat.add_le_add h1' h2']

  exact ⟨two_part, fixed_prime_tail, sufficient⟩

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a203523.main := local_bounds.2.2

end OMA.R_oeis_a203523_R1
