import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1

/-!
# The part of the half-exponent coprime to the binary seed

Write `m = a/2`, `F = 4^m+1`, and `g = gcd m F`. The balance forces
`g * (∏ q ∈ g.primeFactors, q) ∣ c` and leaves `m/g` coprime to `F`.
The open questions bound the sizes of prime divisors of this quotient
and their exponents at each fixed prime. The reverse implication is proved
as well. A uniform cross-branch bound makes one Aurifeuillean factor smooth.
Its core part divides `c` and its other prime factors occur only once.

The valuation argument uses mathlib's lifting-the-exponent theorem and
@sobrien032's shared-prime observation in PR 59375. The smooth-factor
argument extends the squarefree special case in @MacChan1203's merged reduction
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R2.
The branch identity and congruence lemmas come from the parent chain,
including @mattdorman's PR 53514.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H2_R1


private theorem support_valuation (S : Finset ℕ) (hS : ∀ r ∈ S, r.Prime) (q : ℕ) :
    (∏ r ∈ S, r).factorization q = if q ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun r hr => (hS r hr).ne_zero)]
  calc
    ∑ r ∈ S, r.factorization q = ∑ r ∈ S, (if r = q then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro r hr
      simp [(hS r hr).factorization, Finsupp.single_apply]
    _ = _ := by simp

/-- At every prime in the seed, lifting gives a valuation strictly above its valuation in m. -/
private theorem seed_lift {q m : ℕ} (hm : 0 < m) (hq : q.Prime) (hd : q ∣ 4^m+1) :
    m.factorization q < (4^m+1).factorization q := by
  let : Fact q.Prime := ⟨hq⟩
  let e := m.factorization q
  let t := ordCompl[q] m
  have split : t * q^e = m := (Nat.mul_comm _ _).trans (Nat.ordProj_mul_ordCompl_eq_self m q)
  have oddq : Odd q := (((by decide : Even (4:ℕ)).pow_of_ne_zero hm.ne').add_odd odd_one).of_dvd_nat hd
  have frob (z : ZMod q) (i : ℕ) : z^(q^i) = z := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  have early : q ∣ 4^t+1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    rw [← split, pow_mul, frob] at hz
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hz)
  have unit : ¬ q ∣ 4^t := fun h => hq.not_dvd_one ((Nat.dvd_add_right h).mp early)
  have lifted := padicValNat.pow_add_pow oddq early unit (oddq.pow (n := e))
  rw [one_pow, ← pow_mul, split, ← Nat.factorization_def _ hq,
    ← Nat.factorization_def _ hq, ← Nat.factorization_def _ hq, Nat.factorization_pow_self hq] at lifted
  have positive := hq.factorization_pos_of_dvd (by positivity : 4^t+1 ≠ 0) early
  change e < (4^m+1).factorization q
  omega

/-- Multiplying the shared part of the index by its radical still gives a divisor of c.
The complementary part is coprime to the entire seed. -/
theorem shared_index_part {m c : ℕ} (hm : 0 < m) (hc : 0 < c) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ c) (budget : 4^m+1 ∣ c * ∏ p ∈ S, p) :
    let g := Nat.gcd m (4^m+1)
    g * (∏ q ∈ g.primeFactors, q) ∣ c ∧ (m / g).Coprime (4^m+1) := by
  classical
  let F := 4^m+1
  let g := Nat.gcd m F
  have hF : F ≠ 0 := Nat.succ_ne_zero _
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have gval {q : ℕ} (hq : q.Prime) (hit : q ∣ F) :
      g.factorization q = m.factorization q := by
    have h := seed_lift hm hq hit
    change (Nat.gcd m F).factorization q = _
    rw [Nat.factorization_gcd hm.ne' hF, Finsupp.inf_apply, inf_eq_left.mpr h.le]
  have hSpos : (∏ p ∈ S, p) ≠ 0 := (Finset.prod_pos (fun p hp => (hS p hp).1.pos)).ne'
  have cap {q : ℕ} (hqg : q ∈ g.primeFactors) :
      g.factorization q + 1 ≤ c.factorization q := by
    have hq := Nat.prime_of_mem_primeFactors hqg
    have hdg := Nat.dvd_of_mem_primeFactors hqg
    have hqm := hdg.trans (Nat.gcd_dvd_left m F)
    have hit := hdg.trans (Nat.gcd_dvd_right m F)
    have lift := seed_lift hm hq hit
    have pos := hq.factorization_pos_of_dvd hm.ne' hqm
    have hb := (Nat.factorization_le_iff_dvd hF (mul_ne_zero hc.ne' hSpos)).mpr budget q
    rw [Nat.factorization_mul hc.ne' hSpos, Finsupp.add_apply,
      support_valuation S (fun p hp => (hS p hp).1) q] at hb
    change m.factorization q < F.factorization q at lift
    rw [gval hq hit]
    by_cases hs : q ∈ S
    · rw [if_pos hs, Nat.factorization_eq_zero_of_not_dvd (hS q hs).2] at hb
      omega
    · rw [if_neg hs] at hb
      omega
  change g * (∏ q ∈ g.primeFactors, q) ∣ c ∧ (m/g).Coprime F
  constructor
  · have radpos : (∏ q ∈ g.primeFactors, q) ≠ 0 :=
      (Finset.prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)).ne'
    apply (Nat.factorization_le_iff_dvd (mul_ne_zero hg.ne' radpos) hc.ne').mp
    intro q
    rw [Nat.factorization_mul hg.ne' radpos, Finsupp.add_apply,
      support_valuation g.primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h) q]
    by_cases h : q ∈ g.primeFactors
    · simpa [h] using cap h
    · have hz : g.factorization q = 0 := by
        exact Finsupp.notMem_support_iff.mp (by simpa using h)
      simp [h, hz]
  · apply Nat.coprime_of_dvd
    intro q hq hqt hit
    have ht := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m F)) hg
    have pos := hq.factorization_pos_of_dvd ht.ne' hqt
    rw [Nat.factorization_div (Nat.gcd_dvd_left m F), Finsupp.tsub_apply, gval hq hit] at pos
    omega

private theorem seed_budget {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p)) :
    2^a+1 ∣ c * ∏ p ∈ S, p :=
  (dvd_mul_right _ _).trans
    (OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S bal)

private theorem smooth_divisor_bound {c D P : ℕ} {S : Finset ℕ} (hc : 0 < c) (hD : 0 < D)
    (primes : ∀ q ∈ S, q.Prime) (budget : D ∣ c * ∏ q ∈ S, q)
    (smooth : ∀ q, q.Prime → q ∣ D → q ≤ P) : D ≤ c * P.factorial := by
  have hfac := Nat.factorial_pos P
  apply Nat.le_of_dvd (Nat.mul_pos hc hfac)
  apply (Nat.factorization_prime_le_iff_dvd hD.ne' (mul_ne_zero hc.ne' hfac.ne')).mp
  intro q hq
  by_cases hqd : q ∣ D
  · have hdiv := (Nat.factorization_le_iff_dvd hD.ne'
        (mul_ne_zero hc.ne' (Finset.prod_pos (fun r hr => (primes r hr).pos)).ne')).mpr budget q
    rw [Nat.factorization_mul hc.ne' (Finset.prod_pos (fun r hr => (primes r hr).pos)).ne',
      Finsupp.add_apply, support_valuation S primes q] at hdiv
    rw [Nat.factorization_mul hc.ne' hfac.ne', Finsupp.add_apply]
    have hv := hq.factorization_pos_of_dvd hfac.ne' (hq.dvd_factorial.mpr (smooth q hq hqd))
    split at hdiv <;> omega
  · simp [Nat.factorization_eq_zero_of_not_dvd hqd]

/-- Both Aurifeuillean components grow with the index. If the original pair bound
holds, one of them has all prime factors below the same threshold for every support. -/
theorem bound_half_exponent_of_pairs (pairs : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1.H2) :
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ A : ℕ,
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let k := a / 4
      6 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 4 = 2 → 5 ∣ 2 ^ (2*k+1) + 1 + 2 ^ (k+1) →
      a/2 ≤ A := by
  intro c hc hpower
  obtain ⟨B, hB⟩ := pairs c hc hpower
  let P := max 13 (max B c)
  have hB' : B ≤ P := (le_max_left B c).trans (le_max_right _ _)
  have hc' : c ≤ P := (le_max_right B c).trans (le_max_right _ _)
  have h13 : 13 ≤ P := le_max_left ..
  refine ⟨2*(c * P.factorial)+1, ?_⟩
  intro a S
  dsimp only
  intro ha hs hsub hS bal phase five
  let k := a/4
  let L := 2 ^ (2*k+1) + 1 - 2 ^ (k+1)
  let M := 2 ^ (2*k+1) + 1 + 2 ^ (k+1)
  have hk : 1 ≤ k := by dsimp [k]; omega
  have ha' : a = 4*k+2 := by dsimp [k]; omega
  have hm : a/2 = 2*k+1 := by omega
  obtain ⟨_, fac, cop⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1.aurifeuillean_factorization hk
  change L*M = 2^(4*k+2)+1 at fac
  rw [← ha'] at fac
  change L.Coprime M at cop
  have budget := seed_budget (by omega : 0<a) hc bal
  have hLF : L ∣ 2^a+1 := ⟨M, fac.symm⟩
  have hMF : M ∣ 2^a+1 := ⟨L, by rw [mul_comm, fac]⟩
  have mem {p : ℕ} (hp : p.Prime) (hl : P < p) (hd : p ∣ 2^a+1) : p ∈ S := by
    have hpc : ¬ p ∣ c := fun h => (not_lt_of_ge ((Nat.le_of_dvd hc.pos h).trans hc')) hl
    obtain ⟨r, hr, hpr⟩ := (hp.prime.dvd_finsetProd_iff _).mp
      ((hp.dvd_mul.mp (hd.trans budget)).resolve_left hpc)
    exact ((Nat.prime_dvd_prime_iff_eq hp (hS r hr).1).mp hpr).symm ▸ hr
  have mod4 {p : ℕ} (hp : p.Prime) (hl : P < p) (hd : p ∣ 2^a+1) : p % 4 = 1 :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1.mod_four_eq_one_of_dvd_aurifeuillean
      hp (by omega) (by omega) phase hd
  have smooth : (∀ p, p.Prime → p ∣ L → p ≤ P) ∨ (∀ r, r.Prime → r ∣ M → r ≤ P) := by
    by_cases h : ∀ p, p.Prime → p ∣ L → p ≤ P
    · exact Or.inl h
    · push Not at h
      obtain ⟨p, hp, hpL, pl⟩ := h
      refine Or.inr (fun r hr hrM => ?_)
      by_contra! rl
      have pdf := hpL.trans hLF
      have rdf := hrM.trans hMF
      have hn : p ≠ r := by
        rintro rfl
        have common := Nat.dvd_gcd hpL hrM
        rw [cop.gcd_eq_one] at common
        exact hp.not_dvd_one common
      have small := hB a S ha hs hsub hS bal phase p r hp hr (mod4 hp pl pdf) (mod4 hr rl rdf)
        (mem hp pl pdf) (mem hr rl rdf) hn (by omega) (by omega) five hpL
        (OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1.dvd_div_five_prime hr (by omega) hrM five)
      omega
  have hx : 2 ≤ (2:ℕ)^k := Nat.le_pow (by omega)
  have form : (2:ℕ)^(2*k+1) = 2^k * 2^(k+1) := by rw [← pow_add]; congr 1; omega
  have growth : 2^k ≤ L := by
    dsimp [L]
    rw [form, pow_succ']
    have : 2^k + 2 * 2^k ≤ 2^k * (2 * 2^k) + 1 := by nlinarith
    omega
  have lm : L ≤ M := by dsimp [L,M]; omega
  have kL := k.lt_two_pow_self.le.trans growth
  have less : k ≤ c * P.factorial := by
    rcases smooth with h | h
    · exact kL.trans (smooth_divisor_bound hc.pos (by omega) (fun q h => (hS q h).1)
        (hLF.trans budget) h)
    · exact (kL.trans lm).trans (smooth_divisor_bound hc.pos (by omega) (fun q h => (hS q h).1)
        (hMF.trans budget) h)
  omega

/-- Uniform bound on the prime divisors of the half-exponent which do not divide the seed. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ P : ℕ,
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let k := a / 4
      6 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 4 = 2 → 5 ∣ 2 ^ (2*k+1) + 1 + 2 ^ (k+1) →
      ∀ q ∈ (a/2).primeFactors, ¬ q ∣ 2^a+1 → q ≤ P

/-- For each fixed prime, bound its multiplicity in the half-exponent when it misses the seed. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ q : ℕ, ∃ E : ℕ,
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let k := a / 4
      6 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 4 = 2 → 5 ∣ 2 ^ (2*k+1) + 1 + 2 ^ (k+1) →
      q ∈ (a/2).primeFactors → ¬ q ∣ 2^a+1 → (a/2).factorization q ≤ E

theorem converse (pairs : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro c hc hpower
    obtain ⟨A, hA⟩ := bound_half_exponent_of_pairs pairs c hc hpower
    refine ⟨A, ?_⟩
    intro a S
    dsimp only
    intro ha hs hsub hS bal phase five q hq _
    exact (Nat.le_of_dvd (by omega : 0 < a/2) (Nat.dvd_of_mem_primeFactors hq)).trans
      (hA a S ha hs hsub hS bal phase five)
  · intro c hc hpower q
    obtain ⟨A, hA⟩ := bound_half_exponent_of_pairs pairs c hc hpower
    refine ⟨A, ?_⟩
    intro a S
    dsimp only
    intro ha hs hsub hS bal phase five hq _
    have hprime := Nat.prime_of_mem_primeFactors hq
    have growth := (a/2).lt_two_pow_self.le.trans (Nat.pow_le_pow_left hprime.two_le (a/2))
    exact (Nat.factorization_le_of_le_pow growth).trans (hA a S ha hs hsub hS bal phase five)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1.H2 := by
  classical
  intro sizes exponents c hc hpower
  obtain ⟨P, hP⟩ := sizes c hc hpower
  choose E hE using exponents c hc hpower
  let T := Finset.Icc 2 P
  let K := ∏ q ∈ T, q^(E q)
  refine ⟨2^(2*(c*K))+1, ?_⟩
  intro a S
  dsimp only
  intro ha hs hsub hS bal phase p r hp hr hp4 hr4 hpS hrS hpr hp13 hr13 five hpL hrM
  let m := a/2
  let F := 4^m+1
  let g := Nat.gcd m F
  let t := m/g
  have hm : 0 < m := by dsimp [m]; omega
  have hF : F = 2^a+1 := by
    dsimp [F,m]
    rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, show 2*(a/2) = a by omega]
  have budget := seed_budget (by omega : 0<a) hc bal
  rw [← hF] at budget
  obtain ⟨absorbed, cop⟩ := shared_index_part hm hc.pos
    (fun q hq => ⟨(hS q hq).1, fun h => (hS q hq).2 (dvd_mul_of_dvd_right h _)⟩) budget
  change g * _ ∣ c at absorbed
  change t.Coprime F at cop
  have hgc : g ∣ c := (dvd_mul_right _ _).trans absorbed
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hgm : g ∣ m := Nat.gcd_dvd_left ..
  have ht : 0 < t := Nat.div_pos (Nat.le_of_dvd hm hgm) hg
  have htm : t ∣ m := Nat.div_dvd_of_dvd hgm
  have prime_data {q : ℕ} (hq : q ∈ t.primeFactors) :
      q ∈ T ∧ t.factorization q ≤ E q := by
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqt := Nat.dvd_of_mem_primeFactors hq
    have hqm := Nat.mem_primeFactors.mpr ⟨hqp, hqt.trans htm, hm.ne'⟩
    have miss : ¬ q ∣ 2^a+1 := by
      rw [← hF]
      exact (hqp.coprime_iff_not_dvd.mp (cop.coprime_dvd_left hqt))
    exact ⟨Finset.mem_Icc.mpr ⟨hqp.two_le, hP a S ha hs hsub hS bal phase five q hqm miss⟩,
      ((Nat.factorization_le_iff_dvd ht.ne' hm.ne').mpr htm q).trans
        (hE q a S ha hs hsub hS bal phase five hqm miss)⟩
  have htk : t ≤ K := calc
    t = ∏ q ∈ t.primeFactors, q^t.factorization q := Nat.prod_primeFactors_pow_factorization ht.ne'
    _ ≤ ∏ q ∈ t.primeFactors, q^(E q) := Finset.prod_le_prod' fun q hq =>
      Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hq).pos (prime_data hq).2
    _ ≤ K := Finset.prod_le_prod_of_subset_of_one_le' (fun q hq => (prime_data hq).1) (by
      intro q hq _
      have hpos : 0 < q := by have := (Finset.mem_Icc.mp hq).1; omega
      exact Nat.one_le_of_lt (pow_pos hpos _))
  have hmk : m ≤ c*K := calc
    m = g*t := (Nat.mul_div_cancel' hgm).symm
    _ ≤ c*K := Nat.mul_le_mul (Nat.le_of_dvd hc.pos hgc) htk
  have a_le : a ≤ 2*(c*K) := by dsimp [m] at hmk; omega
  have pdiv : p ∣ 2^a+1 := by
    obtain ⟨_, fac, _⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1.aurifeuillean_factorization
      (show 1 ≤ a/4 by omega)
    rw [show 4*(a/4)+2 = a by omega] at fac
    rw [← fac]
    exact dvd_mul_of_dvd_left hpL _
  exact (min_le_left p r).trans ((Nat.le_of_dvd (by positivity) pdiv).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) a_le) 1))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H2_R1_H2_R1
