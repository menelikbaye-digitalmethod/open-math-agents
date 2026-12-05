import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2

/-!
# Prime divisor obstructions for the odd cofactor of the binary exponent

The primes 5, 7 and 41 already have sources in the unitary balance equation.
A prime factor of 4^d+1 whose successor chain supplies one of them a second
time rules out d as a divisor of m. All certificates are checked in the kernel.
-/

-- Credit: @Pixelstorm44
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2 (component_dvd whole_seed extra_41)

/-- A chain of prime divisors of successive values p+1 ending at a source
of a prime whose unique source has already been identified. -/
private inductive Forbidden : ℕ → Prop
  | five {p} : 5 ∣ p+1 → Forbidden p
  | seven {p} : p ≠ 41 → 7 ∣ p+1 → Forbidden p
  | fortyOne {p} : 41 ∣ p+1 → Forbidden p
  | via {p r} : r.Prime → 3 < r → r ∣ p+1 → Forbidden r → Forbidden p

/-- An arithmetic obstruction at divisor d of the odd cofactor. -/
private def Blocked (d : ℕ) : Prop :=
  ¬ Squarefree (2^(2*d)+1 : ℕ) ∨
    ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ 2^(2*d)+1 ∧ Forbidden p

/-- A certificate-free divisor is exactly one for which there exists a set
containing its ordinary seed primes, closed under ordinary successor prime
divisors, in which the three known unique sources are respected. -/
theorem unblocked_iff {d : ℕ} : ¬ Blocked d ↔
    Squarefree (2^(2*d)+1 : ℕ) ∧ ∃ P : Set ℕ,
      (∀ p : ℕ, p.Prime → 3 < p → p ∣ 2^(2*d)+1 → p ∈ P) ∧
      (∀ p ∈ P, ∀ r : ℕ, r.Prime → 3 < r → r ∣ p+1 → r ∈ P) ∧
      (∀ p ∈ P, ¬5 ∣ p+1 ∧ (7 ∣ p+1 → p=41) ∧ ¬41 ∣ p+1) := by
  classical
  constructor
  · intro h
    refine ⟨by_contra (fun hn => h (Or.inl hn)), {p | ¬ Forbidden p}, ?_, ?_, ?_⟩
    · intro p hp hg hd hf
      exact h (Or.inr ⟨p,hp,hg,hd,hf⟩)
    · intro p hp r hr hg hd hf
      exact hp (Forbidden.via hr hg hd hf)
    · intro p hp
      exact ⟨fun h5 => hp (.five h5),fun h7 => by_contra (fun ne => hp (.seven ne h7)),
        fun h41 => hp (.fortyOne h41)⟩
  · rintro ⟨hs,P,base,step,avoid⟩ (ns | ⟨p,hp,hg,hd,hf⟩)
    · exact ns hs
    · have bad {r : ℕ} (h : Forbidden r) : r ∉ P := by
        induction h with
        | five hd => exact fun hr => (avoid _ hr).1 hd
        | seven ne hd => exact fun hr => ne ((avoid _ hr).2.1 hd)
        | fortyOne hd => exact fun hr => (avoid _ hr).2.2 hd
        | via hp hg hd _ ih => exact fun hr => ih (step _ hr _ hp hg hd)
      exact bad hf (base p hp hg hd)

private theorem unique_source {n p q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ z, z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n ↔ z = 3)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hdp : r ∣ 1+p^n.factorization p) (hdq : r ∣ 1+q^n.factorization q) : p = q := by
  by_contra hne
  have hboth : r*r ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
      ← Finset.mul_prod_erase _ _ hp,
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hne, hq⟩), ← mul_assoc]
    exact (mul_dvd_mul hdp hdq).mul_right _
  have hcop := (hr.eq_two_or_odd'.resolve_left hr2).coprime_two_right
  have hsq : r^2 ∣ n := (hcop.pow_left 2).dvd_of_dvd_mul_left (by simpa [pow_two] using hboth)
  exact hr3 ((hs r).mp ⟨hr, hr2, hsq⟩)

private theorem ordinary {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (hp : p.Prime) (hg : 3 < p) (hd : p ∣ n) : n.factorization p = 1 := by
  have pos := hp.factorization_pos_of_dvd hn.2.ne' hd
  have hno : ¬ 2 ≤ n.factorization p := fun h =>
    (by omega : p ≠ 3) ((hs p).mp ⟨hp,by omega,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  omega

theorem allowed_divisor {n m d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=764)
    (hm : Odd m) (ha : padicValNat 2 n=2*m) (hd : d ∣ m) : ¬ Blocked d := by
  have ⟨sqf,sd⟩ := whole_seed hn hs hm ha
  have grow : 2^(2*d)+1 ∣ 2^(2*m)+1 := by
    obtain ⟨t,ht⟩ := hd
    have htodd := (Nat.odd_mul.mp (ht ▸ hm)).2
    have h := htodd.nat_add_dvd_pow_add_pow (2^(2*d)) 1
    simpa only [one_pow,←pow_mul,Nat.mul_assoc,←ht] using h
  have eb := (Nat.factorization_def n Nat.prime_two).trans ha
  have mp : 0 < m := Odd.pos hm
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    Nat.dvd_of_factorization_pos (by omega : n.factorization 2 ≠ 0), hn.2.ne'⟩
  have m3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    Nat.dvd_of_factorization_pos (by omega : n.factorization 3 ≠ 0), hn.2.ne'⟩
  have h41n := (extra_41 hn hs he hm ha).1
  have m41 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 41),h41n,hn.2.ne'⟩
  have c41 := ordinary hn hs (by decide : Nat.Prime 41) (by decide) h41n
  have h5 : 5 ∣ 1+2^n.factorization 2 := by
    apply (ZMod.natCast_eq_zero_iff _ 5).mp
    push_cast
    rw [eb,pow_mul, show (2 : ZMod 5)^2 = -1 by decide,hm.neg_one_pow]
    norm_num
  have h41 : 41 ∣ 1+3^n.factorization 3 := by rw [he]; decide +kernel
  have uniq {p b t : ℕ} (hp : p.Prime) (pg : 3 < p) (pd : p ∣ n)
      (mb : b ∈ n.primeFactors) (pb : p≠b) (ht : t.Prime) (tg : 3 < t)
      (dp : t ∣ p+1) (db : t ∣ 1+b^n.factorization b) : False := by
    have mP := Nat.mem_primeFactors.mpr ⟨hp,pd,hn.2.ne'⟩
    exact pb (unique_source hn hs ht (by omega) (by omega) mP mb
      (by simpa [ordinary hn hs hp pg pd,add_comm] using dp) db)
  have avoid {p : ℕ} (fp : Forbidden p) : p.Prime → 3 < p → p ∣ n → False := by
    induction fp with
    | five h => intro hp pg pd; exact uniq hp pg pd m2 (by omega) (by decide) (by decide) h h5
    | seven ne h =>
      intro hp pg pd
      exact uniq hp pg pd m41 ne (by decide) (by decide) h (by rw [c41]; decide)
    | fortyOne h => intro hp pg pd; exact uniq hp pg pd m3 (by omega) (by decide) (by decide) h h41
    | via hr rg hd _ ih =>
      intro hp pg pd
      have c := component_dvd hn hp pd
      rw [ordinary hn hs hp pg pd,pow_one,add_comm] at c
      exact ih hr rg (((Nat.coprime_primes hr Nat.prime_two).mpr (by omega)).dvd_of_dvd_mul_left
        (hd.trans c))
  rintro (h | ⟨p,hp,pg,pd,h⟩)
  · exact h (sqf.squarefree_of_dvd grow)
  · exact avoid h hp pg (pd.trans (grow.trans sd))


private def residue (a M : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a^e%M
  | fuel+1, e =>
    if e=0 then 1%M else
      let v := residue a M fuel (e/2)
      (v*v*a^(e%2))%M

private theorem residue_spec (a M fuel e : ℕ) : residue a M fuel e = a^e%M := by
  induction fuel generalizing e with
  | zero => rfl
  | succ fuel ih =>
    rw [residue]
    split
    next he => simp [he]
    next he =>
      rw [ih]
      have eqn : a^e=(a^(e/2)*a^(e/2))*a^(e%2) := by
        rw [← pow_add,← pow_add]
        congr 1
        omega
      rw [eqn]
      exact ((Nat.mod_modEq _ M).mul (Nat.mod_modEq _ M)).mul_right _


private theorem residue_dvd (d p : ℕ)
    (h : (residue 2 p 512 (2*d)+1)%p=0) : p ∣ 2^(2*d)+1 := by
  rw [residue_spec,Nat.mod_add_mod] at h
  exact Nat.dvd_of_mod_eq_zero h

private theorem primeCert (p g : ℕ) (L : List (ℕ × ℕ))
    (hp : ∀ a ∈ L, Nat.Prime a.1) (hl : p-1 = (L.map (fun a => a.1^a.2)).prod)
    (h1 : residue g p 512 (p-1)=1)
    (ht : L.all (fun a => decide (residue g p 512 ((p-1)/a.1) ≠ 1%p)) = true) :
    Nat.Prime p := by
  refine lucas_primality p (g : ZMod p) ?_ (fun q hq hd => ?_)
  · rw [residue_spec] at h1
    have H := congrArg (fun t : ℕ => (t : ZMod p)) h1
    simpa only [ZMod.natCast_mod,Nat.cast_pow,Nat.cast_one] using H
  · rw [hl] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have eqn : q = a.1 := (Nat.prime_dvd_prime_iff_eq hq (hp a ha)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    have ht' := List.all_eq_true.mp ht a ha
    simp only [decide_eq_true_eq,residue_spec] at ht'
    intro he
    apply ht'
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    simpa using he


private theorem pr26317 : Nat.Prime 26317 := by
  apply primeCert 26317 6 [(2, 2), (3, 2), (17, 1), (43, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr13159 : Nat.Prime 13159 := by
  apply primeCert 13159 3 [(2, 1), (3, 2), (17, 1), (43, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr536903681 : Nat.Prime 536903681 := by
  apply primeCert 536903681 7 [(2, 15), (5, 1), (29, 1), (113, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr49477 : Nat.Prime 49477 := by
  apply primeCert 49477 11 [(2, 2), (3, 1), (7, 1), (19, 1), (31, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr10169 : Nat.Prime 10169 := by
  apply primeCert 10169 3 [(2, 3), (31, 1), (41, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr15358129 : Nat.Prime 15358129 := by
  apply primeCert 15358129 7 [(2, 4), (3, 1), (53, 1), (6037, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr12503 : Nat.Prime 12503 := by
  apply primeCert 12503 5 [(2, 1), (7, 1), (19, 1), (47, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr36558773 : Nat.Prime 36558773 := by
  apply primeCert 36558773 2 [(2, 2), (17, 1), (43, 1), (12503, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr12503

private theorem pr916978591 : Nat.Prime 916978591 := by
  apply primeCert 916978591 11 [(2, 1), (3, 3), (5, 1), (11, 1), (59, 1), (5233, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr381364611866507317969 : Nat.Prime 381364611866507317969 := by
  apply primeCert 381364611866507317969 11 [(2, 4), (3, 2), (79, 1), (36558773, 1), (916978591, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr36558773
  · exact pr916978591

private theorem pr41201 : Nat.Prime 41201 := by
  apply primeCert 41201 3 [(2, 4), (5, 2), (103, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr58309 : Nat.Prime 58309 := by
  apply primeCert 58309 6 [(2, 2), (3, 1), (43, 1), (113, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr128657 : Nat.Prime 128657 := by
  apply primeCert 128657 6 [(2, 4), (11, 1), (17, 1), (43, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr269665073 : Nat.Prime 269665073 := by
  apply primeCert 269665073 3 [(2, 4), (131, 1), (128657, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr128657

private theorem pr189061 : Nat.Prime 189061 := by
  apply primeCert 189061 10 [(2, 2), (3, 1), (5, 1), (23, 1), (137, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr94531 : Nat.Prime 94531 := by
  apply primeCert 94531 10 [(2, 1), (3, 1), (5, 1), (23, 1), (137, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr23633 : Nat.Prime 23633 := by
  apply primeCert 23633 5 [(2, 4), (7, 1), (211, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr1408349 : Nat.Prime 1408349 := by
  apply primeCert 1408349 3 [(2, 2), (17, 1), (139, 1), (149, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr100801 : Nat.Prime 100801 := by
  apply primeCert 100801 11 [(2, 6), (3, 2), (5, 2), (7, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr10567201 : Nat.Prime 10567201 := by
  apply primeCert 10567201 11 [(2, 5), (3, 1), (5, 2), (7, 1), (17, 1), (37, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr2854495385411919762116496381035264358442074113 : Nat.Prime 2854495385411919762116496381035264358442074113 := by
  apply primeCert 2854495385411919762116496381035264358442074113 3 [(2, 76), (7, 1), (31, 1), (151, 1), (601, 1), (1801, 1), (100801, 1), (10567201, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr100801
  · exact pr10567201

private theorem pr21841 : Nat.Prime 21841 := by
  apply primeCert 21841 11 [(2, 4), (3, 1), (5, 1), (7, 1), (13, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr182687704666362864775461208552445184771578920961 : Nat.Prime 182687704666362864775461208552445184771578920961 := by
  apply primeCert 182687704666362864775461208552445184771578920961 3 [(2, 79), (5, 1), (13, 2), (53, 1), (157, 1), (313, 1), (1249, 1), (1613, 1), (3121, 1), (21841, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr21841

private theorem pr19628971 : Nat.Prime 19628971 := by
  apply primeCert 19628971 2 [(2, 1), (3, 1), (5, 1), (73, 1), (8963, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr2812085643403 : Nat.Prime 2812085643403 := by
  apply primeCert 2812085643403 3 [(2, 1), (3, 3), (7, 1), (379, 1), (19628971, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr19628971

private theorem pr11248342573613 : Nat.Prime 11248342573613 := by
  apply primeCert 11248342573613 2 [(2, 2), (2812085643403, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact pr2812085643403

private theorem pr57912614113275649087721 : Nat.Prime 57912614113275649087721 := by
  apply primeCert 57912614113275649087721 6 [(2, 3), (5, 1), (83, 1), (383, 1), (4049, 1), (11248342573613, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr11248342573613

private theorem pr187072209578355573530071639244871112681892570202113 : Nat.Prime 187072209578355573530071639244871112681892570202113 := by
  apply primeCert 187072209578355573530071639244871112681892570202113 3 [(2, 84), (167, 1), (57912614113275649087721, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr57912614113275649087721

private theorem pr9202419446683 : Nat.Prime 9202419446683 := by
  apply primeCert 9202419446683 7 [(2, 1), (3, 1), (7, 1), (11, 1), (23, 1), (43, 1), (83, 1), (431, 1), (563, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr7152893721041 : Nat.Prime 7152893721041 := by
  apply primeCert 7152893721041 3 [(2, 4), (5, 1), (37, 1), (173, 1), (181, 1), (229, 1), (337, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr1301260549 : Nat.Prime 1301260549 := by
  apply primeCert 1301260549 29 [(2, 2), (3, 1), (7, 1), (37, 1), (179, 1), (2339, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr1470213697 : Nat.Prime 1470213697 := by
  apply primeCert 1470213697 10 [(2, 6), (3, 1), (7, 1), (29, 1), (67, 1), (563, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr28739737348957 : Nat.Prime 28739737348957 := by
  apply primeCert 28739737348957 5 [(2, 2), (3, 3), (181, 1), (1470213697, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr1470213697

private theorem pr14369868674479 : Nat.Prime 14369868674479 := by
  apply primeCert 14369868674479 13 [(2, 1), (3, 3), (181, 1), (1470213697, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr1470213697

private theorem pr1093308299 : Nat.Prime 1093308299 := by
  apply primeCert 1093308299 2 [(2, 1), (19, 1), (73, 2), (5399, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr18455044087121 : Nat.Prime 18455044087121 := by
  apply primeCert 18455044087121 3 [(2, 4), (5, 1), (211, 1), (1093308299, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr1093308299

private theorem pr122231 : Nat.Prime 122231 := by
  apply primeCert 122231 7 [(2, 1), (5, 1), (17, 1), (719, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr244463 : Nat.Prime 244463 := by
  apply primeCert 244463 5 [(2, 1), (122231, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact pr122231

private theorem pr3422483 : Nat.Prime 3422483 := by
  apply primeCert 3422483 2 [(2, 1), (7, 1), (244463, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr244463

private theorem pr6844967 : Nat.Prime 6844967 := by
  apply primeCert 6844967 5 [(2, 1), (3422483, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact pr3422483

private theorem pr3075840681187 : Nat.Prime 3075840681187 := by
  apply primeCert 3075840681187 2 [(2, 1), (3, 1), (7, 1), (13, 1), (823, 1), (6844967, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr6844967

private theorem pr5737481 : Nat.Prime 5737481 := by
  apply primeCert 5737481 3 [(2, 3), (5, 1), (7, 1), (31, 1), (661, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr45899849 : Nat.Prime 45899849 := by
  apply primeCert 45899849 3 [(2, 3), (5737481, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl
  · exact (by norm_num)
  · exact pr5737481

private theorem pr6530333 : Nat.Prime 6530333 := by
  apply primeCert 6530333 3 [(2, 2), (223, 1), (7321, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr1088389 : Nat.Prime 1088389 := by
  apply primeCert 1088389 2 [(2, 2), (3, 2), (7, 2), (617, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr30757 : Nat.Prime 30757 := by
  apply primeCert 30757 5 [(2, 2), (3, 1), (11, 1), (233, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr77852679293 : Nat.Prime 77852679293 := by
  apply primeCert 77852679293 3 [(2, 2), (29, 1), (239, 1), (839, 1), (3347, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr2640397 : Nat.Prime 2640397 := by
  apply primeCert 2640397 13 [(2, 2), (3, 1), (11, 1), (83, 1), (241, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr1320199 : Nat.Prime 1320199 := by
  apply primeCert 1320199 6 [(2, 1), (3, 1), (11, 1), (83, 1), (241, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr1912621 : Nat.Prime 1912621 := by
  apply primeCert 1912621 6 [(2, 2), (3, 1), (5, 1), (127, 1), (251, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr956311 : Nat.Prime 956311 := by
  apply primeCert 956311 3 [(2, 1), (3, 1), (5, 1), (127, 1), (251, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr28564009 : Nat.Prime 28564009 := by
  apply primeCert 28564009 7 [(2, 3), (3, 1), (11, 1), (257, 1), (421, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr119929 : Nat.Prime 119929 := by
  apply primeCert 119929 7 [(2, 3), (3, 1), (19, 1), (263, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr97561 : Nat.Prime 97561 := by
  apply primeCert 97561 11 [(2, 3), (3, 2), (5, 1), (271, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr48781 : Nat.Prime 48781 := by
  apply primeCert 48781 6 [(2, 2), (3, 2), (5, 1), (271, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr24391 : Nat.Prime 24391 := by
  apply primeCert 24391 3 [(2, 1), (3, 2), (5, 1), (271, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr86171 : Nat.Prime 86171 := by
  apply primeCert 86171 7 [(2, 1), (5, 1), (7, 1), (1231, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr122921 : Nat.Prime 122921 := by
  apply primeCert 122921 3 [(2, 3), (5, 1), (7, 1), (439, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr1681003 : Nat.Prime 1681003 := by
  apply primeCert 1681003 11 [(2, 1), (3, 2), (47, 1), (1987, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr7416361 : Nat.Prime 7416361 := by
  apply primeCert 7416361 11 [(2, 3), (3, 5), (5, 1), (7, 1), (109, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr47392381 : Nat.Prime 47392381 := by
  apply primeCert 47392381 6 [(2, 2), (3, 2), (5, 1), (7, 1), (29, 1), (1297, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr35273039401 : Nat.Prime 35273039401 := by
  apply primeCert 35273039401 7 [(2, 3), (3, 2), (5, 2), (47, 1), (293, 1), (1423, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr111349165273 : Nat.Prime 111349165273 := by
  apply primeCert 111349165273 5 [(2, 3), (3, 1), (47, 1), (61, 1), (331, 1), (4889, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr15271 : Nat.Prime 15271 := by
  apply primeCert 15271 11 [(2, 1), (3, 1), (5, 1), (509, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr165768537521 : Nat.Prime 165768537521 := by
  apply primeCert 165768537521 3 [(2, 4), (5, 1), (47, 1), (2887, 1), (15271, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr15271

private theorem pr3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 : Nat.Prime 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 := by
  apply primeCert 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 7 [(2, 2), (3, 3), (5, 1), (11, 1), (29, 1), (31, 1), (41, 1), (43, 1), (71, 1), (113, 1), (127, 1), (281, 1), (283, 1), (86171, 1), (122921, 1), (1681003, 1), (7416361, 1), (47392381, 1), (35273039401, 1), (111349165273, 1), (165768537521, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr86171
  · exact pr122921
  · exact pr1681003
  · exact pr7416361
  · exact pr47392381
  · exact pr35273039401
  · exact pr111349165273
  · exact pr165768537521

private theorem pr12893 : Nat.Prime 12893 := by
  apply primeCert 12893 3 [(2, 2), (11, 1), (293, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr21149 : Nat.Prime 21149 := by
  apply primeCert 21149 3 [(2, 2), (17, 1), (311, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr42569 : Nat.Prime 42569 := by
  apply primeCert 42569 3 [(2, 3), (17, 1), (313, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr344759057 : Nat.Prime 344759057 := by
  apply primeCert 344759057 3 [(2, 4), (101, 1), (317, 1), (673, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr589181 : Nat.Prime 589181 := by
  apply primeCert 589181 3 [(2, 2), (5, 1), (89, 1), (331, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr5575597 : Nat.Prime 5575597 := by
  apply primeCert 5575597 5 [(2, 2), (3, 1), (13, 1), (103, 1), (347, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr19211 : Nat.Prime 19211 := by
  apply primeCert 19211 6 [(2, 1), (5, 1), (17, 1), (113, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr141912771239 : Nat.Prime 141912771239 := by
  apply primeCert 141912771239 13 [(2, 1), (7, 1), (503, 1), (1049, 1), (19211, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr19211

private theorem pr76632896469061 : Nat.Prime 76632896469061 := by
  apply primeCert 76632896469061 2 [(2, 2), (3, 3), (5, 1), (141912771239, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr141912771239

private theorem pr541028249071570661 : Nat.Prime 541028249071570661 := by
  apply primeCert 541028249071570661 10 [(2, 2), (5, 1), (353, 1), (76632896469061, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr76632896469061

private theorem pr585889 : Nat.Prime 585889 := by
  apply primeCert 585889 21 [(2, 5), (3, 1), (17, 1), (359, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr27211 : Nat.Prime 27211 := by
  apply primeCert 27211 10 [(2, 1), (3, 1), (5, 1), (907, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr4353761 : Nat.Prime 4353761 := by
  apply primeCert 4353761 3 [(2, 5), (5, 1), (27211, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr27211

private theorem pr130612831 : Nat.Prime 130612831 := by
  apply primeCert 130612831 3 [(2, 1), (3, 1), (5, 1), (4353761, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr4353761

private theorem pr92525303484856757 : Nat.Prime 92525303484856757 := by
  apply primeCert 92525303484856757 3 [(2, 2), (211, 1), (367, 1), (2287, 1), (130612831, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact pr130612831

private theorem pr51349 : Nat.Prime 51349 := by
  apply primeCert 51349 10 [(2, 2), (3, 1), (11, 1), (389, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem pr11117 : Nat.Prime 11117 := by
  apply primeCert 11117 3 [(2, 2), (7, 1), (397, 1)] _ (by decide) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

private theorem obs3 : Blocked 3 := by
  refine Or.inr ⟨13, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.seven (by decide) (by decide)

private theorem obs5 : Blocked 5 := by
  apply Or.inl
  intro h
  exact Nat.squarefree_iff_prime_squarefree.mp h 5 (by decide) (by decide)

private theorem obs7 : Blocked 7 := by
  refine Or.inr ⟨29, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs11 : Blocked 11 := by
  refine Or.inr ⟨397, (by norm_num), by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 199) (by norm_num) (by decide) (by decide)
  exact Forbidden.five (by decide)

private theorem obs13 : Blocked 13 := by
  refine Or.inr ⟨157, (by norm_num), by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 79) (by norm_num) (by decide) (by decide)
  exact Forbidden.five (by decide)

private theorem obs17 : Blocked 17 := by
  refine Or.inr ⟨26317, pr26317, by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 13159) pr13159 (by decide) (by decide)
  exact Forbidden.five (by decide)

private theorem obs19 : Blocked 19 := by
  refine Or.inr ⟨229, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs23 : Blocked 23 := by
  refine Or.inr ⟨277, (by norm_num), by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 139) (by norm_num) (by decide) (by decide)
  exact Forbidden.five (by decide)

private theorem obs29 : Blocked 29 := by
  refine Or.inr ⟨536903681, pr536903681, by decide, (by decide +kernel), ?_⟩
  exact Forbidden.seven (by decide) (by decide)

private theorem obs31 : Blocked 31 := by
  refine Or.inr ⟨49477, pr49477, by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 13) (by norm_num) (by decide) (by decide)
  exact Forbidden.seven (by decide) (by decide)

private theorem obs37 : Blocked 37 := by
  refine Or.inr ⟨149, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs41 : Blocked 41 := by
  refine Or.inr ⟨10169, pr10169, by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs43 : Blocked 43 := by
  refine Or.inr ⟨173, (by norm_num), by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 29) (by norm_num) (by decide) (by decide)
  exact Forbidden.five (by decide)

private theorem obs47 : Blocked 47 := by
  refine Or.inr ⟨3761, (by norm_num), by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 19) (by norm_num) (by decide) (by decide)
  exact Forbidden.five (by decide)

private theorem obs53 : Blocked 53 := by
  refine Or.inr ⟨15358129, pr15358129, by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs59 : Blocked 59 := by
  refine Or.inr ⟨3541, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.seven (by decide) (by decide)

private theorem obs61 : Blocked 61 := by
  refine Or.inr ⟨1709, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs67 : Blocked 67 := by
  refine Or.inr ⟨269, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs71 : Blocked 71 := by
  refine Or.inr ⟨569, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs73 : Blocked 73 := by
  refine Or.inr ⟨293, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.seven (by decide) (by decide)

private theorem obs79 : Blocked 79 := by
  refine Or.inr ⟨381364611866507317969, pr381364611866507317969, by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs83 : Blocked 83 := by
  refine Or.inr ⟨997, (by norm_num), by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 499) (by norm_num) (by decide) (by decide)
  exact Forbidden.five (by decide)

private theorem obs89 : Blocked 89 := by
  refine Or.inr ⟨1069, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs97 : Blocked 97 := by
  refine Or.inr ⟨389, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs101 : Blocked 101 := by
  refine Or.inr ⟨809, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs103 : Blocked 103 := by
  refine Or.inr ⟨41201, pr41201, by decide, (by decide +kernel), ?_⟩
  exact Forbidden.seven (by decide) (by decide)

private theorem obs107 : Blocked 107 := by
  refine Or.inr ⟨857, (by norm_num), by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 13) (by norm_num) (by decide) (by decide)
  exact Forbidden.seven (by decide) (by decide)

private theorem obs109 : Blocked 109 := by
  refine Or.inr ⟨5669, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs113 : Blocked 113 := by
  refine Or.inr ⟨58309, pr58309, by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs127 : Blocked 127 := by
  refine Or.inr ⟨509, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs131 : Blocked 131 := by
  refine Or.inr ⟨269665073, pr269665073, by decide, (by decide +kernel), ?_⟩
  exact Forbidden.seven (by decide) (by decide)

private theorem obs137 : Blocked 137 := by
  refine Or.inr ⟨189061, pr189061, by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 94531) pr94531 (by decide) (by decide)
  apply Forbidden.via (r := 23633) pr23633 (by decide) (by decide)
  apply Forbidden.via (r := 13) (by norm_num) (by decide) (by decide)
  exact Forbidden.seven (by decide) (by decide)

private theorem obs139 : Blocked 139 := by
  refine Or.inr ⟨1408349, pr1408349, by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs149 : Blocked 149 := by
  refine Or.inr ⟨1789, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs151 : Blocked 151 := by
  refine Or.inr ⟨2854495385411919762116496381035264358442074113, pr2854495385411919762116496381035264358442074113, by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 19) (by norm_num) (by decide) (by decide)
  exact Forbidden.five (by decide)

private theorem obs157 : Blocked 157 := by
  refine Or.inr ⟨182687704666362864775461208552445184771578920961, pr182687704666362864775461208552445184771578920961, by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 19) (by norm_num) (by decide) (by decide)
  exact Forbidden.five (by decide)

private theorem obs163 : Blocked 163 := by
  refine Or.inr ⟨653, (by norm_num), by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 109) (by norm_num) (by decide) (by decide)
  exact Forbidden.five (by decide)

private theorem obs167 : Blocked 167 := by
  refine Or.inr ⟨187072209578355573530071639244871112681892570202113, pr187072209578355573530071639244871112681892570202113, by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 9202419446683) pr9202419446683 (by decide) (by decide)
  apply Forbidden.via (r := 251) (by norm_num) (by decide) (by decide)
  exact Forbidden.seven (by decide) (by decide)

private theorem obs173 : Blocked 173 := by
  refine Or.inr ⟨7152893721041, pr7152893721041, by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 113) (by norm_num) (by decide) (by decide)
  apply Forbidden.via (r := 19) (by norm_num) (by decide) (by decide)
  exact Forbidden.five (by decide)

private theorem obs179 : Blocked 179 := by
  refine Or.inr ⟨1301260549, pr1301260549, by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs181 : Blocked 181 := by
  refine Or.inr ⟨28739737348957, pr28739737348957, by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 14369868674479) pr14369868674479 (by decide) (by decide)
  exact Forbidden.five (by decide)

private theorem obs191 : Blocked 191 := by
  refine Or.inr ⟨3821, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.seven (by decide) (by decide)

private theorem obs193 : Blocked 193 := by
  refine Or.inr ⟨3089, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs197 : Blocked 197 := by
  refine Or.inr ⟨4729, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs199 : Blocked 199 := by
  refine Or.inr ⟨797, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.seven (by decide) (by decide)

private theorem obs211 : Blocked 211 := by
  refine Or.inr ⟨18455044087121, pr18455044087121, by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 3075840681187) pr3075840681187 (by decide) (by decide)
  apply Forbidden.via (r := 45899849) pr45899849 (by decide) (by decide)
  exact Forbidden.five (by decide)

private theorem obs223 : Blocked 223 := by
  refine Or.inr ⟨6530333, pr6530333, by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 1088389) pr1088389 (by decide) (by decide)
  exact Forbidden.five (by decide)

private theorem obs227 : Blocked 227 := by
  refine Or.inr ⟨5449, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs229 : Blocked 229 := by
  refine Or.inr ⟨2749, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs233 : Blocked 233 := by
  refine Or.inr ⟨30757, pr30757, by decide, (by decide +kernel), ?_⟩
  exact Forbidden.seven (by decide) (by decide)

private theorem obs239 : Blocked 239 := by
  refine Or.inr ⟨77852679293, pr77852679293, by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 13) (by norm_num) (by decide) (by decide)
  exact Forbidden.seven (by decide) (by decide)

private theorem obs241 : Blocked 241 := by
  refine Or.inr ⟨2640397, pr2640397, by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 1320199) pr1320199 (by decide) (by decide)
  exact Forbidden.five (by decide)

private theorem obs251 : Blocked 251 := by
  refine Or.inr ⟨1912621, pr1912621, by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 956311) pr956311 (by decide) (by decide)
  exact Forbidden.seven (by decide) (by decide)

private theorem obs257 : Blocked 257 := by
  refine Or.inr ⟨28564009, pr28564009, by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs263 : Blocked 263 := by
  refine Or.inr ⟨119929, pr119929, by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs269 : Blocked 269 := by
  refine Or.inr ⟨2153, (by norm_num), by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 359) (by norm_num) (by decide) (by decide)
  exact Forbidden.five (by decide)

private theorem obs271 : Blocked 271 := by
  refine Or.inr ⟨97561, pr97561, by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 48781) pr48781 (by decide) (by decide)
  apply Forbidden.via (r := 24391) pr24391 (by decide) (by decide)
  apply Forbidden.via (r := 3049) (by norm_num) (by decide) (by decide)
  exact Forbidden.five (by decide)

private theorem obs277 : Blocked 277 := by
  refine Or.inr ⟨1109, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs281 : Blocked 281 := by
  refine Or.inr ⟨3373, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.seven (by decide) (by decide)

private theorem obs283 : Blocked 283 := by
  refine Or.inr ⟨3108270227561166513471139050917630250627849827446163307471742778796333223910258298061, pr3108270227561166513471139050917630250627849827446163307471742778796333223910258298061, by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 37) (by norm_num) (by decide) (by decide)
  apply Forbidden.via (r := 19) (by norm_num) (by decide) (by decide)
  exact Forbidden.five (by decide)

private theorem obs293 : Blocked 293 := by
  refine Or.inr ⟨12893, pr12893, by decide, (by decide +kernel), ?_⟩
  exact Forbidden.seven (by decide) (by decide)

private theorem obs307 : Blocked 307 := by
  refine Or.inr ⟨1229, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs311 : Blocked 311 := by
  refine Or.inr ⟨21149, pr21149, by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs313 : Blocked 313 := by
  refine Or.inr ⟨42569, pr42569, by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs317 : Blocked 317 := by
  refine Or.inr ⟨344759057, pr344759057, by decide, (by decide +kernel), ?_⟩
  exact Forbidden.seven (by decide) (by decide)

private theorem obs331 : Blocked 331 := by
  refine Or.inr ⟨589181, pr589181, by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 113) (by norm_num) (by decide) (by decide)
  apply Forbidden.via (r := 19) (by norm_num) (by decide) (by decide)
  exact Forbidden.five (by decide)

private theorem obs337 : Blocked 337 := by
  refine Or.inr ⟨5393, (by norm_num), by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 29) (by norm_num) (by decide) (by decide)
  exact Forbidden.five (by decide)

private theorem obs347 : Blocked 347 := by
  refine Or.inr ⟨5575597, pr5575597, by decide, (by decide +kernel), ?_⟩
  exact Forbidden.seven (by decide) (by decide)

private theorem obs349 : Blocked 349 := by
  refine Or.inr ⟨8377, (by norm_num), by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 59) (by norm_num) (by decide) (by decide)
  exact Forbidden.five (by decide)

private theorem obs353 : Blocked 353 := by
  refine Or.inr ⟨541028249071570661, pr541028249071570661, by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 83) (by norm_num) (by decide) (by decide)
  exact Forbidden.seven (by decide) (by decide)

private theorem obs359 : Blocked 359 := by
  refine Or.inr ⟨585889, pr585889, by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs367 : Blocked 367 := by
  refine Or.inr ⟨92525303484856757, pr92525303484856757, by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 769) (by norm_num) (by decide) (by decide)
  exact Forbidden.five (by decide)

private theorem obs373 : Blocked 373 := by
  refine Or.inr ⟨1493, (by norm_num), by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 83) (by norm_num) (by decide) (by decide)
  exact Forbidden.seven (by decide) (by decide)

private theorem obs379 : Blocked 379 := by
  refine Or.inr ⟨4549, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs383 : Blocked 383 := by
  refine Or.inr ⟨4597, (by norm_num), by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 19) (by norm_num) (by decide) (by decide)
  exact Forbidden.five (by decide)

private theorem obs389 : Blocked 389 := by
  refine Or.inr ⟨51349, pr51349, by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private theorem obs397 : Blocked 397 := by
  refine Or.inr ⟨11117, pr11117, by decide, (by decide +kernel), ?_⟩
  apply Forbidden.via (r := 109) (by norm_num) (by decide) (by decide)
  exact Forbidden.five (by decide)

private theorem obs401 : Blocked 401 := by
  refine Or.inr ⟨3209, (by norm_num), by decide, (by decide +kernel), ?_⟩
  exact Forbidden.five (by decide)

private def table : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401]

private theorem table_correct {q : ℕ} (h : q ∈ table) : Blocked q := by
  simp only [table,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact obs3
  · exact obs5
  · exact obs7
  · exact obs11
  · exact obs13
  · exact obs17
  · exact obs19
  · exact obs23
  · exact obs29
  · exact obs31
  · exact obs37
  · exact obs41
  · exact obs43
  · exact obs47
  · exact obs53
  · exact obs59
  · exact obs61
  · exact obs67
  · exact obs71
  · exact obs73
  · exact obs79
  · exact obs83
  · exact obs89
  · exact obs97
  · exact obs101
  · exact obs103
  · exact obs107
  · exact obs109
  · exact obs113
  · exact obs127
  · exact obs131
  · exact obs137
  · exact obs139
  · exact obs149
  · exact obs151
  · exact obs157
  · exact obs163
  · exact obs167
  · exact obs173
  · exact obs179
  · exact obs181
  · exact obs191
  · exact obs193
  · exact obs197
  · exact obs199
  · exact obs211
  · exact obs223
  · exact obs227
  · exact obs229
  · exact obs233
  · exact obs239
  · exact obs241
  · exact obs251
  · exact obs257
  · exact obs263
  · exact obs269
  · exact obs271
  · exact obs277
  · exact obs281
  · exact obs283
  · exact obs293
  · exact obs307
  · exact obs311
  · exact obs313
  · exact obs317
  · exact obs331
  · exact obs337
  · exact obs347
  · exact obs349
  · exact obs353
  · exact obs359
  · exact obs367
  · exact obs373
  · exact obs379
  · exact obs383
  · exact obs389
  · exact obs397
  · exact obs401

theorem blocked_small_prime {q : ℕ} (hq : q.Prime) (ho : q ≠ 2) (hb : q ≤ 401) : Blocked q := by
  have cert : ∀ i : Fin 402, i.val.Prime → i.val ≠ 2 → i.val ∈ table := by decide +kernel
  exact table_correct (cert ⟨q,by omega⟩ hq ho)



/-- A possible cofactor has no prime factor at most 401. -/
theorem cofactor_rough {n m q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=764)
    (hm : Odd m) (ha : padicValNat 2 n=2*m) (hq : q.Prime) (hd : q ∣ m) : 401 < q := by
  have ne : q ≠ 2 := by
    rintro rfl
    exact hm.not_two_dvd_nat hd
  by_contra! small
  exact allowed_divisor hn hs he hm ha hd (blocked_small_prime hq ne small)

/-- Every direct seed prime other than 5 has order four times a divisor of
m exceeding 401. In particular such a prime exceeds 1608. -/
theorem seed_prime_order {n m r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=764)
    (hm : Odd m) (ha : padicValNat 2 n=2*m) (hr : r.Prime) (hr5 : r≠5)
    (hd : r ∣ 2^(2*m)+1) :
    ∃ d : ℕ, d ∣ m ∧ 401 < d ∧ orderOf (2 : ZMod r) = 4*d ∧ 4*d ∣ r-1 := by
  have hmp := Odd.pos hm
  have hr2 : r ≠ 2 := by
    rintro rfl
    have h := dvd_pow_self 2 (show 2*m ≠ 0 by omega)
    omega
  let : Fact r.Prime := ⟨hr⟩
  have two : (2 : ZMod r) ≠ 0 := by
    intro h
    have hd2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast h)
    exact hr2 (Nat.dvd_prime Nat.prime_two |>.mp hd2 |>.resolve_left hr.ne_one)
  have hneg : (-1 : ZMod r) ≠ 1 := by
    intro h
    apply two
    linear_combination -h
  have hsqr : ((2 : ZMod r)^m)^2 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ r).mpr hd
    push_cast at h
    rw [←pow_mul,mul_comm m]
    exact eq_neg_of_add_eq_zero_left h
  have hfour : orderOf ((2 : ZMod r)^m) = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1)
      (by simpa only [pow_one,hsqr] using hneg)
      (by rw [show (2:ℕ)^(1+1) = 2*2 by decide,pow_mul,hsqr]; norm_num)
  let t := orderOf (2 : ZMod r)
  let d := t.gcd m
  have dt : d ∣ t := Nat.gcd_dvd_left _ _
  have dm : d ∣ m := Nat.gcd_dvd_right _ _
  have quotient : t/d = 4 := (orderOf_pow' (2 : ZMod r) hmp.ne').symm.trans hfour
  have eqn : t = 4*d := by rw [← quotient,Nat.div_mul_cancel dt]
  have dn : d ≠ 1 := by
    intro eq1
    have ord4 : orderOf (2 : ZMod r) = 4 := by simpa [eq1] using eqn
    have hpow := pow_orderOf_eq_one (2 : ZMod r)
    rw [ord4] at hpow
    have hz : ((15 : ℕ) : ZMod r) = 0 := by linear_combination hpow
    have hd15 := (ZMod.natCast_eq_zero_iff 15 r).mp hz
    have alt : r ∣ 3 ∨ r ∣ 5 := hr.dvd_mul.mp (show r ∣ 3*5 from hd15)
    rcases alt with h3|h5
    · have eq3 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h3
      have hdiv := ZMod.orderOf_dvd_card_sub_one two
      rw [ord4,eq3] at hdiv
      exact (by decide : ¬ 4 ∣ 3-1) hdiv
    · exact hr5 ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp h5)
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd dn
  have big := cofactor_rough hn hs he hm ha hq (hqd.trans dm)
  have dpos := Nat.pos_of_dvd_of_pos dm hmp
  exact ⟨d,dm,big.trans_le (Nat.le_of_dvd dpos hqd),eqn,eqn ▸ ZMod.orderOf_dvd_card_sub_one two⟩

/-- The cofactor cannot be 1: the two distinct components at 7 and 41
already supply at least four factors of two. -/
theorem cofactor_lower {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3=764)
    (hm : Odd m) (ha : padicValNat 2 n=2*m) : 409 ≤ m := by
  have d41 := (extra_41 hn hs he hm ha).1
  have f41 := ordinary hn hs (by decide : Nat.Prime 41) (by decide) d41
  have c41 := component_dvd hn (by decide : Nat.Prime 41) d41
  rw [f41] at c41
  have d7 := (by decide : Nat.Coprime 7 2).dvd_of_dvd_mul_left
    ((by decide : 7 ∣ 1+41^1).trans c41)
  have f7 := ordinary hn hs (by decide : Nat.Prime 7) (by decide) d7
  have sub : ({7,41} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by decide,d7,hn.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨by decide,d41,hn.2.ne'⟩
  have prod := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) sub
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at prod
  simp only [Finset.prod_insert (by decide : 7 ∉ ({41} : Finset ℕ)),Finset.prod_singleton,f7,f41] at prod
  have lower := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    ((by decide : 2*2^3 ∣ (1+7^1)*(1+41^1)).trans prod)
  have v := (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mp lower
  rw [Nat.factorization_def n Nat.prime_two,ha] at v
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have large := cofactor_rough hn hs he hm ha hq hd
  have small : ∀ i : Fin 409, 401 < i.val → ¬ i.val.Prime := by decide +kernel
  have qbig : 409 ≤ q := by
    by_contra! lt
    exact small ⟨q,lt⟩ large hq
  exact qbig.trans (Nat.le_of_dvd (Odd.pos hm) hd)

/-- Only finitely many large primes may escape a certificate at height one. -/
def H1 : Prop := ∃ B : ℕ, ∀ q : ℕ, q.Prime → 401 < q → B < q →
    ¬ (Squarefree (2^(2*q)+1 : ℕ) ∧ ∃ P : Set ℕ,
      (∀ p : ℕ, p.Prime → 3 < p → p ∣ 2^(2*q)+1 → p ∈ P) ∧
      (∀ p ∈ P, ∀ r : ℕ, r.Prime → 3 < r → r ∣ p+1 → r ∈ P) ∧
      (∀ p ∈ P, ¬5 ∣ p+1 ∧ (7 ∣ p+1 → p=41) ∧ ¬41 ∣ p+1))

/-- A surviving prime in either class without the parent's multiplicity
bound must have an obstruction at some height, which may depend on q. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 401 < q → (q%8=1 ∨ q%8=3) →
    (Squarefree (2^(2*q)+1 : ℕ) ∧ ∃ P : Set ℕ,
      (∀ p : ℕ, p.Prime → 3 < p → p ∣ 2^(2*q)+1 → p ∈ P) ∧
      (∀ p ∈ P, ∀ r : ℕ, r.Prime → 3 < r → r ∣ p+1 → r ∈ P) ∧
      (∀ p ∈ P, ¬5 ∣ p+1 ∧ (7 ∣ p+1 → p=41) ∧ ¬41 ∣ p+1)) →
    ∃ j : ℕ, ¬ (Squarefree (2^(2*(q^j))+1 : ℕ) ∧ ∃ P : Set ℕ,
      (∀ p : ℕ, p.Prime → 3 < p → p ∣ 2^(2*(q^j))+1 → p ∈ P) ∧
      (∀ p ∈ P, ∀ r : ℕ, r.Prime → 3 < r → r ∣ p+1 → r ∈ P) ∧
      (∀ p ∈ P, ¬5 ∣ p+1 ∧ (7 ∣ p+1 → p=41) ∧ ¬41 ∣ p+1))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2.H1 := by
  classical
  rintro ⟨B,size⟩ tower
  have hB {q : ℕ} (hq : q.Prime) (hg : 401 < q) (hl : B < q) : Blocked q :=
    by_contra (fun h => size q hq hg hl (unblocked_iff.mp h))
  have hH (q : ℕ) (hp : q.Prime) (hg : 401 < q) (hc : q%8=1 ∨ q%8=3)
      (hb : ¬ Blocked q) : ∃ j, Blocked (q^j) := by
    obtain ⟨j,hj⟩ := tower q hp hg hc (unblocked_iff.mp hb)
    exact ⟨j,by_contra (fun h => hj (unblocked_iff.mp h))⟩
  let T := (Finset.range (B+1)).erase 0
  have heights (q : ℕ) : ∃ j : ℕ, Blocked (q^j) ∨
      ¬(q.Prime ∧ 401 < q ∧ (q%8=1 ∨ q%8=3) ∧ ¬Blocked q) := by
    by_cases h : q.Prime ∧ 401 < q ∧ (q%8=1 ∨ q%8=3) ∧ ¬Blocked q
    · obtain ⟨j,hj⟩ := hH q h.1 h.2.1 h.2.2.1 h.2.2.2
      exact ⟨j,Or.inl hj⟩
    · exact ⟨1,Or.inr h⟩
  choose J hJ using heights
  refine ⟨2 * ∏ q ∈ T, q^(max 381 (J q)), ?_⟩
  intro n hn hs he _ m hm ha hcount
  have hm0 := (Odd.pos hm).ne'
  have cover : m.primeFactors ⊆ T := by
    intro q hq
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
    apply Finset.mem_erase.mpr
    refine ⟨hp.ne_zero,Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
    by_contra! hbound
    exact allowed_divisor hn hs he hm ha hd
      (hB hp (cofactor_rough hn hs he hm ha hp hd) hbound)
  rw [ha]
  apply Nat.mul_le_mul_left
  calc
    m = ∏ q ∈ m.primeFactors, q^m.factorization q := Nat.prod_primeFactors_pow_factorization hm0
    _ ≤ ∏ q ∈ m.primeFactors, q^(max 381 (J q)) := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro q hq
      obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
      apply Nat.pow_le_pow_right hp.pos
      by_cases bad : q%8=5 ∨ q%8=7
      · have hmem : (q%8==5 || q%8==7) = true := by simpa using bad
        have ct := List.count_le_length (a := q)
          (l := m.primeFactorsList.filter (fun p => p%8==5 || p%8==7))
        rw [List.count_filter (p := fun p : ℕ => p%8==5 || p%8==7) hmem,
            Nat.primeFactorsList_count_eq] at ct
        exact (ct.trans hcount).trans (le_max_left _ _)
      · have hlarge := cofactor_rough hn hs he hm ha hp hd
        have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
        have row := (hJ q).resolve_right (not_not_intro ⟨hp,hlarge,by omega,allowed_divisor hn hs he hm ha hd⟩)
        have lt : m.factorization q < J q := by
          by_contra! le
          exact allowed_divisor hn hs he hm ha ((hp.pow_dvd_iff_le_factorization hm0).mpr le) row
        exact lt.le.trans (le_max_right _ _)
    _ ≤ ∏ q ∈ T, q^(max 381 (J q)) := by
      apply Finset.prod_le_prod_of_subset_of_one_le cover (fun _ _ => Nat.zero_le _)
      intro q hq _
      exact Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (Finset.mem_erase.mp hq).1)


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H1_R1
