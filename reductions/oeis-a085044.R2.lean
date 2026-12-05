import OMAStatements.S_oeis_a085044

/-!
Murthy and Srikanth's OEIS A085044 asks whether every positive n admits k > 0
with τ(n) + τ(k) = τ(n+k). This reduction bounds possible counterexamples in
every initial interval. The counted theorem is independent of H1 and H2.

A seed (d,c) is an exact solution at d. Multiplicativity lifts it to d*m
with witness c*m if the odd m is coprime to d,c,d+c. Each seed below has
a small explicit set of possible obstructing odd primes. A counterexample
must be hit by a prime from every set in its row. The sets in each row
are pairwise disjoint. Counting multiples of products of the hitting primes
gives the bound, without any assumption of statistical independence.

The earlier R1 reduction supplies the multiplicative lifting idea. The
finite covering certificate and the uniform counting argument are given here.
-/

namespace OMA.R_oeis_a085044_R2
open Finset

private lemma primePowerCard {p k : ℕ} (hp : p.Prime) :
    (p ^ k).divisors.card = k + 1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp]

/-- Read the divisor count from a checked list of coprime prime powers. -/
private lemma factoredCard (L : List (ℕ × ℕ))
    (primes : ∀ x ∈ L, x.1.Prime)
    (cop : L.Pairwise (fun x y => Nat.Coprime x.1 y.1)) :
    ((L.map (fun (x : ℕ × ℕ) => x.1 ^ x.2)).prod).divisors.card =
      (L.map (fun (x : ℕ × ℕ) => x.2 + 1)).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hp := primes a (by simp)
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp cop
    have hcop : Nat.Coprime (a.1 ^ a.2) (L.map (fun (x : ℕ × ℕ) => x.1 ^ x.2)).prod := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro v hv
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
      exact (head b hb).pow_left _ |>.pow_right _
    simp only [List.map_cons, List.prod_cons]
    rw [hcop.card_divisors_mul, primePowerCard hp, ih (fun b hb => primes b (by simp [hb])) tail]

/-- A failed seed forces an odd prime divisor of the multiplier. Numeric
    inputs give the prime-power decompositions of c and d+c. -/
private lemma seed {e c m : ℕ} (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2^e*m).divisors.card + k.divisors.card =
      (2^e*m+k).divisors.card)
    (P : Finset ℕ) (A B : List (ℕ × ℕ))
    (cert : 0 < c ∧
      (∀ x ∈ A, Nat.Prime x.1) ∧ A.Pairwise (fun x y => Nat.Coprime x.1 y.1) ∧
      (∀ x ∈ B, Nat.Prime x.1) ∧ B.Pairwise (fun x y => Nat.Coprime x.1 y.1) ∧
      (A.map (fun (x : ℕ × ℕ) => x.1^x.2)).prod = c ∧
      (B.map (fun (x : ℕ × ℕ) => x.1^x.2)).prod = 2^e+c ∧
      e+1 + (A.map (fun (x : ℕ × ℕ) => x.2+1)).prod = (B.map (fun (x : ℕ × ℕ) => x.2+1)).prod ∧
      (∀ p ∈ P, Nat.Prime p) ∧ c*(2^e+c) ∣ (2 * ∏ p ∈ P, p)^32) :
    ∃ p ∈ P, p ∣ m := by
  obtain ⟨hc, pa, ca, pb, cb, va, vb, counts, pp, support⟩ := cert
  by_contra! miss
  have two := Nat.prime_two.coprime_iff_not_dvd.mpr hm.not_two_dvd_nat
  have cp : (∏ p ∈ P, p).Coprime m :=
    Nat.coprime_prod_left_iff.mpr (fun p hp => (pp p hp).coprime_iff_not_dvd.mpr (miss p hp))
  have h := ((two.mul_left cp).pow_left 32).of_dvd_left support
  obtain ⟨h₁,h₂⟩ := Nat.coprime_mul_iff_left.mp h
  apply bad
  refine ⟨c*m, Nat.mul_pos hc (by obtain ⟨v,hv⟩ := hm; omega), ?_⟩
  rw [← add_mul, (two.pow_left e).card_divisors_mul, h₁.card_divisors_mul,
    h₂.card_divisors_mul, ← add_mul, primePowerCard Nat.prime_two]
  have a := factoredCard A pa ca
  have b := factoredCard B pb cb
  rw [va] at a
  rw [vb] at b
  rw [a,b,counts]

/-- A finite union bound, allowing the covering sets to overlap. -/
private lemma coverSum {ι : Type} [DecidableEq ι] {U : Finset ℕ} (S : Finset ι)
    (parts : ι → Finset ℕ) (cover : ∀ x ∈ U, ∃ i ∈ S, x ∈ parts i) :
    (U.card : ℚ) ≤ ∑ i ∈ S, ((parts i).card : ℚ) := by
  have sub : U ⊆ S.biUnion parts := fun x hx => mem_biUnion.mpr (cover x hx)
  exact_mod_cast (card_le_card sub).trans (card_biUnion_le)

/-- Each stage of the sieve adds a distinct prime to the required divisor.
    At a leaf the exact number of positive multiples up to X is X / d. -/
private lemma sieve (X d : ℕ) (L : List (Finset ℕ)) (U : Finset ℕ)
    (hU : ∀ n ∈ U, n ∈ Ioc 0 X ∧ d ∣ n ∧ ∀ S ∈ L, ∃ p ∈ S, p ∣ n)
    (start : ∀ S ∈ L, ∀ p ∈ S, Nat.Coprime d p)
    (apart : L.Pairwise (fun S T => ∀ p ∈ S, ∀ q ∈ T, Nat.Coprime p q)) :
    (U.card : ℚ) ≤ (X : ℚ)/d * (L.map (fun (S : Finset ℕ) => ∑ p ∈ S, (p : ℚ)⁻¹)).prod := by
  induction L generalizing d U with
  | nil =>
    simp only [List.map_nil,List.prod_nil,mul_one]
    have sub : U ⊆ (Ioc 0 X).filter (d ∣ ·) :=
      fun n hn => mem_filter.mpr ⟨(hU n hn).1,(hU n hn).2.1⟩
    have low := card_le_card sub
    rw [Nat.Ioc_filter_dvd_card_eq_div] at low
    exact (Nat.cast_le.mpr low).trans Nat.cast_div_le
  | cons S L ih =>
    let V (p : ℕ) := U.filter (p ∣ ·)
    have cov := coverSum S V (fun n hn => by
      obtain ⟨p,hp,hd⟩ := (hU n hn).2.2 S (by simp)
      exact ⟨p,hp,mem_filter.mpr ⟨hn,hd⟩⟩)
    apply cov.trans
    let w := (L.map (fun (T : Finset ℕ) => ∑ q ∈ T, (q : ℚ)⁻¹)).prod
    calc
      _ ≤ ∑ p ∈ S, (X : ℚ)/(d*p : ℕ)*w := by
        apply sum_le_sum
        intro p hp
        apply ih (d*p) (V p)
        · intro n hn
          obtain ⟨hn,hpn⟩ := mem_filter.mp hn
          obtain ⟨range,hd,hits⟩ := hU n hn
          exact ⟨range,(start S (by simp) p hp).mul_dvd_of_dvd_of_dvd hd hpn,
            fun T hT => hits T (by simp [hT])⟩
        · intro T hT q hq
          exact (start T (by simp [hT]) q hq).mul_left
            ((List.pairwise_cons.mp apart).1 T hT p hp q hq)
        · exact (List.pairwise_cons.mp apart).2
      _ = _ := by
        simp only [List.map_cons,List.prod_cons,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
        dsimp [w]
        simp only [Finset.mul_sum,Finset.sum_mul]
        apply sum_congr rfl
        intro p _
        ring

/-- Split the interval by the exponent of two dividing n. The final layer
    consists of all multiples of 2^22. -/
private lemma countLayers (T : Fin 22 → List (Finset ℕ)) (X : ℕ) (U : Finset ℕ)
    (rangeU : U ⊆ Ioc 0 X)
    (hit : ∀ (e : Fin 22) m, Odd m → 2^e.val*m ∈ U →
      ∀ S ∈ T e, ∃ p ∈ S, p ∣ m)
    (disjointness : ∀ e : Fin 22,
      (∀ S ∈ T e, ∀ p ∈ S, Nat.Coprime (2^e.val) p) ∧
      (T e).Pairwise (fun S R => ∀ p ∈ S, ∀ q ∈ R, Nat.Coprime p q))
    (weights : (1 : ℚ)/(2^22 : ℕ) +
      ∑ e : Fin 22, (1 : ℚ)/(2^e.val : ℕ) *
        ((T e).map (fun (S : Finset ℕ) => ∑ p ∈ S, (p : ℚ)⁻¹)).prod ≤ 1/100000) :
    (U.card : ℚ) ≤ (X : ℚ)/100000 := by
  classical
  let V (e : Fin 22) := U.filter (fun n => ∃ m, Odd m ∧ n = 2^e.val*m)
  let tail := (Ioc 0 X).filter (2^22 ∣ ·)
  let part : Option (Fin 22) → Finset ℕ := Option.elim' tail V
  have cover : ∀ n ∈ U, ∃ j ∈ (univ : Finset (Option (Fin 22))), n ∈ part j := by
    intro n hn
    have hpos := (mem_Ioc.mp (rangeU hn)).1
    obtain ⟨e,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hpos.ne'
    by_cases he : e < 22
    · exact ⟨some ⟨e,he⟩, mem_univ _, mem_filter.mpr ⟨hn,m,hm,rfl⟩⟩
    · exact ⟨none, mem_univ _, mem_filter.mpr ⟨rangeU hn,
        dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 22 ≤ e)) m⟩⟩
  have total := coverSum univ part cover
  rw [Fintype.sum_option] at total
  have tailBound : (tail.card : ℚ) ≤ (X : ℚ)/(2^22 : ℕ) := by
    dsimp [tail]
    rw [Nat.Ioc_filter_dvd_card_eq_div]
    exact Nat.cast_div_le
  have layer (e : Fin 22) : ((V e).card : ℚ) ≤
      (X : ℚ)/(2^e.val : ℕ) * ((T e).map (fun (S : Finset ℕ) => ∑ p ∈ S, (p : ℚ)⁻¹)).prod := by
    apply sieve X (2^e.val) (T e)
    · intro n hn
      obtain ⟨hu,m,hm,rfl⟩ := mem_filter.mp hn
      exact ⟨rangeU hu, dvd_mul_right _ _, fun S hS => by
        obtain ⟨p,hp,hpm⟩ := hit e m hm hu S hS
        exact ⟨p,hp,dvd_mul_of_dvd_right hpm _⟩⟩
    · exact (disjointness e).1
    · exact (disjointness e).2
  apply total.trans
  calc
    _ ≤ (X : ℚ)/(2^22 : ℕ) + ∑ e : Fin 22, (X : ℚ)/(2^e.val : ℕ) *
          ((T e).map (fun (S : Finset ℕ) => ∑ p ∈ S, (p : ℚ)⁻¹)).prod :=
      add_le_add tailBound (sum_le_sum fun e _ => layer e)
    _ = (X : ℚ) * ((1 : ℚ)/(2^22 : ℕ) +
        ∑ e : Fin 22, (1 : ℚ)/(2^e.val : ℕ) *
          ((T e).map (fun (S : Finset ℕ) => ∑ p ∈ S, (p : ℚ)⁻¹)).prod) := by
      simp only [div_eq_mul_inv,one_mul,mul_add,mul_sum,mul_assoc]
    _ ≤ _ := by simpa only [div_eq_mul_inv,one_mul] using
      mul_le_mul_of_nonneg_left weights (Nat.cast_nonneg X)

private lemma layer0 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2^0*m).divisors.card + k.divisors.card =
      (2^0*m+k).divisors.card) :
    ∀ S ∈ ([∅] : List (Finset ℕ)), ∃ p ∈ S, p ∣ m := by
  intro S h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  exact seed (e := 0) (c := 1) hm bad _
      [] [(2, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2])

private lemma layer1 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2^1*m).divisors.card + k.divisors.card =
      (2^1*m+k).divisors.card) :
    ∀ S ∈ ([{77491, 154981}, {77377, 154753}] : List (Finset ℕ)), ∃ p ∈ S, p ∣ m := by
  intro S h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact seed (e := 1) (c := 309962) hm bad _
      [(2, 1), (154981, 1)] [(2, 2), (77491, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h77491 : Nat.Prime 77491 := by norm_num1
        have h154981 : Nat.Prime 154981 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h77491, h154981])
  · exact seed (e := 1) (c := 309506) hm bad _
      [(2, 1), (154753, 1)] [(2, 2), (77377, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h77377 : Nat.Prime 77377 := by norm_num1
        have h154753 : Nat.Prime 154753 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h77377, h154753])

private lemma layer2 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2^2*m).divisors.card + k.divisors.card =
      (2^2*m+k).divisors.card) :
    ∀ S ∈ ([{1973, 1993, 44263}, {937, 2333, 2557, 18691}, {677, 1493, 5897, 19301}] : List (Finset ℕ)), ∃ p ∈ S, p ∣ m := by
  intro S h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact seed (e := 2) (c := 31347410704) hm bad _
      [(2, 4), (44263, 2)] [(2, 2), (1973, 1), (1993, 2)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h1973 : Nat.Prime 1973 := by norm_num1
        have h1993 : Nat.Prime 1993 := by norm_num1
        have h44263 : Nat.Prime 44263 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h1973, h1993, h44263])
  · exact seed (e := 2) (c := 22358622784) hm bad _
      [(2, 6), (18691, 2)] [(2, 2), (937, 1), (2333, 1), (2557, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h937 : Nat.Prime 937 := by norm_num1
        have h2333 : Nat.Prime 2333 := by norm_num1
        have h2557 : Nat.Prime 2557 := by norm_num1
        have h18691 : Nat.Prime 18691 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h937, h2333, h2557, h18691])
  · exact seed (e := 2) (c := 23841830464) hm bad _
      [(2, 6), (19301, 2)] [(2, 2), (677, 1), (1493, 1), (5897, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h677 : Nat.Prime 677 := by norm_num1
        have h1493 : Nat.Prime 1493 := by norm_num1
        have h5897 : Nat.Prime 5897 := by norm_num1
        have h19301 : Nat.Prime 19301 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h677, h1493, h5897, h19301])

private lemma layer3 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2^3*m).divisors.card + k.divisors.card =
      (2^3*m+k).divisors.card) :
    ∀ S ∈ ([{9677, 38707}, {9521, 38083}] : List (Finset ℕ)), ∃ p ∈ S, p ∣ m := by
  intro S h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact seed (e := 3) (c := 309656) hm bad _
      [(2, 3), (38707, 1)] [(2, 5), (9677, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h9677 : Nat.Prime 9677 := by norm_num1
        have h38707 : Nat.Prime 38707 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h9677, h38707])
  · exact seed (e := 3) (c := 304664) hm bad _
      [(2, 3), (38083, 1)] [(2, 5), (9521, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h9521 : Nat.Prime 9521 := by norm_num1
        have h38083 : Nat.Prime 38083 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h9521, h38083])

private lemma layer4 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2^4*m).divisors.card + k.divisors.card =
      (2^4*m+k).divisors.card) :
    ∀ S ∈ ([{2081, 2861, 4517, 163991}, {1993, 3373, 3533, 154111}] : List (Finset ℕ)), ∃ p ∈ S, p ∣ m := by
  intro S h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact seed (e := 4) (c := 26893048081) hm bad _
      [(163991, 2)] [(2081, 1), (2861, 1), (4517, 1)] (by
        have h2081 : Nat.Prime 2081 := by norm_num1
        have h2861 : Nat.Prime 2861 := by norm_num1
        have h4517 : Nat.Prime 4517 := by norm_num1
        have h163991 : Nat.Prime 163991 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2081, h2861, h4517, h163991])
  · exact seed (e := 4) (c := 23750200321) hm bad _
      [(154111, 2)] [(1993, 1), (3373, 1), (3533, 1)] (by
        have h1993 : Nat.Prime 1993 := by norm_num1
        have h3373 : Nat.Prime 3373 := by norm_num1
        have h3533 : Nat.Prime 3533 := by norm_num1
        have h154111 : Nat.Prime 154111 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h1993, h3373, h3533, h154111])

private lemma layer5 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2^5*m).divisors.card + k.divisors.card =
      (2^5*m+k).divisors.card) :
    ∀ S ∈ ([{1039, 8311}, {1033, 8263}] : List (Finset ℕ)), ∃ p ∈ S, p ∣ m := by
  intro S h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact seed (e := 5) (c := 265952) hm bad _
      [(2, 5), (8311, 1)] [(2, 8), (1039, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h1039 : Nat.Prime 1039 := by norm_num1
        have h8311 : Nat.Prime 8311 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h1039, h8311])
  · exact seed (e := 5) (c := 264416) hm bad _
      [(2, 5), (8263, 1)] [(2, 8), (1033, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h1033 : Nat.Prime 1033 := by norm_num1
        have h8263 : Nat.Prime 8263 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h1033, h8263])

private lemma layer6 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2^6*m).divisors.card + k.divisors.card =
      (2^6*m+k).divisors.card) :
    ∀ S ∈ ([{137, 313, 367, 479, 577, 1249}, {113, 373, 383, 433, 439, 1549}, {89, 139, 277, 557, 1237, 2153}] : List (Finset ℕ)), ∃ p ∈ S, p ∣ m := by
  intro S h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact seed (e := 6) (c := 30903178849) hm bad _
      [(367, 2), (479, 2)] [(137, 1), (313, 1), (577, 1), (1249, 1)] (by
        have h137 : Nat.Prime 137 := by norm_num1
        have h313 : Nat.Prime 313 := by norm_num1
        have h367 : Nat.Prime 367 := by norm_num1
        have h479 : Nat.Prime 479 := by norm_num1
        have h577 : Nat.Prime 577 := by norm_num1
        have h1249 : Nat.Prime 1249 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h137, h313, h367, h479, h577, h1249])
  · exact seed (e := 6) (c := 28270050769) hm bad _
      [(383, 2), (439, 2)] [(113, 1), (373, 1), (433, 1), (1549, 1)] (by
        have h113 : Nat.Prime 113 := by norm_num1
        have h373 : Nat.Prime 373 := by norm_num1
        have h383 : Nat.Prime 383 := by norm_num1
        have h433 : Nat.Prime 433 := by norm_num1
        have h439 : Nat.Prime 439 := by norm_num1
        have h1549 : Nat.Prime 1549 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h113, h373, h383, h433, h439, h1549])
  · exact seed (e := 6) (c := 29564395249) hm bad _
      [(139, 2), (1237, 2)] [(89, 1), (277, 1), (557, 1), (2153, 1)] (by
        have h89 : Nat.Prime 89 := by norm_num1
        have h139 : Nat.Prime 139 := by norm_num1
        have h277 : Nat.Prime 277 := by norm_num1
        have h557 : Nat.Prime 557 := by norm_num1
        have h1237 : Nat.Prime 1237 := by norm_num1
        have h2153 : Nat.Prime 2153 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h89, h139, h277, h557, h1237, h2153])

private lemma layer7 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2^7*m).divisors.card + k.divisors.card =
      (2^7*m+k).divisors.card) :
    ∀ S ∈ ([{149, 2383}, {191, 199, 37993}, {163, 233, 37963}] : List (Finset ℕ)), ∃ p ∈ S, p ∣ m := by
  intro S h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact seed (e := 7) (c := 305024) hm bad _
      [(2, 7), (2383, 1)] [(2, 11), (149, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h149 : Nat.Prime 149 := by norm_num1
        have h2383 : Nat.Prime 2383 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h149, h2383])
  · exact seed (e := 7) (c := 303944) hm bad _
      [(2, 3), (37993, 1)] [(2, 3), (191, 1), (199, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h191 : Nat.Prime 191 := by norm_num1
        have h199 : Nat.Prime 199 := by norm_num1
        have h37993 : Nat.Prime 37993 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h191, h199, h37993])
  · exact seed (e := 7) (c := 303704) hm bad _
      [(2, 3), (37963, 1)] [(2, 3), (163, 1), (233, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h163 : Nat.Prime 163 := by norm_num1
        have h233 : Nat.Prime 233 := by norm_num1
        have h37963 : Nat.Prime 37963 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h163, h233, h37963])

private lemma layer8 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2^8*m).divisors.card + k.divisors.card =
      (2^8*m+k).divisors.card) :
    ∀ S ∈ ([{349, 17393, 46027}, {229, 11393, 24443}] : List (Finset ℕ)), ∃ p ∈ S, p ∣ m := by
  intro S h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact seed (e := 8) (c := 8473938916) hm bad _
      [(2, 2), (46027, 2)] [(2, 2), (349, 2), (17393, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h349 : Nat.Prime 349 := by norm_num1
        have h17393 : Nat.Prime 17393 := by norm_num1
        have h46027 : Nat.Prime 46027 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h349, h17393, h46027])
  · exact seed (e := 8) (c := 2389840996) hm bad _
      [(2, 2), (24443, 2)] [(2, 2), (229, 2), (11393, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h229 : Nat.Prime 229 := by norm_num1
        have h11393 : Nat.Prime 11393 := by norm_num1
        have h24443 : Nat.Prime 24443 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h229, h11393, h24443])

private lemma layer9 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2^9*m).divisors.card + k.divisors.card =
      (2^9*m+k).divisors.card) :
    ∀ S ∈ ([{113, 167, 18839}, {107, 179, 19121}, {101, 191, 19259}] : List (Finset ℕ)), ∃ p ∈ S, p ∣ m := by
  intro S h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact seed (e := 9) (c := 301424) hm bad _
      [(2, 4), (18839, 1)] [(2, 4), (113, 1), (167, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h113 : Nat.Prime 113 := by norm_num1
        have h167 : Nat.Prime 167 := by norm_num1
        have h18839 : Nat.Prime 18839 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h113, h167, h18839])
  · exact seed (e := 9) (c := 305936) hm bad _
      [(2, 4), (19121, 1)] [(2, 4), (107, 1), (179, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h107 : Nat.Prime 107 := by norm_num1
        have h179 : Nat.Prime 179 := by norm_num1
        have h19121 : Nat.Prime 19121 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h107, h179, h19121])
  · exact seed (e := 9) (c := 308144) hm bad _
      [(2, 4), (19259, 1)] [(2, 4), (101, 1), (191, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h101 : Nat.Prime 101 := by norm_num1
        have h191 : Nat.Prime 191 := by norm_num1
        have h19259 : Nat.Prime 19259 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h101, h191, h19259])

private lemma layer10 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2^10*m).divisors.card + k.divisors.card =
      (2^10*m+k).divisors.card) :
    ∀ S ∈ ([{17, 23, 37, 5309, 5569}, {5, 143551, 1318841}, {3, 48821, 439357, 439421}] : List (Finset ℕ)), ∃ p ∈ S, p ∣ m := by
  intro S h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact seed (e := 10) (c := 16406279569) hm bad _
      [(23, 2), (5569, 2)] [(17, 4), (37, 1), (5309, 1)] (by
        have h17 : Nat.Prime 17 := by norm_num1
        have h23 : Nat.Prime 23 := by norm_num1
        have h37 : Nat.Prime 37 := by norm_num1
        have h5309 : Nat.Prime 5309 := by norm_num1
        have h5569 : Nat.Prime 5569 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h17, h23, h37, h5309, h5569])
  · exact seed (e := 10) (c := 20606889601) hm bad _
      [(143551, 2)] [(5, 6), (1318841, 1)] (by
        have h5 : Nat.Prime 5 := by norm_num1
        have h143551 : Nat.Prime 143551 := by norm_num1
        have h1318841 : Nat.Prime 1318841 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h5, h143551, h1318841])
  · exact seed (e := 10) (c := 193062692297) hm bad _
      [(439357, 1), (439421, 1)] [(3, 4), (48821, 2)] (by
        have h3 : Nat.Prime 3 := by norm_num1
        have h48821 : Nat.Prime 48821 := by norm_num1
        have h439357 : Nat.Prime 439357 := by norm_num1
        have h439421 : Nat.Prime 439421 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h3, h48821, h439357, h439421])

private lemma layer11 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2^11*m).divisors.card + k.divisors.card =
      (2^11*m+k).divisors.card) :
    ∀ S ∈ ([{89, 103, 9103}, {79, 113, 8863}, {67, 131, 8713}] : List (Finset ℕ)), ∃ p ∈ S, p ∣ m := by
  intro S h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact seed (e := 11) (c := 291296) hm bad _
      [(2, 5), (9103, 1)] [(2, 5), (89, 1), (103, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h89 : Nat.Prime 89 := by norm_num1
        have h103 : Nat.Prime 103 := by norm_num1
        have h9103 : Nat.Prime 9103 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h89, h103, h9103])
  · exact seed (e := 11) (c := 283616) hm bad _
      [(2, 5), (8863, 1)] [(2, 5), (79, 1), (113, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h79 : Nat.Prime 79 := by norm_num1
        have h113 : Nat.Prime 113 := by norm_num1
        have h8863 : Nat.Prime 8863 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h79, h113, h8863])
  · exact seed (e := 11) (c := 278816) hm bad _
      [(2, 5), (8713, 1)] [(2, 5), (67, 1), (131, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h67 : Nat.Prime 67 := by norm_num1
        have h131 : Nat.Prime 131 := by norm_num1
        have h8713 : Nat.Prime 8713 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h67, h131, h8713])

private lemma layer12 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2^12*m).divisors.card + k.divisors.card =
      (2^12*m+k).divisors.card) :
    ∀ S ∈ ([{173, 373, 617, 809, 179471}, {241, 269, 389, 857, 147011}] : List (Finset ℕ)), ∃ p ∈ S, p ∣ m := by
  intro S h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact seed (e := 12) (c := 32209839841) hm bad _
      [(179471, 2)] [(173, 1), (373, 1), (617, 1), (809, 1)] (by
        have h173 : Nat.Prime 173 := by norm_num1
        have h373 : Nat.Prime 373 := by norm_num1
        have h617 : Nat.Prime 617 := by norm_num1
        have h809 : Nat.Prime 809 := by norm_num1
        have h179471 : Nat.Prime 179471 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h173, h373, h617, h809, h179471])
  · exact seed (e := 12) (c := 21612234121) hm bad _
      [(147011, 2)] [(241, 1), (269, 1), (389, 1), (857, 1)] (by
        have h241 : Nat.Prime 241 := by norm_num1
        have h269 : Nat.Prime 269 := by norm_num1
        have h389 : Nat.Prime 389 := by norm_num1
        have h857 : Nat.Prime 857 := by norm_num1
        have h147011 : Nat.Prime 147011 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h241, h269, h389, h857, h147011])

private lemma layer13 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2^13*m).divisors.card + k.divisors.card =
      (2^13*m+k).divisors.card) :
    ∀ S ∈ ([{61, 79, 4691}, {53, 83, 4271}] : List (Finset ℕ)), ∃ p ∈ S, p ∣ m := by
  intro S h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact seed (e := 13) (c := 300224) hm bad _
      [(2, 6), (4691, 1)] [(2, 6), (61, 1), (79, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h61 : Nat.Prime 61 := by norm_num1
        have h79 : Nat.Prime 79 := by norm_num1
        have h4691 : Nat.Prime 4691 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h61, h79, h4691])
  · exact seed (e := 13) (c := 273344) hm bad _
      [(2, 6), (4271, 1)] [(2, 6), (53, 1), (83, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h53 : Nat.Prime 53 := by norm_num1
        have h83 : Nat.Prime 83 := by norm_num1
        have h4271 : Nat.Prime 4271 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h53, h83, h4271])

private lemma layer14 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2^14*m).divisors.card + k.divisors.card =
      (2^14*m+k).divisors.card) :
    ∀ S ∈ ([{1033, 2213, 3373, 87811}] : List (Finset ℕ)), ∃ p ∈ S, p ∣ m := by
  intro S h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  exact seed (e := 14) (c := 30843086884) hm bad _
      [(2, 2), (87811, 2)] [(2, 2), (1033, 1), (2213, 1), (3373, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h1033 : Nat.Prime 1033 := by norm_num1
        have h2213 : Nat.Prime 2213 := by norm_num1
        have h3373 : Nat.Prime 3373 := by norm_num1
        have h87811 : Nat.Prime 87811 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h1033, h2213, h3373, h87811])

private lemma layer15 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2^15*m).divisors.card + k.divisors.card =
      (2^15*m+k).divisors.card) :
    ∀ S ∈ ([{43, 59, 2281}, {37, 71, 2371}] : List (Finset ℕ)), ∃ p ∈ S, p ∣ m := by
  intro S h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact seed (e := 15) (c := 291968) hm bad _
      [(2, 7), (2281, 1)] [(2, 7), (43, 1), (59, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h43 : Nat.Prime 43 := by norm_num1
        have h59 : Nat.Prime 59 := by norm_num1
        have h2281 : Nat.Prime 2281 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h43, h59, h2281])
  · exact seed (e := 15) (c := 303488) hm bad _
      [(2, 7), (2371, 1)] [(2, 7), (37, 1), (71, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h37 : Nat.Prime 37 := by norm_num1
        have h71 : Nat.Prime 71 := by norm_num1
        have h2371 : Nat.Prime 2371 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h37, h71, h2371])

private lemma layer16 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2^16*m).divisors.card + k.divisors.card =
      (2^16*m+k).divisors.card) :
    ∀ S ∈ ([{17, 37, 61, 73, 109, 251, 293}, {5, 4337, 4441, 109717}, {3, 16249, 438467, 438979}] : List (Finset ℕ)), ∃ p ∈ S, p ∣ m := by
  intro S h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact seed (e := 16) (c := 5261906521) hm bad _
      [(17, 4), (251, 2)] [(37, 1), (61, 1), (73, 1), (109, 1), (293, 1)] (by
        have h17 : Nat.Prime 17 := by norm_num1
        have h37 : Nat.Prime 37 := by norm_num1
        have h61 : Nat.Prime 61 := by norm_num1
        have h73 : Nat.Prime 73 := by norm_num1
        have h109 : Nat.Prime 109 := by norm_num1
        have h251 : Nat.Prime 251 := by norm_num1
        have h293 : Nat.Prime 293 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h17, h37, h61, h73, h109, h251, h293])
  · exact seed (e := 16) (c := 12037820089) hm bad _
      [(109717, 2)] [(5, 4), (4337, 1), (4441, 1)] (by
        have h5 : Nat.Prime 5 := by norm_num1
        have h4337 : Nat.Prime 4337 := by norm_num1
        have h4441 : Nat.Prime 4441 := by norm_num1
        have h109717 : Nat.Prime 109717 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h5, h4337, h4441, h109717])
  · exact seed (e := 16) (c := 192477805193) hm bad _
      [(438467, 1), (438979, 1)] [(3, 6), (16249, 2)] (by
        have h3 : Nat.Prime 3 := by norm_num1
        have h16249 : Nat.Prime 16249 := by norm_num1
        have h438467 : Nat.Prime 438467 := by norm_num1
        have h438979 : Nat.Prime 438979 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h3, h16249, h438467, h438979])

private lemma layer17 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2^17*m).divisors.card + k.divisors.card =
      (2^17*m+k).divisors.card) :
    ∀ S ∈ ([{31, 43, 821}, {29, 41, 677}] : List (Finset ℕ)), ∃ p ∈ S, p ∣ m := by
  intro S h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact seed (e := 17) (c := 210176) hm bad _
      [(2, 8), (821, 1)] [(2, 8), (31, 1), (43, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h31 : Nat.Prime 31 := by norm_num1
        have h43 : Nat.Prime 43 := by norm_num1
        have h821 : Nat.Prime 821 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h31, h43, h821])
  · exact seed (e := 17) (c := 173312) hm bad _
      [(2, 8), (677, 1)] [(2, 8), (29, 1), (41, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h29 : Nat.Prime 29 := by norm_num1
        have h41 : Nat.Prime 41 := by norm_num1
        have h677 : Nat.Prime 677 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h29, h41, h677])

private lemma layer18 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2^18*m).divisors.card + k.divisors.card =
      (2^18*m+k).divisors.card) :
    ∀ S ∈ ([{5, 1609, 2879, 5209, 327881}, {3, 439, 887, 4801, 388369}] : List (Finset ℕ)), ∃ p ∈ S, p ∣ m := by
  intro S h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact seed (e := 18) (c := 68701569626881) hm bad _
      [(2879, 4)] [(5, 2), (327881, 1), (1609, 1), (5209, 1)] (by
        have h5 : Nat.Prime 5 := by norm_num1
        have h1609 : Nat.Prime 1609 := by norm_num1
        have h2879 : Nat.Prime 2879 := by norm_num1
        have h5209 : Nat.Prime 5209 := by norm_num1
        have h327881 : Nat.Prime 327881 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h5, h1609, h2879, h5209, h327881])
  · exact seed (e := 18) (c := 151228170017) hm bad _
      [(439, 1), (887, 1), (388369, 1)] [(3, 8), (4801, 2)] (by
        have h3 : Nat.Prime 3 := by norm_num1
        have h439 : Nat.Prime 439 := by norm_num1
        have h887 : Nat.Prime 887 := by norm_num1
        have h4801 : Nat.Prime 4801 := by norm_num1
        have h388369 : Nat.Prime 388369 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h3, h439, h887, h4801, h388369])

private lemma layer19 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2^19*m).divisors.card + k.divisors.card =
      (2^19*m+k).divisors.card) :
    ∀ S ∈ ([{31, 47, 433}] : List (Finset ℕ)), ∃ p ∈ S, p ∣ m := by
  intro S h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  exact seed (e := 19) (c := 221696) hm bad _
      [(2, 9), (433, 1)] [(2, 9), (31, 1), (47, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h31 : Nat.Prime 31 := by norm_num1
        have h47 : Nat.Prime 47 := by norm_num1
        have h433 : Nat.Prime 433 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h31, h47, h433])

private lemma layer20 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2^20*m).divisors.card + k.divisors.card =
      (2^20*m+k).divisors.card) :
    ∀ S ∈ ([{41, 3727, 8273}] : List (Finset ℕ)), ∃ p ∈ S, p ∣ m := by
  intro S h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  exact seed (e := 20) (c := 888993856) hm bad _
      [(2, 6), (3727, 2)] [(2, 6), (41, 2), (8273, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h41 : Nat.Prime 41 := by norm_num1
        have h3727 : Nat.Prime 3727 := by norm_num1
        have h8273 : Nat.Prime 8273 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h41, h3727, h8273])

private lemma layer21 (m : ℕ) (hm : Odd m)
    (bad : ¬ ∃ k : ℕ, 1 ≤ k ∧ (2^21*m).divisors.card + k.divisors.card =
      (2^21*m+k).divisors.card) :
    ∀ S ∈ ([{17, 137, 281}] : List (Finset ℕ)), ∃ p ∈ S, p ∣ m := by
  intro S h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl
  exact seed (e := 21) (c := 287744) hm bad _
      [(2, 10), (281, 1)] [(2, 10), (17, 1), (137, 1)] (by
        have h2 : Nat.Prime 2 := by norm_num1
        have h17 : Nat.Prime 17 := by norm_num1
        have h137 : Nat.Prime 137 := by norm_num1
        have h281 : Nat.Prime 281 := by norm_num1
        refine ⟨by decide +kernel, ?_, by decide +kernel, ?_, by decide +kernel,
          by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩ <;>
          simp [h2, h17, h137, h281])

/-- In rows indexed by the exact exponent of 2, each set is the odd-prime
    support of one seed. Every counterexample must meet every set in its row. -/
private theorem checkedRows :
    let rows : List (List (Finset ℕ)) := [
    [∅],
    [{77491, 154981}, {77377, 154753}],
    [{1973, 1993, 44263}, {937, 2333, 2557, 18691}, {677, 1493, 5897, 19301}],
    [{9677, 38707}, {9521, 38083}],
    [{2081, 2861, 4517, 163991}, {1993, 3373, 3533, 154111}],
    [{1039, 8311}, {1033, 8263}],
    [{137, 313, 367, 479, 577, 1249}, {113, 373, 383, 433, 439, 1549}, {89, 139, 277, 557, 1237, 2153}],
    [{149, 2383}, {191, 199, 37993}, {163, 233, 37963}],
    [{349, 17393, 46027}, {229, 11393, 24443}],
    [{113, 167, 18839}, {107, 179, 19121}, {101, 191, 19259}],
    [{17, 23, 37, 5309, 5569}, {5, 143551, 1318841}, {3, 48821, 439357, 439421}],
    [{89, 103, 9103}, {79, 113, 8863}, {67, 131, 8713}],
    [{173, 373, 617, 809, 179471}, {241, 269, 389, 857, 147011}],
    [{61, 79, 4691}, {53, 83, 4271}],
    [{1033, 2213, 3373, 87811}],
    [{43, 59, 2281}, {37, 71, 2371}],
    [{17, 37, 61, 73, 109, 251, 293}, {5, 4337, 4441, 109717}, {3, 16249, 438467, 438979}],
    [{31, 43, 821}, {29, 41, 677}],
    [{5, 1609, 2879, 5209, 327881}, {3, 439, 887, 4801, 388369}],
    [{31, 47, 433}],
    [{41, 3727, 8273}],
    [{17, 137, 281}]]
    ∀ (e : Fin 22) m, Odd m →
      (¬ ∃ k : ℕ, 1 ≤ k ∧ (2^e.val*m).divisors.card+k.divisors.card =
        (2^e.val*m+k).divisors.card) →
      ∀ S ∈ rows[e.val]!, ∃ p ∈ S, p ∣ m := by
  intro rows e
  fin_cases e
  · exact layer0
  · exact layer1
  · exact layer2
  · exact layer3
  · exact layer4
  · exact layer5
  · exact layer6
  · exact layer7
  · exact layer8
  · exact layer9
  · exact layer10
  · exact layer11
  · exact layer12
  · exact layer13
  · exact layer14
  · exact layer15
  · exact layer16
  · exact layer17
  · exact layer18
  · exact layer19
  · exact layer20
  · exact layer21

open scoped Classical in
/-- In every initial interval at most one in 100,000 inputs can lack a witness. -/
theorem exceptional_count (X : ℕ) :
    100000 * ((Ioc 0 X).filter (fun n => ¬ ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n+k).divisors.card)).card ≤ X := by
  classical
  let rows : List (List (Finset ℕ)) := [
    [∅],
    [{77491, 154981}, {77377, 154753}],
    [{1973, 1993, 44263}, {937, 2333, 2557, 18691}, {677, 1493, 5897, 19301}],
    [{9677, 38707}, {9521, 38083}],
    [{2081, 2861, 4517, 163991}, {1993, 3373, 3533, 154111}],
    [{1039, 8311}, {1033, 8263}],
    [{137, 313, 367, 479, 577, 1249}, {113, 373, 383, 433, 439, 1549}, {89, 139, 277, 557, 1237, 2153}],
    [{149, 2383}, {191, 199, 37993}, {163, 233, 37963}],
    [{349, 17393, 46027}, {229, 11393, 24443}],
    [{113, 167, 18839}, {107, 179, 19121}, {101, 191, 19259}],
    [{17, 23, 37, 5309, 5569}, {5, 143551, 1318841}, {3, 48821, 439357, 439421}],
    [{89, 103, 9103}, {79, 113, 8863}, {67, 131, 8713}],
    [{173, 373, 617, 809, 179471}, {241, 269, 389, 857, 147011}],
    [{61, 79, 4691}, {53, 83, 4271}],
    [{1033, 2213, 3373, 87811}],
    [{43, 59, 2281}, {37, 71, 2371}],
    [{17, 37, 61, 73, 109, 251, 293}, {5, 4337, 4441, 109717}, {3, 16249, 438467, 438979}],
    [{31, 43, 821}, {29, 41, 677}],
    [{5, 1609, 2879, 5209, 327881}, {3, 439, 887, 4801, 388369}],
    [{31, 47, 433}],
    [{41, 3727, 8273}],
    [{17, 137, 281}]]
  let T (e : Fin 22) := rows[e.val]!
  let U := (Ioc 0 X).filter (fun n => ¬ ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n+k).divisors.card)
  have certificate := countLayers T X U (filter_subset _ _)
    (fun e m hm hn => checkedRows e m hm (mem_filter.mp hn).2)
    (by dsimp only [T, rows]; decide +kernel) (by dsimp only [T, rows]; decide +kernel)
  have numeric : (100000 : ℚ) * U.card ≤ X := by linarith
  exact_mod_cast numeric

/-- The integer bound gives a complete initial interval. -/
theorem initial_segment (n : ℕ) (hn : 1 ≤ n) (hmax : n < 100000) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n+k).divisors.card := by
  classical
  by_contra bad
  let U := (Ioc 0 n).filter (fun x => ¬ ∃ k : ℕ, 1 ≤ k ∧
    x.divisors.card + k.divisors.card = (x+k).divisors.card)
  have member : n ∈ U := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn, le_rfl⟩, bad⟩
  have pos : 0 < U.card := card_pos.mpr ⟨n, member⟩
  have bound : 100000 * U.card ≤ n := exceptional_count n
  omega

/-- The high 2-adic tail. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → 2^22 ∣ n → ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n+k).divisors.card

/-- In the other layers it suffices to handle multipliers sharing a prime
    with every displayed support. The empty support in row zero rules out
    odd inputs altogether. -/
def H2 : Prop :=
  let rows : List (List (Finset ℕ)) := [
    [∅],
    [{77491, 154981}, {77377, 154753}],
    [{1973, 1993, 44263}, {937, 2333, 2557, 18691}, {677, 1493, 5897, 19301}],
    [{9677, 38707}, {9521, 38083}],
    [{2081, 2861, 4517, 163991}, {1993, 3373, 3533, 154111}],
    [{1039, 8311}, {1033, 8263}],
    [{137, 313, 367, 479, 577, 1249}, {113, 373, 383, 433, 439, 1549}, {89, 139, 277, 557, 1237, 2153}],
    [{149, 2383}, {191, 199, 37993}, {163, 233, 37963}],
    [{349, 17393, 46027}, {229, 11393, 24443}],
    [{113, 167, 18839}, {107, 179, 19121}, {101, 191, 19259}],
    [{17, 23, 37, 5309, 5569}, {5, 143551, 1318841}, {3, 48821, 439357, 439421}],
    [{89, 103, 9103}, {79, 113, 8863}, {67, 131, 8713}],
    [{173, 373, 617, 809, 179471}, {241, 269, 389, 857, 147011}],
    [{61, 79, 4691}, {53, 83, 4271}],
    [{1033, 2213, 3373, 87811}],
    [{43, 59, 2281}, {37, 71, 2371}],
    [{17, 37, 61, 73, 109, 251, 293}, {5, 4337, 4441, 109717}, {3, 16249, 438467, 438979}],
    [{31, 43, 821}, {29, 41, 677}],
    [{5, 1609, 2879, 5209, 327881}, {3, 439, 887, 4801, 388369}],
    [{31, 47, 433}],
    [{41, 3727, 8273}],
    [{17, 137, 281}]]
  ∀ (e : Fin 22) (m : ℕ), Odd m →
    (∀ S ∈ rows[e.val]!, ∃ p ∈ S, p ∣ m) →
    ∃ k : ℕ, 1 ≤ k ∧ (2^e.val*m).divisors.card + k.divisors.card =
      (2^e.val*m+k).divisors.card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085044.main := by
  intro tail sparse n hn
  obtain ⟨e,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  by_cases he : e < 22
  · by_contra bad
    exact bad (sparse ⟨e,he⟩ m hm (checkedRows ⟨e,he⟩ m hm bad))
  · exact tail _ hn (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 22 ≤ e)) m)

end OMA.R_oeis_a085044_R2
