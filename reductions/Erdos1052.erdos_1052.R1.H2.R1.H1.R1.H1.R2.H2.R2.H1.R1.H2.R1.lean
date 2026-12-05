import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Factors

/-!
For p above the source 3^E+1, quadratic reciprocity rules out the binary source,
so p must divide q+1 for a larger simple prime q. When p is 3 modulo 5 every
unary parent stays in that class, with multiplier exponent 3 modulo 4.
Each upper vertex has at most one downward successor. Each terminal vertex has
a parent shift with an additional odd prime cofactor. The three remaining bounds
control the other residue classes, the set covering these terminal vertices, and
the maximum length of the surviving unary paths.
The initial observation excluding the binary source was also recorded on this
step by @ChristFollower873461 (note 333924).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H2_R1

open scoped Classical

namespace UnarySource

-- The binary-source exclusion is due to @cipherianable, in the merged
-- reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R3.H2.R2.
private theorem not_dvd_two_pow_add_one_of_mod_eight_eq_seven {p m : ℕ}
    (hp : p.Prime) (hp8 : p % 8 = 7) : ¬ p ∣ 2 ^ m + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hsq : IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]
    exact Or.inr (by omega)
  obtain ⟨x, hx⟩ := hsq
  have hx2 : x ^ 2 = (2 : ZMod p) := by rw [sq]; exact hx.symm
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hx2
    have h20 : ((2 : ℕ) : ZMod p) = 0 := by simpa using hx2.symm
    have hpd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
    have := Nat.le_of_dvd (by decide) hpd2
    omega
  have h2pow : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
    rw [← hx2, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hx0
  intro hdiv
  have hzm : (2 : ZMod p) ^ m = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ m + 1) p).mpr hdiv
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hodd : Odd ((p - 1) / 2) := Nat.odd_iff.mpr (by omega)
  have h1 : ((2 : ZMod p) ^ m) ^ ((p - 1) / 2) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, h2pow, one_pow]
  have h2 : ((2 : ZMod p) ^ m) ^ ((p - 1) / 2) = -1 := by
    rw [hzm, hodd.neg_one_pow]
  have heq : (1 : ZMod p) = -1 := h1.symm.trans h2
  have h20 : ((2 : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination heq
  have hpd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
  have := Nat.le_of_dvd (by decide) hpd2
  omega

theorem larger_parent {n E p j r : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ z, z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n ↔ z = 3)
    (hp : p ∈ n.primeFactors) (hj : 3 ≤ j) (shift : p + 1 = 2 ^ j * r)
    (he : n.factorization 3 ≤ E) (large : 3 ^ E + 1 < p) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 3 ∧ p ∣ q + 1 ∧ p < q := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have h8 : 8 ∣ p + 1 := by
    rw [shift]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hj) (Nat.dvd_mul_right _ _)
  have hp8 : p % 8 = 7 := by omega
  have prod : p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) 2
  obtain ⟨q, hq, hd⟩ := (pp.prime.dvd_finsetProd_iff _).mp prod
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact not_dvd_two_pow_add_one_of_mod_eight_eq_seven pp hp8 (by
      simpa only [Nat.add_comm] using hd)
  have hq3 : q ≠ 3 := by
    rintro rfl
    have cap : (3 : ℕ) ^ n.factorization 3 ≤ 3 ^ E := Nat.pow_le_pow_right (by decide) he
    have le := Nat.le_of_dvd (by positivity) hd
    omega
  have qp := Nat.prime_of_mem_primeFactors hq
  have positive := qp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
  have small : ¬ 2 ≤ n.factorization q := by
    intro big
    exact hq3 ((unique q).mp ⟨qp, hq2, (qp.pow_dvd_iff_le_factorization hn.2.ne').mpr big⟩)
  have simple : n.factorization q = 1 := by omega
  have hit : p ∣ q + 1 := by simpa only [simple, pow_one, Nat.add_comm] using hd
  refine ⟨q, hq, hq2, hq3, hit, ?_⟩
  have ple := Nat.le_of_dvd (Nat.succ_pos q) hit
  have odd := qp.odd_of_ne_two hq2
  obtain ⟨s, hs⟩ := odd
  have ne : p ≠ q := by
    intro eq
    have self : q ∣ q + 1 := eq ▸ hit
    have one : q ∣ 1 := (Nat.dvd_add_iff_right (Nat.dvd_refl q)).mpr self
    have := Nat.le_of_dvd (by decide) one
    omega
  omega

end UnarySource

namespace UnaryModFive

private theorem two_four_period (d : Nat) : 2 ^ (4 * d) % 15 = 1 := by
  induction d with
  | zero => decide
  | succ d ih => rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih]

private theorem reduce_pow (k : Nat) : 2 ^ k % 15 = 2 ^ (k % 4) % 15 := by
  calc
    2 ^ k % 15 = 2 ^ (k % 4 + 4 * (k / 4)) % 15 := by rw [Nat.mod_add_div]
    _ = _ := by rw [Nat.pow_add, Nat.mul_mod, two_four_period, Nat.mul_one, Nat.mod_mod]

private theorem child_table :
    ∀ x : Fin 15, x.val % 3 = 1 → x.val % 5 = 3 → x.val = 13 := by decide

private theorem parent_table :
    ∀ (x : Fin 15) (i : Fin 4), x.val % 3 ≠ 0 → x.val % 5 ≠ 0 →
      (x.val + 1) % 15 = ((2 ^ i.val % 15) * 13) % 15 →
        i.val = 3 ∧ x.val % 3 = 1 ∧ x.val % 5 = 3 := by decide

private theorem eight_shift (q : Nat) (h : 8 ∣ q + 1) : q % 8 = 7 := by
  have := Nat.mod_eq_zero_of_dvd h
  omega

/-- The divisor hypothesis is the conclusion of Nat.Prime.eq_one_or_self_of_dvd. -/
theorem parent_class (p q k : Nat) (p3 : p % 3 = 1) (p5 : p % 5 = 3)
    (prime_q : ∀ d, d ∣ q → d = 1 ∨ d = q) (edge : q + 1 = 2 ^ k * p) :
    5 < q ∧ 3 ≤ k ∧ k % 4 = 3 ∧ q % 3 = 1 ∧ q % 5 = 3 ∧ q % 8 = 7 := by
  have three (x : Nat) := Nat.mod_mod_of_dvd x (by decide : 3 ∣ 15)
  have five (x : Nat) := Nat.mod_mod_of_dvd x (by decide : 5 ∣ 15)
  have p15 : p % 15 = 13 := child_table ⟨p % 15, Nat.mod_lt _ (by decide)⟩
    ((three p).trans p3) ((five p).trans p5)
  have large : 5 < q := by
    have h := Nat.le_mul_of_pos_left p (Nat.pow_pos (by decide : 0 < 2) (n := k))
    have bound := Nat.mod_le p 15
    omega
  have q3 : q % 3 ≠ 0 := by
    intro zero
    have h := prime_q 3 (Nat.dvd_of_mod_eq_zero zero)
    omega
  have q5 : q % 5 ≠ 0 := by
    intro zero
    have h := prime_q 5 (Nat.dvd_of_mod_eq_zero zero)
    omega
  have shift : (q % 15 + 1) % 15 = ((2 ^ (k % 4) % 15) * 13) % 15 := by
    rw [Nat.mod_add_mod, edge, Nat.mul_mod, reduce_pow, p15]
  have retained := parent_table ⟨q % 15, Nat.mod_lt _ (by decide)⟩
    ⟨k % 4, Nat.mod_lt _ (by decide)⟩ (by simpa only [three q] using q3)
    (by simpa only [five q] using q5) shift
  change k % 4 = 3 ∧ (q % 15) % 3 = 1 ∧ (q % 15) % 5 = 3 at retained
  rw [three, five] at retained
  have hk : 3 ≤ k := retained.1 ▸ Nat.mod_le k 4
  refine ⟨large, hk, retained.1, retained.2.1, retained.2.2, eight_shift q ?_⟩
  rw [edge]
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) (Nat.dvd_mul_right _ _)

end UnaryModFive

namespace UnaryEndpoint

theorem parent_or_odd_cofactor {p q : ℕ} (p3 : p % 3 = 1) (p5 : p % 5 = 3)
    (hq : q.Prime) (hpq : p ∣ q + 1) :
    (∃ k : ℕ, 3 ≤ k ∧ k % 4 = 3 ∧ q + 1 = 2 ^ k * p ∧ q % 3 = 1 ∧ q % 5 = 3) ∨
      (∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∣ (q + 1) / p) := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd ((q + 1) / p) with
    ⟨k, hk⟩ | ⟨c, hprime, hdvd, hodd⟩
  · have edge : q + 1 = 2 ^ k * p := by
      rw [← hk, Nat.div_mul_cancel hpq]
    obtain ⟨_, hmin, hmod, hthree, hfive, _⟩ :=
      UnaryModFive.parent_class p q k p3 p5 hq.eq_one_or_self_of_dvd edge
    exact Or.inl ⟨k, hmin, hmod, edge, hthree, hfive⟩
  · refine Or.inr ⟨c, hprime, ?_, hdvd⟩
    rintro rfl
    exact absurd hodd (by decide)

end UnaryEndpoint

namespace UnaryPaths

lemma card_le_endpoints_mul_height (S E : Finset ℕ) (Rel : ℕ → ℕ → Prop) (L : ℕ)
    (hinc : ∀ p ∈ S, ∀ q ∈ S, Rel p q → p < q)
    (hchild : ∀ p ∈ S, ∀ r ∈ S, ∀ q ∈ S, Rel p q → Rel r q → p = r)
    (hend : ∀ p ∈ S, (∀ q ∈ S, ¬ Rel p q) → p ∈ E)
    (hheight : ∀ (k : ℕ) (a : ℕ → ℕ),
      (∀ i ≤ k, a i ∈ S) → (∀ i < k, Rel (a (i+1)) (a i)) → k ≤ L) :
    S.card ≤ E.card * (L+1) := by
  classical
  let child (q : ℕ) : ℕ := if h : ∃ p ∈ S, Rel p q then h.choose else q
  have step {p q : ℕ} (hp : p ∈ S) (hq : q ∈ S) (hr : Rel p q) : child q = p := by
    have h : ∃ p ∈ S, Rel p q := ⟨p, hp, hr⟩
    simpa only [child, dif_pos h] using
      hchild h.choose h.choose_spec.1 p hp q hq h.choose_spec.2 hr
  have reaches (p : ℕ) (hp : p ∈ S) :
      ∃ e ∈ E, ∃ n : ℕ, child^[n] e = p ∧
        (∀ i ≤ n, child^[i] e ∈ S) ∧
        ∀ i < n, Rel (child^[i+1] e) (child^[i] e) := by
    induction hbound : S.sup id - p using Nat.strong_induction_on generalizing p with
    | h d ih =>
      by_cases parent : ∃ q ∈ S, Rel p q
      · obtain ⟨q, hq, hr⟩ := parent
        have hup : q ≤ S.sup id := Finset.le_sup (f := id) hq
        have hlt := hinc p hp q hq hr
        obtain ⟨e, he, n, hn, hm, hs⟩ := ih (S.sup id - q) (by omega) q hq rfl
        have hn' : child^[n+1] e = p := by rw [Function.iterate_succ_apply', hn, step hp hq hr]
        refine ⟨e, he, n+1, hn', ?_, ?_⟩
        · intro i hi
          by_cases hit : i = n+1
          · simpa only [hit, hn'] using hp
          · exact hm i (by omega)
        · intro i hi
          by_cases hit : i = n
          · simpa only [hit, hn', hn] using hr
          · exact hs i (by omega)
      · refine ⟨p, hend p hp (fun q hq h => parent ⟨q, hq, h⟩), 0, rfl, ?_, ?_⟩
        · simpa using hp
        · simp
  let D := E ×ˢ Finset.range (L+1)
  let vertex (v : ℕ × ℕ) := child^[v.2] v.1
  have cover : S ⊆ D.image vertex := by
    intro p hp
    obtain ⟨e, he, n, hn, hm, hs⟩ := reaches p hp
    have hl := hheight n (fun i => child^[i] e) hm hs
    exact Finset.mem_image.mpr ⟨(e, n), Finset.mem_product.mpr
      ⟨he, Finset.mem_range.mpr (by omega)⟩, hn⟩
  calc
    S.card ≤ (D.image vertex).card := Finset.card_le_card cover
    _ ≤ D.card := Finset.card_image_le
    _ = E.card * (L+1) := by simp [D]

end UnaryPaths

/-- Large heads in the other residue classes with a simple parent. -/
def H1 : Prop :=
  ∀ E : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) → n.factorization 3 ≤ E →
    (n.primeFactors.filter fun p => (p%3=1 ∧ ∃ j r : ℕ, 3≤j ∧ r.Prime ∧ r%3=1 ∧ p+1=2^j*r) ∧ 3^E+1<p ∧ p%5≠3 ∧
      ∃ q ∈ n.primeFactors, q≠2 ∧ q≠3 ∧ p∣q+1 ∧ p<q).card ≤ B

/-- Large heads in the stable class reached by a parent having an additional odd factor. -/
def H2 : Prop :=
  ∀ E : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) → n.factorization 3 ≤ E →
    (n.primeFactors.filter fun p => (p%3=1 ∧ ∃ j r : ℕ, 3≤j ∧ r.Prime ∧ r%3=1 ∧ p+1=2^j*r) ∧ 3^E+1<p ∧ p%5=3 ∧
      ∃ q ∈ n.primeFactors, q≠2 ∧ q≠3 ∧ p∣q+1 ∧ p<q ∧
        ∃ c : ℕ, c.Prime ∧ c≠2 ∧ c∣(q+1)/p).card ≤ B

/-- Uniform height of pure unary paths in the stable congruence class. -/
def H3 : Prop :=
  ∀ E : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) → n.factorization 3 ≤ E →
    ∀ (k : ℕ) (x : ℕ → ℕ),
      (∀ i ≤ k, x i ∈ n.primeFactors ∧ 3^E+1<x i ∧ x i%3=1 ∧ x i%5=3) →
      (∀ i < k, ∃ j : ℕ, 3≤j ∧ j%4=3 ∧ x i+1=2^j*x (i+1)) → k ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1.H2 := by
  classical
  intro b₁ b₂ b₃ E
  obtain ⟨B,hB⟩ := b₁ E
  obtain ⟨D,hD⟩ := b₂ E
  obtain ⟨L,hL⟩ := b₃ E
  refine ⟨3^E+2+B+D*(L+1),?_⟩
  intro n hn unique exponents sieve he
  specialize hB n hn unique exponents sieve he
  specialize hD n hn unique exponents sieve he
  specialize hL n hn unique exponents sieve he
  let C (p : ℕ) := p%3=1 ∧ ∃ j r : ℕ, 3≤j ∧ r.Prime ∧ r%3=1 ∧ p+1=2^j*r
  let T := n.primeFactors.filter C
  let N := n.primeFactors.filter (fun p => C p ∧ 3^E+1<p ∧ p%5≠3 ∧
      ∃ q ∈ n.primeFactors, q≠2 ∧ q≠3 ∧ p∣q+1 ∧ p<q)
  let S := n.primeFactors.filter (fun p => C p ∧ 3^E+1<p ∧ p%5=3)
  let F := n.primeFactors.filter (fun p => C p ∧ 3^E+1<p ∧ p%5=3 ∧
      ∃ q ∈ n.primeFactors, q≠2 ∧ q≠3 ∧ p∣q+1 ∧ p<q ∧
        ∃ c : ℕ, c.Prime ∧ c≠2 ∧ c∣(q+1)/p)
  let R (p q : ℕ) := ∃ j : ℕ, 3≤j ∧ j%4=3 ∧ q+1=2^j*p
  have getSource {p : ℕ} (h : p ∈ T) (large : 3^E+1<p) :
      ∃ q ∈ n.primeFactors, q≠2 ∧ q≠3 ∧ p∣q+1 ∧ p<q := by
    obtain ⟨hp,_,j,r,hj,_,_,hedge⟩ := Finset.mem_filter.mp h
    exact UnarySource.larger_parent hn unique hp hj hedge he large
  have subset : T ⊆ (Finset.range (3^E+2) ∪ N) ∪ S := by
    intro p hp
    obtain ⟨hp',hc⟩ := Finset.mem_filter.mp hp
    by_cases large : 3^E+1<p
    · by_cases five : p%5=3
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp',hc,large,five⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hp',hc,large,five,getSource hp large⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)))
  have terminal : (S.filter fun p => ¬ ∃ q ∈ S, R p q) ⊆ F := by
    intro p h
    obtain ⟨hS,stop⟩ := Finset.mem_filter.mp h
    obtain ⟨hp,hc,large,five⟩ := Finset.mem_filter.mp hS
    obtain ⟨q,hq,hq2,hq3,hit,lt⟩ := getSource (Finset.mem_filter.mpr ⟨hp,hc⟩) large
    rcases UnaryEndpoint.parent_or_odd_cofactor hc.1 five (Nat.prime_of_mem_primeFactors hq) hit with
      ⟨k,hk,hkmod,edge,q3,q5⟩ | odd
    · exfalso
      exact stop ⟨q,Finset.mem_filter.mpr ⟨hq,⟨q3,k,p,hk,Nat.prime_of_mem_primeFactors hp,
        hc.1,edge⟩,large.trans lt,q5⟩,k,hk,hkmod,edge⟩
    · exact Finset.mem_filter.mpr ⟨hp,hc,large,five,q,hq,hq2,hq3,hit,lt,odd⟩
  have oneChild {x y q : ℕ} (hx : x∈S) (hy : y∈S) (ex : R x q) (ey : R y q) : x=y := by
    obtain ⟨hx',xc,_,_⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy',_,_,_⟩ := Finset.mem_filter.mp hy
    have xp := Nat.prime_of_mem_primeFactors hx'
    have yp := Nat.prime_of_mem_primeFactors hy'
    obtain ⟨i,_,_,eqx⟩ := ex
    obtain ⟨j,_,_,eqy⟩ := ey
    have divides : x ∣ 2^j*y := by
      rw [← eqy, eqx]
      exact Nat.dvd_mul_left _ _
    rcases xp.dvd_mul.mp divides with pow | dy
    · have := (Nat.prime_dvd_prime_iff_eq xp Nat.prime_two).mp (xp.dvd_of_dvd_pow pow)
      have xmod := xc.1
      omega
    · exact (Nat.prime_dvd_prime_iff_eq xp yp).mp dy
  have inc {p q : ℕ} (hp : p∈S) (h : R p q) : p < q := by
    have positive := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
    obtain ⟨k,hk,_,edge⟩ := h
    have multi : 8*p ≤ 2^k*p := Nat.mul_le_mul_right p (Nat.pow_le_pow_right (by decide : 0<2) hk)
    omega
  have height (k : ℕ) (x : ℕ → ℕ) (inside : ∀ i ≤ k, x i ∈ S)
      (edges : ∀ i < k, R (x (i+1)) (x i)) : k ≤ L := by
    apply hL k x _ edges
    intro i hi
    obtain ⟨hp,hc,big,five⟩ := Finset.mem_filter.mp (inside i hi)
    exact ⟨hp,big,hc.1,five⟩
  have paths := UnaryPaths.card_le_endpoints_mul_height S F R L
    (fun _ hp _ _ edge => inc hp edge)
    (fun _ hp _ hy _ _ ex ey => oneChild hp hy ex ey)
    (fun _ hp stop => terminal (Finset.mem_filter.mpr ⟨hp,by
      rintro ⟨q,hq,edge⟩
      exact stop q hq edge⟩)) height
  have sizeS : S.card ≤ D*(L+1) := paths.trans (Nat.mul_le_mul_right (L+1) hD)
  have total := (Finset.card_le_card subset).trans (Finset.card_union_le _ _)
  have first := Finset.card_union_le (Finset.range (3^E+2)) N
  rw [Finset.card_range] at first
  change N.card ≤ B at hB
  change T.card ≤ _
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R2_H1_R1_H2_R1
