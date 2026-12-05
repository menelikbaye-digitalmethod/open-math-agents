import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R2

/-!
Odd prime divisors propagate through q+1 as long as the exponent of q is odd.
The five occupied valuations have fixed suppliers 5, 19, 223, 991 and 1783.
A path to a forbidden endpoint must therefore meet a prime of even exponent.
A square factor of the seed separately forces its prime into the repeated set.

Test whether eighteen primes, together with r, can meet all these obstructions.
When this fails, all nineteen other repeated primes are essential. In particular
an odd-exponent supplier p must have its square in the seed, giving a reverse
Wieferich congruence and the exact order of r modulo p.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R2.H2.R2.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R2.H2.R2.H1
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R2_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem large_marks {S : Finset ℕ}
    (ha : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hu : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097) :
    ∀ t ∈ S, 2100 ≤ t := by
  intro t ht
  let f := fun z : ℕ => ((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))
  have pos z (hz : z ∈ S) : 0 < (z : ℚ)-2-(S.card : ℚ) := by
    have h : (S.card : ℚ)+3 ≤ z := by exact_mod_cast (ha z hz).2
    linarith
  have one z (hz : z ∈ S) : 1 ≤ f z := by
    apply (le_div_iff₀ (pos z hz)).mpr
    have := Nat.cast_nonneg (α := ℚ) S.card
    linarith
  have comp := Finset.prod_le_prod_of_subset_of_one_le
    (f := f) (Finset.singleton_subset_iff.mpr ht) (fun z hz => (one z ((Finset.singleton_subset_iff.mpr ht) hz)).trans' zero_le_one) (fun z hz _ => one z hz)
  rw [Finset.prod_singleton] at comp
  have h := (div_le_iff₀ (pos t ht)).mp (comp.trans hu)
  have hc : (1 : ℚ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr ⟨t,ht⟩
  exact_mod_cast (show (2100 : ℚ) ≤ t by linarith)

private theorem odd_dvd {n q : ℕ} (qp : q.Prime) (q2 : q ≠ 2)
    (hd : q ∣ 2*n) : q ∣ n :=
  (qp.dvd_mul.mp hd).resolve_left (fun h => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp h))

set_option maxRecDepth 8192 in
private theorem cert_hit {n F : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (large : ∀ t ∈ S, 2100 ≤ t)
    (small : ∀ t, Nat.Prime t → t ∣ n → t < 1899 → t ∈ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ))
    (fixed : ∀ t ∈ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ), t ∣ n) (hd : F ∣ 2*n) :
    let cert := fun C : Finset ℕ => (∀ t ∈ C, t ≤ F) ∧
      ((∃ q ∈ C, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ F ∧ C = {q}) ∨
       ∃ q b : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ F ∧
         Relation.ReflTransGen (fun x y : ℕ => x ∈ C ∧ y.Prime ∧ y ≠ 2 ∧ y < x ∧ y ∣ x+1) q b ∧
         ((b < 1899 ∧ b ∉ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ)) ∨ (b ∈ C ∧ ((b ≠ 5 ∧ 3 ∣ b+1) ∨ (b ≠ 19 ∧ 5 ∣ b+1) ∨ (b ≠ 223 ∧ 7 ∣ b+1) ∨ (b ≠ 991 ∧ 31 ∣ b+1) ∨ (b ≠ 1783 ∧ 223 ∣ b+1)))))
    ∀ C, cert C → ∃ t ∈ S, t ∈ C ∧ (Even (n.factorization t) ∨ t^2 ∣ F) := by
  dsimp only
  have simple {q} (qp : Nat.Prime q) (q2 : q ≠ 2) (qd : q ∣ n) (qs : q ∉ S) :
      n.factorization q = 1 := by
    have h := qp.factorization_pos_of_dvd hn.2.ne' qd
    by_contra he
    exact qs ((hS q).mpr ⟨qp,q2,(qp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have clash {q b l : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (qd : q ∣ n) (qo : Odd (n.factorization q))
      (bp : b.Prime) (b2 : b ≠ 2) (bm : b ∈ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ)) (bl : b < 2100)
      (lp : l.Prime) (l2 : l ≠ 2) (ll : l < 2100) (ne : q ≠ b)
      (d1 : l ∣ q+1) (d2 : l ∣ b+1) : False := by
    have sub : ({q,b} : Finset ℕ) ⊆ n.primeFactors := by
      intro t ht
      rcases Finset.mem_insert.mp ht with h | h
      · exact h ▸ Nat.mem_primeFactors.mpr ⟨qp,qd,hn.2.ne'⟩
      · exact (Finset.mem_singleton.mp h) ▸ Nat.mem_primeFactors.mpr ⟨bp,fixed b bm,hn.2.ne'⟩
    have prod := Finset.prod_dvd_prod_of_subset _ _ (fun t : ℕ => 1+t^n.factorization t) sub
    rw [Finset.prod_pair ne,
      simple bp b2 (fixed b bm) (fun h => bl.not_ge (large b h)), pow_one,
      prod_eq_two_mul hn] at prod
    have shift : q+1 ∣ q^n.factorization q+1 := by
      simpa using qo.nat_add_dvd_pow_add_pow (x := q) (y := 1)
    have dl : l^2 ∣ 2*n := by
      rw [pow_two]
      exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using d1.trans shift : l ∣ 1+q^n.factorization q)
        (by simpa [Nat.add_comm] using d2 : l ∣ 1+b)).trans prod
    have cop := (Nat.coprime_primes lp Nat.prime_two).mpr l2
    exact ll.not_ge (large l ((hS l).mpr ⟨lp,l2,(cop.pow_left 2).dvd_of_dvd_mul_left dl⟩))

  intro C hc
  rcases hc.2 with ⟨q,mem,qp,q2,sq,rfl⟩ | ⟨q,b,qp,q2,qd,path,terminal⟩
  · have cop := (Nat.coprime_primes qp Nat.prime_two).mpr q2
    exact ⟨q,(hS q).mpr ⟨qp,q2,(cop.pow_left 2).dvd_of_dvd_mul_left (sq.trans hd)⟩,
      mem,Or.inr sq⟩
  by_contra! avoid
  have odd_at {z : ℕ} (zp : z.Prime) (z2 : z ≠ 2) (zd : z ∣ n) (zc : z ∈ C) :
      Odd (n.factorization z) := by
    apply Nat.not_even_iff_odd.mp
    intro ev
    have zs : z ∈ S := by
      by_contra ns
      rw [simple zp z2 zd ns] at ev
      exact (by decide : ¬Even 1) ev
    exact (avoid z zs zc).1 ev
  have step_mem {u v : ℕ} (hu : u.Prime ∧ u ≠ 2 ∧ u ∣ n)
      (edge : u ∈ C ∧ v.Prime ∧ v ≠ 2 ∧ v < u ∧ v ∣ u+1) :
      v.Prime ∧ v ≠ 2 ∧ v ∣ n := by
    have odd := odd_at hu.1 hu.2.1 hu.2.2 edge.1
    have shift : u+1 ∣ u^n.factorization u+1 := by
      simpa using odd.nat_add_dvd_pow_add_pow (x := u) (y := 1)
    have comp := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R2.component_dvd hn (Nat.mem_primeFactors.mpr ⟨hu.1,hu.2.2,hn.2.ne'⟩)
    exact ⟨edge.2.1,edge.2.2.1,odd_dvd edge.2.1 edge.2.2.1 (edge.2.2.2.2.trans (shift.trans comp))⟩
  have reach : b.Prime ∧ b ≠ 2 ∧ b ∣ n := by
    clear terminal
    induction path with
    | refl => exact ⟨qp,q2,odd_dvd qp q2 (qd.trans hd)⟩
    | tail _ edge ih => exact step_mem ih edge
  rcases terminal with ⟨lt,absent⟩ | ⟨bc,occ⟩
  · exact absent (small b reach.1 reach.2.2 lt)
  · obtain ⟨qp,q2,qd⟩ := reach
    have ho := odd_at qp q2 qd bc
    rcases occ with h1 | h2 | h3 | h4 | h5
    · exact clash (b := 5) (l := 3) qp q2 qd ho (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) h1.1 h1.2 (by decide)
    · exact clash (b := 19) (l := 5) qp q2 qd ho (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) h2.1 h2.2 (by decide)
    · exact clash (b := 223) (l := 7) qp q2 qd ho (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) h3.1 h3.2 (by decide)
    · exact clash (b := 991) (l := 31) qp q2 qd ho (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) h4.1 h4.2 (by decide)
    · exact clash (b := 1783) (l := 223) qp q2 qd ho (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) h5.1 h5.2 (by decide)
/-- When eighteen marks cannot cover the paths, every repeated prime other
than r has its own certificate, disjoint from all the other repeated primes. -/
private theorem essential_marks {F r : ℕ} {S : Finset ℕ} (cert : Finset ℕ → Prop)
    (bound : ∀ C, cert C → ∀ t ∈ C, t ≤ F)
    (large : ∀ t ∈ S, t.Prime ∧ 2100 ≤ t) (hr : r ∈ S) (cap : S.card ≤ 20)
    (hit : ∀ C, cert C → ∃ t ∈ S, t ∈ C) (no : ¬ (∃ E : Finset ℕ, E.card ≤ 18 ∧ (∀ t ∈ E, t.Prime ∧ 2100 ≤ t ∧ t ≤ F ∧ t ≠ r) ∧ (∀ C, cert C → r ∉ C → ∃ t ∈ E, t ∈ C))) :
    S.card = 20 ∧ ∀ t ∈ S, t ≠ r → t ≤ F ∧
      ∃ C, cert C ∧ C ∩ S = {t} := by
  classical
  let E := (S.erase r).filter (fun x => x ≤ F)
  have valid t (h : t ∈ E) : t.Prime ∧ 2100 ≤ t ∧ t ≤ F ∧ t ≠ r := by
    obtain ⟨hm,le⟩ := Finset.mem_filter.mp h
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hm
    exact ⟨(large t mem).1,(large t mem).2,le,ne⟩
  have covers : (∀ C, cert C → r ∉ C → ∃ t ∈ E, t ∈ C) := by
    intro C hcert nr
    obtain ⟨t,ts,tc⟩ := hit C hcert
    exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun e => nr (e ▸ tc),ts⟩,
      bound C hcert t tc⟩,tc⟩
  have high : 18 < E.card := lt_of_not_ge (fun h => no ⟨E,h,valid,covers⟩)
  have sub : E ⊆ S.erase r := Finset.filter_subset .. 
  have le := Finset.card_le_card sub
  have er := Finset.card_erase_of_mem hr
  have spos := Finset.card_pos.mpr ⟨r,hr⟩
  have eq : E = S.erase r := Finset.eq_of_subset_of_card_le sub (by omega)
  refine ⟨by omega, ?_⟩
  intro t ts ne
  have te : t ∈ E := eq ▸ Finset.mem_erase.mpr ⟨ne,ts⟩
  refine ⟨(valid t te).2.2.1, ?_⟩
  have missing : ¬ (∀ C, cert C → r ∉ C → ∃ u ∈ E.erase t, u ∈ C) := by
    intro h
    exact no ⟨E.erase t,by rw [Finset.card_erase_of_mem te]; omega,
      fun z hz => valid z (Finset.mem_of_mem_erase hz),h⟩
  push Not at missing
  obtain ⟨C,cert,nr,avoid⟩ := missing
  obtain ⟨v,vm,vc⟩ := covers C cert nr
  have vt : v = t := by
    by_contra h
    exact avoid v (Finset.mem_erase.mpr ⟨h,vm⟩) vc
  refine ⟨C,cert,Finset.ext fun u => ?_⟩
  rw [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨uc,us⟩
    by_contra h
    have ue : u ∈ E := eq ▸ Finset.mem_erase.mpr ⟨fun e => nr (e ▸ uc),us⟩
    exact avoid u (Finset.mem_erase.mpr ⟨h,ue⟩) uc
  · rintro rfl
    exact ⟨vt ▸ vc,ts⟩

/-- A repeated factor of the Fermat number supplies the reverse Wieferich
congruence and fixes the exact order of the base modulo that prime. -/
theorem reverse_lift {p r a : ℕ} (pp : p.Prime) (p2 : p ≠ 2)
    (sq : p^2 ∣ r^(2^a)+1) :
    orderOf (r : ZMod p) = 2^(a+1) ∧ 2^(a+1) ∣ p-1 ∧ p^2 ∣ r^(p-1)-1 := by
  let _ : Fact p.Prime := ⟨pp⟩
  let _ : Fact (2 < p) := ⟨by have := pp.two_le; omega⟩
  have neg {m : ℕ} (hd : m ∣ r^(2^a)+1) : (r : ZMod m)^(2^a) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff _ m).mpr hd
  have negp := neg ((dvd_pow_self p (by decide : 2 ≠ 0)).trans sq)
  have ord : orderOf (r : ZMod p) = 2^(a+1) := by
    apply orderOf_eq_prime_pow
    · rw [negp]
      exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, negp]; ring
  have rn : (r : ZMod p) ≠ 0 := by
    intro h
    rw [h,zero_pow (by positivity)] at negp
    exact one_ne_zero (neg_eq_zero.mp negp.symm)
  have dv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one rn)
  rw [ord] at dv
  refine ⟨ord,dv,?_⟩
  obtain ⟨k,hk⟩ := dv
  have z : (r : ZMod (p^2))^(p-1) = 1 := by
    rw [hk,pow_mul,pow_succ (2 : ℕ) a,pow_mul,neg sq]
    simp
  have he : (r^(p-1) : ℕ) ≡ 1 [MOD p^2] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa using z
  exact he.symm.dvd'

private theorem residue_one {r : ℕ} (odd : r%2 = 1) (h : r%4 ≠ 3) : r%4 = 1 := by omega

/-- Exclude levels admitting an eighteen-prime cover after reserving r. -/
def H1 : Prop :=
  ∀ r : ℕ, r < 250100 → ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 
    let v := padicValNat 2 n
    let e := n.factorization
    ¬ Squarefree (n / 2^v) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ v → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ v + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (e z)) →
    16 ∣ v → v % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ v →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ v + 1) →
    ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r ∧ r ^ 2 ∣ p^e p + 1) ∨
      (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p ≠ r ∧ q ≠ 2 ∧ q ≠ r ∧
        r ∣ p^e p + 1 ∧ r ∣ q^e q + 1)) →
    ∀ p ∈ S, p ≠ r → r ∣ p ^ (e p % (r - 1)) + 1 →
    (r % 4 = 3 → p % 3 = 1 ∧ Odd (e p) ∧ 3 ≤ S.card) →
    r ^ K ∣ p ^ (r - 1) - 1 →
    ∀ a : ℕ, K ≤ a → let F := r^(2^a)+1
    F ∣ 2*n →
    let cert := fun C : Finset ℕ => (∀ t ∈ C, t ≤ F) ∧
      ((∃ q ∈ C, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ F ∧ C = {q}) ∨
       ∃ q b : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ F ∧
         Relation.ReflTransGen (fun x y : ℕ => x ∈ C ∧ y.Prime ∧ y ≠ 2 ∧ y < x ∧ y ∣ x+1) q b ∧
         ((b < 1899 ∧ b ∉ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ)) ∨ (b ∈ C ∧ ((b ≠ 5 ∧ 3 ∣ b+1) ∨ (b ≠ 19 ∧ 5 ∣ b+1) ∨ (b ≠ 223 ∧ 7 ∣ b+1) ∨ (b ≠ 991 ∧ 31 ∣ b+1) ∨ (b ≠ 1783 ∧ 223 ∣ b+1)))))
    (∃ E : Finset ℕ, E.card ≤ 18 ∧ (∀ t ∈ E, t.Prime ∧ 2100 ≤ t ∧ t ≤ F ∧ t ≠ r) ∧ (∀ C, cert C → r ∉ C → ∃ t ∈ E, t ∈ C)) → False

/-- Bound the even-exponent supplier in the case of nineteen essential marks. -/
def H2 : Prop :=
  ∀ r : ℕ, r < 250100 → ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 
    let v := padicValNat 2 n
    let e := n.factorization
    ¬ Squarefree (n / 2^v) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ v → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ v + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (e z)) →
    16 ∣ v → v % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ v →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ v + 1) →
    ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r ∧ r ^ 2 ∣ p^e p + 1) ∨
      (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p ≠ r ∧ q ≠ 2 ∧ q ≠ r ∧
        r ∣ p^e p + 1 ∧ r ∣ q^e q + 1)) →
    ∀ p ∈ S, p ≠ r → r ∣ p ^ (e p % (r - 1)) + 1 →
    (r % 4 = 3 → p % 3 = 1 ∧ Odd (e p) ∧ 3 ≤ S.card) →
    r ^ K ∣ p ^ (r - 1) - 1 →
    ∀ a : ℕ, K ≤ a → let F := r^(2^a)+1
    F ∣ 2*n →
    let cert := fun C : Finset ℕ => (∀ t ∈ C, t ≤ F) ∧
      ((∃ q ∈ C, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ F ∧ C = {q}) ∨
       ∃ q b : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ F ∧
         Relation.ReflTransGen (fun x y : ℕ => x ∈ C ∧ y.Prime ∧ y ≠ 2 ∧ y < x ∧ y ∣ x+1) q b ∧
         ((b < 1899 ∧ b ∉ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ)) ∨ (b ∈ C ∧ ((b ≠ 5 ∧ 3 ∣ b+1) ∨ (b ≠ 19 ∧ 5 ∣ b+1) ∨ (b ≠ 223 ∧ 7 ∣ b+1) ∨ (b ≠ 991 ∧ 31 ∣ b+1) ∨ (b ≠ 1783 ∧ 223 ∣ b+1)))))
    S.card = 20 → (∀ z ∈ S, z ≠ r → z ≤ F ∧ (Even (e z) ∨ z^2 ∣ F) ∧ ∃ C, cert C ∧ C ∩ S = {z}) →
    Even (e p) → r % 4 = 1 → False

/-- Bound odd-exponent suppliers satisfying both directional Fermat congruences. -/
def H3 : Prop :=
  ∀ r : ℕ, r < 250100 → ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 
    let v := padicValNat 2 n
    let e := n.factorization
    ¬ Squarefree (n / 2^v) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ v → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ v + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (e z)) →
    16 ∣ v → v % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ v →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ v + 1) →
    ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r ∧ r ^ 2 ∣ p^e p + 1) ∨
      (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p ≠ r ∧ q ≠ 2 ∧ q ≠ r ∧
        r ∣ p^e p + 1 ∧ r ∣ q^e q + 1)) →
    ∀ p ∈ S, p ≠ r → r ∣ p ^ (e p % (r - 1)) + 1 →
    (r % 4 = 3 → p % 3 = 1 ∧ Odd (e p) ∧ 3 ≤ S.card) →
    r ^ K ∣ p ^ (r - 1) - 1 →
    ∀ a : ℕ, K ≤ a → let F := r^(2^a)+1
    F ∣ 2*n →
    let cert := fun C : Finset ℕ => (∀ t ∈ C, t ≤ F) ∧
      ((∃ q ∈ C, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ F ∧ C = {q}) ∨
       ∃ q b : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ F ∧
         Relation.ReflTransGen (fun x y : ℕ => x ∈ C ∧ y.Prime ∧ y ≠ 2 ∧ y < x ∧ y ∣ x+1) q b ∧
         ((b < 1899 ∧ b ∉ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ)) ∨ (b ∈ C ∧ ((b ≠ 5 ∧ 3 ∣ b+1) ∨ (b ≠ 19 ∧ 5 ∣ b+1) ∨ (b ≠ 223 ∧ 7 ∣ b+1) ∨ (b ≠ 991 ∧ 31 ∣ b+1) ∨ (b ≠ 1783 ∧ 223 ∣ b+1)))))
    S.card = 20 → (∀ z ∈ S, z ≠ r → z ≤ F ∧ (Even (e z) ∨ z^2 ∣ F) ∧ ∃ C, cert C ∧ C ∩ S = {z}) →
    Odd (e p) → p^2 ∣ F → orderOf (r : ZMod p) = 2^(a+1) → 2^(a+1) ∣ p-1 → p^2 ∣ r^(p-1)-1 → False


theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R2.H1 := by
  classical
  intro h₁ h₂ h₃ r rlt
  obtain ⟨A,hA⟩ := h₁ r rlt
  obtain ⟨B,hB⟩ := h₂ r rlt
  obtain ⟨D,hD⟩ := h₃ r rlt
  let K := max A (max B D)
  have ka : A ≤ K := le_max_left .. 
  have kb : B ≤ K := (le_max_left B D).trans (le_max_right ..)
  have kd : D ≤ K := (le_max_right B D).trans (le_max_right ..)
  refine ⟨K,?_⟩
  intro n hn hns S hS ha hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783
    h48 ht hc hr hnr hs p hp ne residue parity deep a ak div
  let F := r^(2^a)+1
  let cert := fun C : Finset ℕ => (∀ t ∈ C, t ≤ F) ∧
      ((∃ q ∈ C, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ F ∧ C = {q}) ∨
       ∃ q b : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ F ∧
         Relation.ReflTransGen (fun x y : ℕ => x ∈ C ∧ y.Prime ∧ y ≠ 2 ∧ y < x ∧ y ∣ x+1) q b ∧
         ((b < 1899 ∧ b ∉ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ)) ∨ (b ∈ C ∧ ((b ≠ 5 ∧ 3 ∣ b+1) ∨ (b ≠ 19 ∧ 5 ∣ b+1) ∨ (b ≠ 223 ∧ 7 ∣ b+1) ∨ (b ≠ 991 ∧ 31 ∣ b+1) ∨ (b ≠ 1783 ∧ 223 ∣ b+1)))))
  have large := large_marks ha hu
  have small (t : ℕ) (tp : t.Prime) (td : t ∣ n) (lt : t < 1899) :
      t ∈ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hlo t tp td lt
  have fixed (t : ℕ) (h : t ∈ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ)) : t ∣ n := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · by_contra nd
      rw [padicValNat.eq_zero_of_not_dvd nd] at h48
      exact (by decide : ¬48 ≤ 0) h48
    · exact h3
    · exact h5
    · exact h7
    · exact h19
    · exact h31
    · exact h223
    · exact h991
    · exact h1783
  have hit := cert_hit (F := F) hn hS large small fixed div
  have lift {L : ℕ} (le : L ≤ K) := (pow_dvd_pow r le).trans deep
  by_cases cheap : ∃ E : Finset ℕ, E.card ≤ 18 ∧ (∀ t ∈ E, t.Prime ∧ 2100 ≤ t ∧ t ≤ F ∧ t ≠ r) ∧ (∀ C, cert C → r ∉ C → ∃ t ∈ E, t ∈ C)
  · exact hA n hn hns S hS ha hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783 h48 ht hc hr hnr hs p hp ne residue parity (lift ka) a (ka.trans ak) div cheap
  have allhit (C) (h : cert C) : ∃ t ∈ S, t ∈ C := by
    obtain ⟨t,ts,tc,_⟩ := hit C h
    exact ⟨t,ts,tc⟩
  obtain ⟨card,essential⟩ := essential_marks cert (fun _ h => h.1)
    (fun t ts => ⟨((hS t).mp ts).1,large t ts⟩) hr hc allhit cheap
  have rigid (z) (zs : z ∈ S) (zr : z ≠ r) :
      z ≤ F ∧ (Even (n.factorization z) ∨ z^2 ∣ F) ∧ ∃ C, cert C ∧ C ∩ S = {z} := by
    obtain ⟨le,C,hcC,eq⟩ := essential z zs zr
    obtain ⟨t,ts,tc,hmark⟩ := hit C hcC
    have hm := Finset.mem_inter.mpr ⟨tc,ts⟩
    rw [eq,Finset.mem_singleton] at hm
    exact ⟨le,hm ▸ hmark,C,hcC,eq⟩
  by_cases ev : Even (n.factorization p)
  · have nr3 : r % 4 ≠ 3 := fun he => (Nat.not_even_iff_odd.mpr (parity he).2.1) ev
    have odd := (((hS r).mp hr).1.odd_of_ne_two ((hS r).mp hr).2.1)
    have om := Nat.odd_iff.mp odd
    exact hB n hn hns S hS ha hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783 h48 ht hc hr hnr hs p hp ne residue parity (lift kb) a (kb.trans ak) div card rigid ev (residue_one om nr3)
  · have sq := ((rigid p hp ne).2.1).resolve_left ev
    obtain ⟨ord,dv,wie⟩ := reverse_lift ((hS p).mp hp).1 ((hS p).mp hp).2.1 sq
    exact hD n hn hns S hS ha hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783 h48 ht hc hr hnr hs p hp ne residue parity (lift kd) a (kd.trans ak) div card rigid (Nat.not_even_iff_odd.mp ev) sq ord dv wie

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R2_H1_R2
