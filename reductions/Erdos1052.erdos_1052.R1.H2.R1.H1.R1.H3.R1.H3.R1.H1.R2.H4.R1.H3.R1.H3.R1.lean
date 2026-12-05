import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H4.R1.H3.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H4.R1.H3.R1.H3
-- Credit: @Nutcasey

/-!
# Small sources of three in the sparse repeated-support branch

The product cap forces every repeated odd prime to be at least `167 + 56 * S.card`.
Of the nine possible small simple sources of three, 29 and 59 would force 5,
and 101 would force 17, so they violate uniqueness. None of the six remaining
sources can divide the binary seed when `64 ∣ a`.

At `a % 128 = 64`, the chain `274177 → 137089 → 13709` either meets a repeated
prime earlier or forces `q = 5` and repeats 13709. The other Fermat-six factor
is repeated with even exponent. Modular witnesses at 17, 257, 281, 449, 641,
809 and 881 rule out several exponent phases or bound the repeated support. The presence of 449 disallows the two 13709
phases that force 641 or 881.
The remaining bounds distinguish `v₂(a) = 6` and `128 ∣ a`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H3_R1_H3_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem sparse_floor {S : Finset ℕ} (hbig : ∀ z ∈ S, S.card+3 ≤ z)
    (cap : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 56/55)
    {z : ℕ} (hz : z ∈ S) : 167+56*S.card ≤ z := by
  have pos (p : ℕ) (hp : p ∈ S) : (0 : ℚ) < p-2-(S.card : ℚ) := by
    have hp' : (S.card : ℚ)+3 ≤ p := by exact_mod_cast hbig p hp
    linarith
  have ge (p : ℕ) (hp : p ∈ S) : (1 : ℚ) ≤ ((p : ℚ)+1)/(p-2-(S.card : ℚ)) := by
    rw [le_div_iff₀ (pos p hp)]
    have := Nat.cast_nonneg (α:=ℚ) S.card
    linarith
  have val := Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hz)
    (f:=fun p : ℕ => ((p : ℚ)+1)/(p-2-(S.card : ℚ)))
    (fun p hm => le_trans zero_le_one (ge p (Finset.singleton_subset_iff.mpr hz hm)))
    (fun p hp _ => ge p hp)
  rw [Finset.prod_singleton] at val
  have b := val.trans cap
  rw [div_le_iff₀ (pos z hz)] at b
  have c : (167 : ℚ)+56*(S.card : ℚ) ≤ (z : ℚ) := by linarith
  exact_mod_cast c

private theorem exponent_one {n p : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hp : p ∈ n.primeFactors) (p2 : p ≠ 2) (out : p ∉ S) : n.factorization p = 1 := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have pos := pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  by_contra hne
  exact out ((hS p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩)

private theorem successor_prime {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (rp : r.Prime) (r2 : r ≠ 2)
    (hd : r ∣ 1+p^n.factorization p) : r ∈ n.primeFactors := by
  have h := hd.trans (Finset.dvd_prod_of_mem (fun t => 1+t^n.factorization t) hp)
  rw [prod_eq_two_mul hn] at h
  have hnR := (rp.dvd_mul.mp h).resolve_left (fun hr => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp hr))
  exact Nat.mem_primeFactors.mpr ⟨rp, hnR, hn.2.ne'⟩

private theorem small_eq_source {n r q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (floor : ∀ z ∈ S, 279 ≤ z)
    (unique : ∀ r ∈ n.primeFactors, r%3=2 → n.factorization r%2=1 → r=q)
    (r2 : r ≠ 2) (low : r < 279) (res : r%3=2) (member : r ∈ n.primeFactors) : r = q := by
  have out : r ∉ S := fun hm => (not_le_of_gt low) (floor r hm)
  have e := exponent_one hn.2.ne' hS member r2 out
  exact unique r member res (by simp [e])

private theorem shortlist {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (floor : ∀ z ∈ S, 279 ≤ z)
    (witness : ∃ w ∈ n.primeFactors, w ≠ 2 ∧ w ∉ S ∧ 3 ∣ w+1 ∧ w<113)
    (qm : q ∈ n.primeFactors) (q3 : q%3=2) (q9 : q%9≠8) (qe : n.factorization q=1)
    (unique : ∀ r ∈ n.primeFactors, r%3=2 → n.factorization r%2=1 → r=q) :
    q ∈ ({5,11,23,41,47,83} : Finset ℕ) := by
  obtain ⟨w, wm, w2, wS, w3, wl⟩ := witness
  have eq := unique w wm (by omega) (by simp [exponent_one hn.2.ne' hS wm w2 wS])
  have q2 : 2<q := by
    have wp := Nat.prime_of_mem_primeFactors wm
    have := wp.two_le
    omega
  have ql : q<113 := by omega
  have scan : ∀ w : Fin 113, (w : ℕ).Prime → 2<(w : ℕ) → w.val%3=2 → w.val%9≠8 →
      w.val ∈ ({5,11,23,29,41,47,59,83,101} : Finset ℕ) := by decide +kernel
  have options := scan ⟨q,ql⟩ (Nat.prime_of_mem_primeFactors qm) q2 q3 q9
  have reject {r : ℕ} (rp : r.Prime) (r2 : r ≠ 2) (rl : r<279) (r3 : r%3=2)
      (hr : r ∣ q+1) (hne : r≠q) : False := by
    have hit : r ∣ 1+q^n.factorization q := by simpa [qe,add_comm] using hr
    exact hne (small_eq_source hn hS floor unique r2 rl r3 (successor_prime hn qm rp r2 hit))
  simp only [Finset.mem_insert,Finset.mem_singleton] at options ⊢
  rcases options with h | h | h | h | h | h | h | h | h
  · tauto
  · tauto
  · tauto
  · exact False.elim (reject (r:=5) (by norm_num) (by decide) (by decide) (by decide) (by rw [h]; decide) (by omega))
  · tauto
  · tauto
  · exact False.elim (reject (r:=5) (by norm_num) (by decide) (by decide) (by decide) (by rw [h]; decide) (by omega))
  · tauto
  · exact False.elim (reject (r:=17) (by norm_num) (by decide) (by decide) (by decide) (by rw [h]; decide) (by omega))

private theorem thick_source {n r q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (unique : ∀ r ∈ n.primeFactors, r%3=2 → n.factorization r%2=1 → r=q)
    (r2 : r ≠ 2) (res : r%3=2) (diff : r≠q) (member : r∈n.primeFactors) : r∈S := by
  by_contra out
  exact diff (unique r member res (by simp [exponent_one hn.2.ne' hS member r2 out]))

private theorem odd_multiple_dvd {p e d : ℕ} (phase : e%(2*d)=d) : p^d+1 ∣ p^e+1 := by
  have eq : e = d*(2*(e/(2*d))+1) := by
    calc
      e = (2*d)*(e/(2*d))+e%(2*d) := (Nat.div_add_mod _ _).symm
      _ = _ := by rw [phase]; ring
  have h := Odd.nat_add_dvd_pow_add_pow (p^d) 1 (show Odd (2*(e/(2*d))+1) from ⟨e/(2*d),rfl⟩)
  rwa [one_pow, ← pow_mul, ← eq] at h

private theorem phase_member {n p r d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pp : p.Prime) (rp : r.Prime) (r2 : r≠2) (dpos : 0<d)
    (hd : r∣p^d+1) (phase : n.factorization p%(2*d)=d) : r∈n.primeFactors := by
  have ep : 0 < n.factorization p := by by_contra! h; rw [show n.factorization p = 0 by omega, Nat.zero_mod] at phase; omega
  have pm := Nat.mem_primeFactors.mpr ⟨pp, Nat.dvd_of_factorization_pos ep.ne', hn.2.ne'⟩
  have dd := hd.trans (odd_multiple_dvd phase)
  exact successor_prime hn pm rp r2 (by simpa only [add_comm] using dd)

private theorem numeric_div {p r d : ℕ} (h : (p : ZMod r)^d+1=0) : r∣p^d+1 := by
  apply (ZMod.natCast_eq_zero_iff _ r).mp
  push_cast
  exact h

private theorem no_seed_of_period {r a m : ℕ} (r3 : 2<r) (hm : Odd m)
    (period : (2 : ZMod r)^(64*m)=1) (ha : 64 ∣ a) : ¬r∣2^a+1 := by
  intro hit
  have root : (2 : ZMod r)^a = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ r).mpr hit
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  obtain ⟨b,ab⟩ := ha
  have neg : (2 : ZMod r)^(a*m) = -1 := by rw [pow_mul, root, hm.neg_one_pow]
  have pos : (2 : ZMod r)^(a*m) = 1 := by
    rw [show a*m=(64*m)*b by rw [ab]; ring, pow_mul, period, one_pow]
  have impossible : ((2 : ℕ) : ZMod r) = 0 := by
    push_cast
    have h := neg.symm.trans pos
    linear_combination -h
  exact (not_le_of_gt r3) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ r).mp impossible))

private theorem not_binary_source {q a : ℕ} (qs : q ∈ ({5,11,23,41,47,83} : Finset ℕ))
    (ha : 64∣a) : ¬q∣2^a+1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at qs
  rcases qs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact no_seed_of_period (m:=1) (by decide) (by decide) (by reduce_mod_char) ha
  · exact no_seed_of_period (m:=5) (by decide) (by decide) (by reduce_mod_char) ha
  · exact no_seed_of_period (m:=11) (by decide) (by decide) (by reduce_mod_char) ha
  · exact no_seed_of_period (m:=5) (by decide) (by decide) (by reduce_mod_char) ha
  · exact no_seed_of_period (m:=23) (by decide) (by decide) (by reduce_mod_char) ha
  · exact no_seed_of_period (m:=41) (by decide) (by decide) (by reduce_mod_char) ha

private theorem sparse_restrictions {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hcard : 2≤S.card) (hbig : ∀ z∈S, S.card+3≤z)
    (cap : ∏ z∈S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 56/55)
    (witness : ∃ w∈n.primeFactors, w≠2 ∧ w∉S ∧ 3∣w+1 ∧ w<113)
    (qm : q∈n.primeFactors) (q3 : q%3=2) (q9 : q%9≠8) (qe : n.factorization q=1)
    (unique : ∀ r∈n.primeFactors, r%3=2 → n.factorization r%2=1 → r=q) :
    q∈({5,11,23,41,47,83} : Finset ℕ) ∧
    (274177∣n → 274177∈S ∨ 137089∈S ∨ (q=5 ∧ 13709∈S)) ∧
    n.factorization 274177%128≠64 ∧ n.factorization 137089%256≠128 ∧
    n.factorization 13709%8≠4 ∧ n.factorization 13709%16≠8 ∧ n.factorization 13709%64≠32 ∧
    (n.factorization 13709%128=64 → 641∈S ∧ S.card≤8) ∧
    (n.factorization 13709%4=2 → 881∈S ∧ S.card≤12) := by
  have floor (z : ℕ) (hz : z∈S) : 279≤z := by
    have bound := sparse_floor hbig cap hz
    omega
  have qs := shortlist hn hS floor witness qm q3 q9 qe unique
  have ql : q<113 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at qs
    omega
  have q17 : q≠17 := by
    intro h
    rw [h] at qs
    exact (by decide : 17∉({5,11,23,41,47,83} : Finset ℕ)) qs
  have conflict {r : ℕ} (r2 : r≠2) (r3 : r%3=2) (rl : r<279) (diff : r≠q)
      (src : r∈n.primeFactors) : False :=
    diff (small_eq_source hn hS floor unique r2 rl r3 src)
  have branch (d : 274177∣n) : 274177∈S ∨ 137089∈S ∨ (q=5 ∧ 13709∈S) := by
    by_cases hp : 274177∈S
    · exact Or.inl hp
    · right
      have m : 274177∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, d, hn.2.ne'⟩
      have e := exponent_one hn.2.ne' hS m (by decide) hp
      have h137089 : 137089∈n.primeFactors := successor_prime hn m (by norm_num) (by decide)
        (by rw [e]; decide)
      by_cases h137 : 137089∈S
      · exact Or.inl h137
      · right
        have b := exponent_one hn.2.ne' hS h137089 (by decide) h137
        have h5 : 5∈n.primeFactors := successor_prime hn h137089 (by norm_num) (by decide)
          (by rw [b]; decide)
        have h13709 : 13709∈n.primeFactors := successor_prime hn h137089 (by norm_num) (by decide)
          (by rw [b]; decide)
        exact ⟨(small_eq_source hn hS floor unique (by decide) (by decide) (by decide) h5).symm,
          thick_source hn hS unique (by decide) (by decide) (by omega) h13709⟩
  refine ⟨qs, branch, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro phase
    exact conflict (r:=257) (by decide) (by decide) (by decide) (by omega)
      (phase_member hn (d:=64) (p:=274177) (by norm_num) (by norm_num) (by decide) (by decide)
        (numeric_div (by reduce_mod_char)) phase)
  · intro phase
    exact conflict (r:=257) (by decide) (by decide) (by decide) (by omega)
      (phase_member hn (d:=128) (p:=137089) (by norm_num) (by norm_num) (by decide) (by decide)
        (numeric_div (by reduce_mod_char)) phase)
  · intro phase
    have f (r : ℕ) (rp : r.Prime) (r2 : r≠2) (r3 : r%3=2) (diff : r≠q)
        (h : r∣13709^4+1) : r∈S :=
      thick_source hn hS unique r2 r3 diff
        (phase_member hn (p:=13709) (by norm_num) rp r2 (by decide) h phase)
    have h281 := f 281 (by norm_num) (by decide) (by decide) (by omega) (numeric_div (by reduce_mod_char))
    have h809 := f 809 (by norm_num) (by decide) (by decide) (by omega) (numeric_div (by reduce_mod_char))
    have h13709 : 13709∈S := (hS _).mpr ⟨by norm_num,by decide,
      (show Nat.Prime 13709 by norm_num).pow_dvd_iff_le_factorization hn.2.ne' |>.mpr (by omega)⟩
    have sub : ({281,809,13709} : Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff, h281,h809,h13709]
    have h3 : 3≤S.card := by simpa using Finset.card_le_card sub
    have bad := sparse_floor hbig cap h281
    omega
  · intro phase
    exact conflict (r:=17) (by decide) (by decide) (by decide) q17.symm
      (phase_member hn (d:=8) (p:=13709) (by norm_num) (by norm_num) (by decide) (by decide)
        (numeric_div (by reduce_mod_char)) phase)
  · intro phase
    exact conflict (r:=257) (by decide) (by decide) (by decide) (by omega)
      (phase_member hn (d:=32) (p:=13709) (by norm_num) (by norm_num) (by decide) (by decide)
        (numeric_div (by reduce_mod_char)) phase)
  · intro phase
    have hm := phase_member hn (d:=64) (p:=13709) (r:=641) (by norm_num) (by norm_num)
      (by decide) (by decide) (numeric_div (by reduce_mod_char)) phase
    have hS641 := thick_source hn hS unique (by decide) (by decide) (by omega) hm
    have bound := sparse_floor hbig cap hS641
    exact ⟨hS641, by omega⟩

  · intro phase
    have hm := phase_member hn (d:=2) (p:=13709) (r:=881) (by norm_num) (by norm_num)
      (by decide) (by decide) (numeric_div (by reduce_mod_char)) phase
    have hS881 := thick_source hn hS unique (by decide) (by decide) (by omega) hm
    have bound := sparse_floor hbig cap hS881
    exact ⟨hS881, by omega⟩

-- The base-3 Lucas residues are also used in the merged Fermat-six reduction.
set_option maxRecDepth 30000 in
private theorem fermat_large_prime : Nat.Prime 67280421310721 := by
  refine lucas_primality _ (3 : ZMod 67280421310721) (by reduce_mod_char) ?_
  intro r rp h
  have f : 67280421310721-1 = ([2^8,5,47,373,2998279] : List ℕ).prod := by decide
  rw [f] at h
  obtain ⟨x, xm, xd⟩ := (Prime.dvd_prod_iff rp.prime).mp h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at xm
  rcases xm with rfl | rfl | rfl | rfl | rfl
  · have r2 := (Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow xd)
    subst r
    reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq rp (by norm_num)).mp xd
    subst r
    reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq rp (by norm_num)).mp xd
    subst r
    reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq rp (by norm_num)).mp xd
    subst r
    reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq rp (by norm_num)).mp xd
    subst r
    reduce_mod_char; decide

private theorem fermat_six_data {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n)
    (hcard : 2≤S.card) (hbig : ∀ z∈S, S.card+3≤z)
    (cap : ∏ z∈S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 56/55)
    (qs : q∈({5,11,23,41,47,83} : Finset ℕ))
    (unique : ∀ r∈n.primeFactors, r%3=2 → n.factorization r%2=1 → r=q)
    (roots : ∀ c : ℕ, c.Prime → c%3=2 → c∣2^padicValNat 2 n+1 → c=q ∨ c∈S)
    (phase : padicValNat 2 n%128=64) :
    67280421310721∈S ∧ n.factorization 67280421310721%2=0 ∧
    n.factorization 67280421310721%8≠4 ∧ n.factorization 67280421310721%128≠64 ∧
    (n.factorization 67280421310721%32=16 → 449∈S ∧ S.card≤5) := by
  have ql : q<113 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at qs
    omega
  have q17 : 17≠q := by
    intro h
    rw [←h] at qs
    exact (by decide : 17∉({5,11,23,41,47,83} : Finset ℕ)) qs
  have floor (z : ℕ) (hz : z∈S) : 279≤z := by
    have bound := sparse_floor hbig cap hz
    omega
  have qroot : 67280421310721∣2^padicValNat 2 n+1 :=
    (by decide +kernel : 67280421310721∣2^64+1).trans (odd_multiple_dvd phase)
  have hQ : 67280421310721∈S :=
    (roots _ fermat_large_prime (by decide) qroot).resolve_left (by omega)
  have qm : 67280421310721∈n.primeFactors := by
    have hh := ((hS _).mp hQ).2.2
    exact Nat.mem_primeFactors.mpr ⟨fermat_large_prime,(dvd_pow_self _ (by decide)).trans hh,hn.2.ne'⟩
  have he : n.factorization 67280421310721%2=0 := by
    by_contra h
    have eq := unique _ qm (by decide) (by omega)
    omega
  refine ⟨hQ,he,?_,?_,?_⟩
  · intro a
    have m17 := phase_member hn (r:=17) (d:=4) fermat_large_prime (by norm_num) (by decide) (by decide)
      (numeric_div (by reduce_mod_char)) a
    exact q17 (small_eq_source hn hS floor unique (by decide) (by decide) (by decide) m17)
  · intro a
    have m257 := phase_member hn (r:=257) (d:=64) fermat_large_prime (by norm_num) (by decide) (by decide)
      (numeric_div (by reduce_mod_char)) a
    have eq := small_eq_source hn hS floor unique (by decide) (by decide) (by decide) m257
    omega
  · intro a
    have m449 := phase_member hn (r:=449) (d:=16) fermat_large_prime (by norm_num) (by decide) (by decide)
      (numeric_div (by reduce_mod_char)) a
    have h449 := thick_source hn hS unique (by decide) (by decide) (by omega) m449
    have b := sparse_floor hbig cap h449
    exact ⟨h449,by omega⟩

private theorem sparse_pair {S : Finset ℕ} {u v k : ℕ} (hu : u∈S) (hv : v∈S) (different : u≠v)
    (hk : k≤S.card) (hbig : ∀ z∈S, S.card+3≤z)
    (cap : ∏ z∈S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 56/55) :
    (((u : ℚ)+1)/(u-2-(k : ℚ)))*(((v : ℚ)+1)/(v-2-(k : ℚ))) ≤ 56/55 := by
  have hsub : ({u,v} : Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,hu,hv]
  have pos (p : ℕ) (hp : p∈S) : (0 : ℚ) < p-2-(S.card : ℚ) := by
    have hb : (S.card : ℚ)+3 ≤ p := by exact_mod_cast hbig p hp
    linarith
  have one (p : ℕ) (hp : p∈S) : (1 : ℚ) ≤ ((p : ℚ)+1)/(p-2-(S.card : ℚ)) := by
    rw [le_div_iff₀ (pos p hp)]
    have h0 := Nat.cast_nonneg (α:=ℚ) S.card
    linarith
  have hkc : (k : ℚ)≤S.card := by exact_mod_cast hk
  have b : ∏ p ∈ ({u,v} : Finset ℕ), ((p : ℚ)+1)/(p-2-(k : ℚ)) ≤ 56/55 := by
    calc
      _ ≤ ∏ p ∈ ({u,v} : Finset ℕ), ((p : ℚ)+1)/(p-2-(S.card : ℚ)) := by
        apply Finset.prod_le_prod
        · intro p hp
          apply div_nonneg (by positivity)
          linarith [pos p (hsub hp)]
        · intro p hp
          exact div_le_div_of_nonneg_left (by positivity) (pos p (hsub hp)) (by linarith)
      _ ≤ _ := (Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun p hp => zero_le_one.trans (one p (hsub hp))) (fun p hp _ => one p hp)).trans cap
  rw [Finset.prod_insert (by simpa using different), Finset.prod_singleton] at b
  exact b

private theorem incompatible_sources {n : ℕ} {S : Finset ℕ} (hcard : 2≤S.card)
    (hbig : ∀ z∈S, S.card+3≤z)
    (cap : ∏ z∈S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 56/55)
    (qF : 67280421310721∈S) (r449 : 449∈S)
    (phase641 : n.factorization 13709%128=64 → 641∈S ∧ S.card≤8)
    (phase881 : n.factorization 13709%4=2 → 881∈S ∧ S.card≤12) :
    n.factorization 13709%4≠2 ∧ n.factorization 13709%128≠64 := by
  constructor
  · intro h
    have r881 := (phase881 h).1
    have sub : ({449,881,67280421310721} : Finset ℕ) ⊆ S := by
      simp [Finset.insert_subset_iff,r449,r881,qF]
    have h3 : 3≤S.card := by simpa using Finset.card_le_card sub
    have bad := sparse_pair r449 r881 (by decide) h3 hbig cap
    norm_num at bad
  · intro h
    have bad := sparse_pair r449 (phase641 h).1 (by decide) hcard hbig cap
    norm_num at bad

/-- The exact valuation-six phase, with the two Fermat factors and the restrictions on their exponents. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 56 / 55 →
    (∃ w ∈ n.primeFactors, w ≠ 2 ∧ w ∉ S ∧ 3 ∣ w + 1 ∧ w < 113) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q ∈ ({5,11,23,41,47,83} : Finset ℕ) ∧ q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (¬ q ∣ 2 ^ padicValNat 2 n + 1) ∧
      (274177∈S ∨ 137089∈S ∨ (q=5 ∧ 13709∈S))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 128 = 64 → 274177 ∣ n →
    n.factorization 274177%128≠64 → n.factorization 137089%256≠128 →
    n.factorization 13709%8≠4 → n.factorization 13709%16≠8 → n.factorization 13709%64≠32 →
    (n.factorization 13709%128=64 → 641∈S ∧ S.card≤8) →
    (n.factorization 13709%4=2 → 881∈S ∧ S.card≤12) →
    67280421310721∈S → n.factorization 67280421310721%2=0 →
    n.factorization 67280421310721%8≠4 → n.factorization 67280421310721%128≠64 →
    (n.factorization 67280421310721%32=16 → 449∈S ∧ S.card≤5 ∧
      n.factorization 13709%4≠2 ∧ n.factorization 13709%128≠64) →
    padicValNat 2 n ≤ A

/-- The higher dyadic phases, with the tightened source list and repeated-prime restrictions. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 56 / 55 →
    (∃ w ∈ n.primeFactors, w ≠ 2 ∧ w ∉ S ∧ 3 ∣ w + 1 ∧ w < 113) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q ∈ ({5,11,23,41,47,83} : Finset ℕ) ∧ q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (¬ q ∣ 2 ^ padicValNat 2 n + 1)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    128 ∣ padicValNat 2 n →
    n.factorization 274177%128≠64 → n.factorization 137089%256≠128 →
    n.factorization 13709%8≠4 → n.factorization 13709%16≠8 → n.factorization 13709%64≠32 →
    (n.factorization 13709%128=64 → 641∈S ∧ S.card≤8) →
    (n.factorization 13709%4=2 → 881∈S ∧ S.card≤12) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H3_R1.H3 := by
  intro h₁ h₂
  obtain ⟨A₁, phaseSix⟩ := h₁
  obtain ⟨A₂, higher⟩ := h₂
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn S hS hcard hbig cap witness n3 evenA qData supplied quartic mod72 a64 root
  obtain ⟨q, qm, q3, q9, qe, unique, hasSeed, allSeeds, parity, _⟩ := qData
  obtain ⟨qs, shortPath, p274177, p137089, p13709a, p13709b, p13709c, p641, p881⟩ :=
    sparse_restrictions hn hS hcard hbig cap witness qm q3 q9 qe unique
  have qNoSeed := not_binary_source qs a64
  by_cases e6 : padicValNat 2 n % 128 = 64
  · have smallFermat := root e6
    obtain ⟨largeFermat, largeEven, large4, large64, large449⟩ :=
      fermat_six_data hn hS hcard hbig cap qs unique allSeeds e6
    have separated (phase : n.factorization 67280421310721%32=16) :
        449∈S ∧ S.card≤5 ∧ n.factorization 13709%4≠2 ∧ n.factorization 13709%128≠64 := by
      obtain ⟨r449, supportCap⟩ := large449 phase
      exact ⟨r449, supportCap, incompatible_sources hcard hbig cap largeFermat r449 p641 p881⟩
    have proof := phaseSix n hn S hS hcard hbig cap witness n3 evenA
      ⟨q, qm, qs, q3, q9, qe, unique, hasSeed, allSeeds, parity, qNoSeed, shortPath smallFermat⟩
      supplied quartic mod72 e6 smallFermat p274177 p137089 p13709a p13709b p13709c p641 p881
      largeFermat largeEven large4 large64 separated
    exact proof.trans (le_max_left _ _)
  · have a128 : 128 ∣ padicValNat 2 n := by
      obtain ⟨t, ht⟩ := a64
      exact ⟨t/2, by omega⟩
    have proof := higher n hn S hS hcard hbig cap witness n3 evenA
      ⟨q, qm, qs, q3, q9, qe, unique, hasSeed, allSeeds, parity, qNoSeed⟩
      supplied quartic mod72 a128 p274177 p137089 p13709a p13709b p13709c p641 p881
    exact proof.trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H4_R1_H3_R1_H3_R1
