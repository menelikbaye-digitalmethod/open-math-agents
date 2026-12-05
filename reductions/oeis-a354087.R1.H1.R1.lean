import OMAReductions.R_oeis_a354087_R1

/-!
# Recurrence criteria for the A354087 permutation conjecture

An even head forces its lowest set bit, regarded as a power of two, into the
history. If the visited powers of two were bounded, one low bit would recur
among even heads, while every sufficiently high bit would eventually disappear
from those heads. For two such high positions k and t, the even number with
those two bits and the recurrent low bit would itself have to appear. Varying
t forces k to recur, a contradiction.

When a large power 2^k appears, the walk also visits 2^k+2. These numbers force
all even numbers with bit 1 set to appear. Those in turn force all other even
numbers to appear. An odd target then has infinitely many visited even
multiples sharing exactly one bit with it.

An eventually odd tail would force its multiples of three to approach -1
modulo every fixed power of two. Thus recurrence at 9 modulo 12 suffices.

There is also a criterion for arbitrary primes. If arbitrarily late adjacent
terms have fixed prime factors p and q respectively, the sequence is a
permutation. On an odd tail the endpoints have no common positive bit.
An ultrafilter therefore gives one endpoint infinitely many persistent zero
bits of weight one modulo its prime. The greedy rule forces odd masks built
from these positions into the history, then forces a missing even mask.
Equivalently, a counterexample would require the larger of the least prime
factors of neighboring terms to tend to infinity.

The remaining question is whether an all-odd tail is possible. H1 asks whether
one odd prime must recur on such a tail. H2 asks whether a repeatedly occurring
odd prime forces the walk back to an even number.
-/
-- Credit: @KagariLinghuasdo
namespace OMA.R_oeis_a354087_R1_H1_R1
open OMA.S_oeis_a354087

-- The following recurrence and freshness lemmas are reproduced from R1 by
-- @jh005479-sudo. That file declares them private.
private theorem two_part (x : ℕ) (hx : 0 < x) :
    ∃ s u : ℕ, x = 2^s*u ∧ u%2 = 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases odd : x%2 = 1
    · exact ⟨0, x, by simp, odd⟩
    · obtain ⟨s, u, he, hu⟩ := ih (x/2) (by omega) (by omega)
      refine ⟨s+1, u, ?_, hu⟩
      rw [Nat.pow_succ, Nat.mul_right_comm, ← he]; omega

/-- An inverse to the odd part modulo a binary place, obtained by lifting one bit. -/
private theorem inverse_odd (u L : ℕ) (hu : u%2 = 1) :
    ∃ v q : ℕ, u*v = 1 + 2^L*q := by
  induction L with
  | zero => exact ⟨1, u-1, by simp; omega⟩
  | succ L ih =>
    obtain ⟨v, q, h⟩ := ih
    by_cases even : q%2 = 0
    · refine ⟨v, q/2, ?_⟩
      rw [Nat.pow_succ, Nat.mul_assoc, show 2*(q/2)=q by omega, h]
    · refine ⟨v+2^L, (q+u)/2, ?_⟩
      rw [Nat.pow_succ, Nat.mul_assoc, show 2*((q+u)/2)=q+u by omega,
          Nat.mul_add u, h, Nat.mul_add, Nat.mul_comm u (2^L), Nat.add_assoc]

private theorem bit_at (s u : ℕ) (hu : u%2 = 1) : (2^s*u).testBit s = true := by
  simpa [hu] using Nat.testBit_mul_two_pow_add_eq u 0 s

private theorem common_bit {x y s L : ℕ} (hx : x < 2^L)
    (hbit : x.testBit s = true) (hy : y%2^L = 2^s) :
    y &&& x = 2^s := by
  have le : y &&& x < 2^L := Nat.lt_of_le_of_lt Nat.and_le_right hx
  rw [← Nat.mod_eq_of_lt le, Nat.and_mod_two_pow, hy, Nat.mod_eq_of_lt hx]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : s = j
  · subst j; simp [Nat.testBit_and, hbit]
  · simp [Nat.testBit_and, h]

private theorem count_power (s : ℕ) : popcount (2^s) = 1 := by
  have h := Nat.digits_base_pow_mul (b := 2) (k := s) (m := 1) (by decide) (by decide)
  rw [Nat.mul_one] at h
  have one : Nat.digits 2 1 = [1] := by decide
  rw [popcount, h, one, List.count_append, List.count_replicate]
  rfl

/-- Every vertex x>1 has arbitrarily large eligible multiples. -/
private theorem candidates (x B : ℕ) (hx : 1 < x) :
    ∃ y : ℕ, B < y ∧ 1 < y.gcd x ∧ popcount (y &&& x) = 1 := by
  obtain ⟨s,u,he,odd⟩ := two_part x (by omega)
  let L := x+1
  have limit : x < 2^L := Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_two_pow_self (n := L))
  have pw := Nat.pow_pos (by decide : 0<2) (n := s)
  have uu : 1 ≤ u := by omega
  have small : 2^s < 2^L := by
    have le := Nat.mul_le_mul_left (2^s) uu
    rw [Nat.mul_one, ← he] at le
    omega
  obtain ⟨v,q,hv⟩ := inverse_odd u L odd
  let w := v + 2^L*(B+1)
  have adj : x*w = 2^s + (2^s*q + x*(B+1))*2^L := by
    dsimp [w]
    calc
      _ = 2^s*(u*v) + x*(2^L*(B+1)) := by rw [← Nat.mul_assoc, ← he, Nat.mul_add]
      _ = _ := by rw [hv, Nat.mul_add, Nat.mul_one, Nat.add_mul]; ac_rfl
  have modw : x*w % 2^L = 2^s := by
    rw [adj, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt small]
  have bound : B < x*w := by
    have pL : 1 ≤ 2^L := Nat.two_pow_pos _
    have wl := Nat.mul_le_mul_right (B+1) pL
    have wb : B+1 ≤ w := by dsimp [w]; omega
    have out := Nat.mul_le_mul_right w (show 1 ≤ x by omega)
    omega
  refine ⟨x*w, bound, ?_, ?_⟩
  · rw [Nat.gcd_eq_right_iff_dvd.mpr (show x ∣ x*w from ⟨w,rfl⟩)]
    exact hx
  · rw [common_bit limit (he ▸ bit_at s u odd) modw, count_power]

private theorem within_sum {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | h
    · simp
    · have := ih h; simp only [List.sum_cons]; omega

private theorem fresh (l : List ℕ) (hl : 1 < l.headD 0) :
    0 < next l ∧ next l ∉ l ∧ 1 < (next l).gcd (l.headD 0) ∧
      popcount (next l &&& l.headD 0) = 1 := by
  obtain ⟨y, big, common, bit⟩ := candidates (l.headD 0) l.sum hl
  have eligible : y ∈ {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < k.gcd (l.headD 0) ∧
      popcount (k &&& l.headD 0) = 1} :=
    ⟨by omega, fun h => (Nat.not_le_of_lt big) (within_sum h), common, bit⟩
  exact Nat.sInf_mem ⟨y, eligible⟩

private theorem least {l : List ℕ} {v : ℕ} (hv : 0 < v) (unused : v ∉ l)
    (g : 1 < v.gcd (l.headD 0)) (b : popcount (v &&& l.headD 0) = 1) : next l ≤ v := by
  apply Nat.sInf_le (s := {k : ℕ | 0 < k ∧ k ∉ l ∧ 1 < k.gcd (l.headD 0) ∧
      popcount (k &&& l.headD 0) = 1})
  exact ⟨hv, unused, g, b⟩

private theorem heads (k : ℕ) : 1 < (terms k).headD 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨pos, _, g, _⟩ := fresh (terms k) ih
    exact Nat.lt_of_lt_of_le g (Nat.le_of_dvd pos (Nat.gcd_dvd_left _ _))

private theorem head_mem (i j : ℕ) (h : i ≤ j) : (terms i).headD 0 ∈ terms j := by
  induction h with
  | refl => cases i <;> simp [terms]
  | step j ih => exact List.mem_cons_of_mem _ ih

private theorem distinct {i j : ℕ} (lt : i < j) : (terms i).headD 0 ≠ (terms j).headD 0 := by
  cases j with
  | zero => omega
  | succ j =>
    intro he
    apply (fresh (terms j) (heads j)).2.1
    change (terms j.succ).headD 0 ∈ terms j
    rw [← he]
    exact head_mem i j (by omega)

/-- An injective natural-valued sequence eventually leaves every bounded interval. -/
private theorem escapes (B : ℕ) : ∃ K, ∀ j : ℕ, K ≤ j → B ≤ (terms j).headD 0 := by
  induction B with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨K, hk⟩ := ih
    by_cases hit : ∃ i, (terms i).headD 0 = B
    · obtain ⟨i, hi⟩ := hit
      refine ⟨K+i+1, fun j hj => ?_⟩
      have ne := distinct (show i < j by omega)
      have lo := hk j (by omega)
      omega
    · refine ⟨K, fun j hj => ?_⟩
      have lo := hk j hj
      have ne : (terms j).headD 0 ≠ B := fun e => hit ⟨j,e⟩
      omega


lemma of_history {v j : ℕ} (h : v ∈ terms j) (hv : 1 < v) : (v ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
  induction j with
  | zero =>
    change v ∈ [3,1] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact ⟨0, by change 3 = v; omega⟩
  | succ j ih =>
    change v ∈ next (terms j) :: terms j at h
    rcases List.mem_cons.mp h with he | he
    · exact ⟨j+1, he.symm⟩
    · exact ih he

lemma two_gc {x y : ℕ} (hx : 0 < x) (he : 2 ∣ x) (hf : 2 ∣ y) : 1 < x.gcd y :=
  Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y hx) (Nat.dvd_gcd he hf)

lemma even_power {k : ℕ} (hk : 0 < k) : 2 ∣ 2^k :=
  dvd_pow_self 2 (by omega)

lemma seen_from_neighbors {v : ℕ} (hv : 1 < v) (even : 2 ∣ v)
    (hn : ∀ K : ℕ, ∃ j ≥ K, 2 ∣ ((terms j).headD 0) ∧ popcount (v &&& ((terms j).headD 0)) = 1) : (v ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
  obtain ⟨K,hK⟩ := escapes (v+1)
  obtain ⟨j,hj,he,hbits⟩ := hn K
  by_contra hnot
  have unused : v ∉ terms j := fun h => hnot (of_history h hv)
  have hle := least (by omega : 0 < v) unused (two_gc (by omega) even he) hbits
  have hlarge := hK (j+1) (by omega)
  change v+1 ≤ next (terms j) at hlarge
  omega

lemma late_of_large {P : ℕ → Prop} (large : ∀ B, ∃ v ≥ B, (v ∈ Set.range (fun j : ℕ => (terms j).headD 0)) ∧ P v) :
    ∀ K, ∃ j ≥ K, P (((terms j).headD 0)) := by
  intro K
  let bound := ∑ i ∈ Finset.range K, ((terms i).headD 0)
  obtain ⟨v,hv,⟨j,rfl⟩,hp⟩ := large (bound+1)
  refine ⟨j, ?_, hp⟩
  by_contra! h
  have hl : ((terms j).headD 0) ≤ bound :=
    Finset.single_le_sum (f := fun j : ℕ => (terms j).headD 0) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h)
  dsimp only at hv
  omega

lemma member_above {j k : ℕ} (h : ((terms j).headD 0) = 2^k) (hk : 1 < k) : ((2^k+2) ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
  let x := ((terms (j+1)).headD 0)
  obtain ⟨hx,unused,g,bits⟩ := fresh (terms j) (heads j)
  change 1 < x.gcd (((terms j).headD 0)) at g
  change popcount (x &&& ((terms j).headD 0)) = 1 at bits
  rw [h] at g bits
  have even : 2 ∣ x := by
    by_contra hn
    have cop : x.Coprime (2^k) := Nat.prime_two.coprime_pow_of_not_dvd hn
    rw [cop.gcd_eq_one] at g
    omega
  have hbit : x.testBit k = true := by
    rw [Nat.and_two_pow] at bits
    cases hh : x.testBit k with
    | true => rfl
    | false => simp [hh,popcount] at bits
  have hpx : 2^k ≤ x := by
    by_contra! hl
    have := Nat.testBit_lt_two_pow hl
    simp_all
  have hne : x ≠ 2^k := by
    intro hn
    apply unused
    change x ∈ terms j
    rw [hn, ← h]
    exact head_mem j j le_rfl
  have hp := even_power (by omega : 0 < k)
  have hpos := Nat.two_pow_pos k
  by_cases already : 2^k+2 ∈ terms j
  · exact of_history already (by omega)
  · have hb : (2^k+2).testBit k = true := by
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow]
      · rfl
      · exact (by simpa using (Nat.pow_lt_pow_right (by decide : 1<2) hk))
    have he : 2 ∣ 2^k+2 := dvd_add hp (dvd_refl 2)
    have hbits : popcount ((2^k+2) &&& ((terms j).headD 0))=1 := by
      rw [h,Nat.and_two_pow,hb]; simpa using count_power k
    have hl := least (by omega : 0<2^k+2) already
      (two_gc (by omega) he (show 2 ∣ ((terms j).headD 0) by simpa only [h] using hp)) hbits
    change x ≤ 2^k+2 at hl
    exact ⟨j+1, show x=2^k+2 by omega⟩

lemma high_or {k r : ℕ} (hr : r < 2^k) : 2^k+r = 2^k ||| r := by
  simpa using Nat.two_pow_add_eq_or_of_lt hr 1

lemma ignore_high {v r k : ℕ} (hv : v < 2^k) (hr : r < 2^k) :
    v &&& (2^k+r) = v &&& r := by
  rw [high_or hr, Nat.and_or_distrib_left, Nat.and_two_pow, Nat.testBit_lt_two_pow hv]
  simp

lemma even_seen_of_powers (powers : ∀ K : ℕ, ∃ k ≥ K, ((2^k) ∈ Set.range (fun j : ℕ => (terms j).headD 0))) :
    ∀ v : ℕ, 1 < v → 2 ∣ v → (v ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
  have bitone (v : ℕ) (hv : 1<v) (even : 2 ∣ v) (one : v.testBit 1 = true) : (v ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
    apply seen_from_neighbors hv even
    apply late_of_large (P := fun x => 2 ∣ x ∧ popcount (v &&& x) = 1)
    intro B
    obtain ⟨k, hk, j, hj⟩ := powers (v+B+2)
    have hbig := Nat.lt_two_pow_self (n := k)
    have hk1 : 1 < k := by omega
    have hpow := even_power (by omega : 0<k)
    refine ⟨2^k+2, by omega, member_above hj hk1, dvd_add hpow (dvd_refl _), ?_⟩
    rw [ignore_high (by omega) (by omega)]
    change popcount (v &&& 2^1) = 1
    rw [Nat.and_two_pow, one]
    decide
  intro v hv even
  cases hbit : v.testBit 1 with
  | true => exact bitone v hv even hbit
  | false =>
    obtain ⟨s,u,hu,hodd⟩ := two_part v (by omega)
    have hsbit : v.testBit s = true := hu ▸ bit_at s u hodd
    have hs : 1 < s := by
      by_contra! hn
      rcases (by omega : s=0 ∨ s=1) with rfl | rfl
      · simp at hu; omega
      · simp_all
    have hp : 2 < 2^s := by simpa using Nat.pow_lt_pow_right (by decide : 1<2) hs
    let r := 2^s+2
    have hre : 2 ∣ r := dvd_add (even_power (by omega)) (dvd_refl 2)
    have hrbit : r.testBit 1 = true := by
      dsimp [r]; rw [high_or hp, Nat.testBit_or, show (2:ℕ).testBit 1 = true by decide]; simp
    have hvand : v &&& r = 2^s := by
      dsimp [r]; rw [high_or hp, Nat.and_or_distrib_left, Nat.and_two_pow, hsbit]
      change _ ||| (v &&& 2^1) = 2^s
      rw [Nat.and_two_pow, hbit]; simp
    apply seen_from_neighbors hv even
    apply late_of_large (P := fun x => 2 ∣ x ∧ popcount (v &&& x) = 1)
    intro B
    let k := v+r+B+1
    have hk : v+r+B < k := by dsimp [k]; omega
    have hbig := Nat.lt_two_pow_self (n := k)
    have hvr : v < 2^k := by omega
    have hrr : r < 2^k := by omega
    have he : 2 ∣ 2^k+r := dvd_add (even_power (by omega)) hre
    have hb : (2^k+r).testBit 1=true := by rw [high_or hrr, Nat.testBit_or, hrbit]; simp
    exact ⟨2^k+r, by omega, bitone _ (by omega) he hb, he,
      by rw [ignore_high hvr hrr,hvand]; exact count_power s⟩

theorem occupancy_of_unbounded_powers (powers : ∀ K : ℕ, ∃ k ≥ K, ((2^k) ∈ Set.range (fun j : ℕ => (terms j).headD 0))) :
    OMA.R_oeis_a354087_R1.H1 := by
  intro s L B hs hL
  apply late_of_large (P := fun v => v % 2^L = 2^s) _ B
  intro N
  let k := L+N+1
  have hk : L < k ∧ N < k := by dsimp [k]; omega
  have hbig := Nat.lt_two_pow_self (n := k)
  have he : 2 ∣ 2^k+2^s := dvd_add (even_power (by omega)) (even_power hs)
  have hd : 2^L ∣ 2^k := pow_dvd_pow 2 hk.1.le
  have hrem : (2^k+2^s)%2^L=2^s := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) hL)]
  exact ⟨2^k+2^s, by omega, even_seen_of_powers powers _ (by omega) he, hrem⟩

lemma low_pivot {j : ℕ} (even : 2 ∣ ((terms j).headD 0)) :
    ∃ s : ℕ, 0 < s ∧ (((terms j).headD 0)).testBit s = true ∧ ((2^s) ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
  have hw : 1 < ((terms j).headD 0) := heads j
  obtain ⟨s,u,he,hu⟩ := two_part (((terms j).headD 0)) (by omega)
  have hs : 0<s := by
    by_contra! h
    have hzero : s = 0 := by omega
    rw [hzero, pow_zero, one_mul] at he
    omega
  have hbit : (((terms j).headD 0)).testBit s = true := he ▸ bit_at s u hu
  have hp : 1 < 2^s := Nat.one_lt_two_pow (by omega)
  refine ⟨s, hs, hbit, ?_⟩
  by_cases already : 2^s ∈ terms j
  · exact of_history already hp
  have hb : popcount (2^s &&& ((terms j).headD 0))=1 := by rw [Nat.two_pow_and, hbit]; simpa using count_power s
  have hl := least (by omega : 0<2^s) already (two_gc (by omega) (even_power hs) even) hb
  refine ⟨j+1, Nat.le_antisymm hl ?_⟩
  by_contra! hlt
  obtain ⟨_,_,_,hnext⟩ := fresh (terms j) (heads j)
  change popcount (((terms (j+1)).headD 0) &&& ((terms j).headD 0))=1 at hnext
  have hrem : ((terms j).headD 0) % 2^s = 0 := Nat.mod_eq_zero_of_dvd (he ▸ dvd_mul_right _ _)
  have hx : ((terms (j+1)).headD 0) &&& ((terms j).headD 0) < 2^s := lt_of_le_of_lt Nat.and_le_left hlt
  have hz : ((terms (j+1)).headD 0) &&& ((terms j).headD 0) = 0 := by
    rw [← Nat.mod_eq_of_lt hx, Nat.and_mod_two_pow, hrem, Nat.and_zero]
  rw [hz] at hnext
  contradiction

open Filter in
lemma powers_of_even_recurrence (evens : ∀ B : ℕ, ∃ j ≥ B, 2 ∣ ((terms j).headD 0)) :
    ∀ K : ℕ, ∃ k ≥ K, ((2^k) ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
  classical
  intro K
  by_contra notFound
  have bounded : ∀ k ≥ K, ¬((2^k) ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := fun k hk hv => notFound ⟨k,hk,hv⟩
  let R (s : ℕ) := ∀ B : ℕ, ∃ j ≥ B, 2 ∣ ((terms j).headD 0) ∧ (((terms j).headD 0)).testBit s = true
  have avoid (s : ℕ) (hr : ¬ R s) : ∀ᶠ j : ℕ in atTop, 2 ∣ ((terms j).headD 0) → (((terms j).headD 0)).testBit s = false := by
    dsimp [R] at hr
    push Not at hr
    obtain ⟨B,hB⟩ := hr
    filter_upwards [eventually_ge_atTop B] with j hj he
    simpa using hB j hj he
  have hseen (s : ℕ) (hs : 0 < s) (hr : R s) : ((2^s) ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
    apply seen_from_neighbors (Nat.one_lt_two_pow (by omega)) (even_power hs)
    intro B
    obtain ⟨j,hj,he,hb⟩ := hr B
    exact ⟨j,hj,he,by rw [Nat.two_pow_and,hb]; simpa using count_power s⟩
  have pivot : ∃ s < K, 0 < s ∧ R s := by
    by_contra! none
    have clean : ∀ᶠ j : ℕ in atTop, ∀ s ∈ Finset.Ico 1 K, 2 ∣ ((terms j).headD 0) → (((terms j).headD 0)).testBit s = false := by
      apply (eventually_all_finset _).mpr
      exact fun s hs => avoid s (none s (Finset.mem_Ico.mp hs).2 (Finset.mem_Ico.mp hs).1)
    obtain ⟨B,hB⟩ := eventually_atTop.mp clean
    obtain ⟨j,hj,he⟩ := evens B
    obtain ⟨s,hs,hbit,hvisit⟩ := low_pivot he
    by_cases hK : K ≤ s
    · exact bounded s hK hvisit
    · have hfalse := hB j hj s (Finset.mem_Ico.mpr ⟨hs,by omega⟩) he
      simp_all
  obtain ⟨s,hsK,hs,hsR⟩ := pivot
  have vanish (k : ℕ) (hk : K ≤ k) :
      ∀ᶠ j : ℕ in atTop, 2 ∣ ((terms j).headD 0) → (((terms j).headD 0)).testBit k = false :=
    avoid k (fun hr => bounded k hk (hseen k (by omega) hr))
  have masks (k t : ℕ) (hk : K ≤ k) (ht : k<t) :
      (((2^s ||| 2^k) ||| 2^t) ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
    let v := (2^s ||| 2^k) ||| 2^t
    have ve : 2 ∣ v := by
      apply Nat.dvd_of_mod_eq_zero
      have hz : v.testBit 0 = false := by simp [v, ne_of_gt hs,
        show k ≠ 0 by omega, show t ≠ 0 by omega]
      simp only [Nat.testBit_zero, decide_eq_false_iff_not] at hz
      omega
    have vp : 1 < v := by
      have hb : v.testBit s = true := by simp [v, Nat.testBit_two_pow]
      have hi : 2^s ≤ v := le_of_not_gt fun h => by simp [Nat.testBit_lt_two_pow h] at hb
      exact lt_of_lt_of_le (Nat.one_lt_two_pow (by omega)) hi
    apply seen_from_neighbors vp ve
    intro B
    obtain ⟨T,hT⟩ := eventually_atTop.mp ((vanish k hk).and (vanish t (by omega)))
    obtain ⟨j,hj,he,hb⟩ := hsR (max B T)
    obtain ⟨hk0,ht0⟩ := hT j (by omega)
    refine ⟨j,by omega,he,?_⟩
    change popcount (((2^s ||| 2^k) ||| 2^t) &&& ((terms j).headD 0))=1
    rw [Nat.and_comm, Nat.and_or_distrib_left, Nat.and_or_distrib_left]
    simp only [Nat.and_two_pow, hb, hk0 he, ht0 he, Bool.toNat_true, Bool.toNat_false,
      one_mul, zero_mul, Nat.or_zero]
    exact count_power s
  apply bounded K (le_refl _)
  apply hseen K (by omega)
  apply late_of_large (P := fun x => 2 ∣ x ∧ x.testBit K = true)
  intro B
  let t := K+B+1
  let v := (2^s ||| 2^K) ||| 2^t
  have ht : K<t ∧ B<t := by dsimp [t]; omega
  have hb : v.testBit t = true := by simp [v,Nat.testBit_two_pow]
  have hi : 2^t ≤ v := le_of_not_gt fun h => by simp [Nat.testBit_lt_two_pow h] at hb
  have hz : v.testBit 0 = false := by simp [v, ne_of_gt hs,
    show K ≠ 0 by omega, show t ≠ 0 by omega]
  simp only [Nat.testBit_zero, decide_eq_false_iff_not] at hz
  refine ⟨v, by have := Nat.lt_two_pow_self (n := t); omega, masks K t le_rfl ht.1,
    Nat.dvd_of_mod_eq_zero (by omega), ?_⟩
  simp [v,Nat.testBit_two_pow]

theorem occupancy_of_even_recurrence (evens : ∀ B : ℕ, ∃ j ≥ B, 2 ∣ ((terms j).headD 0)) :
    OMA.R_oeis_a354087_R1.H1 :=
  occupancy_of_unbounded_powers (powers_of_even_recurrence evens)

lemma multiples_at_residue {u L r : ℕ} (hu : 1 < u) (ho : u%2=1) (hr : r < 2^L) (B : ℕ) :
    ∃ v > B, u ∣ v ∧ v % 2^L = r := by
  obtain ⟨a,b,ha⟩ := inverse_odd u L ho
  let z := r*a+2^L*(B+1)
  have eqn : u*z = r + (r*b+u*(B+1))*2^L := by
    calc
      u*z = r*(u*a)+u*(B+1)*2^L := by dsimp [z]; ring
      _ = _ := by rw [ha]; ring
  have hz : B < z := by
    have := Nat.mul_le_mul_right (B+1) (Nat.two_pow_pos L)
    dsimp [z]; omega
  exact ⟨u*z, lt_of_lt_of_le hz (Nat.le_mul_of_pos_left _ (by omega)), dvd_mul_right _ _,
    by rw [eqn, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]⟩

lemma odd_seen_from_evens (evenHits : ∀ v : ℕ, 1 < v → 2 ∣ v → (v ∈ Set.range (fun j : ℕ => (terms j).headD 0)))
    {u : ℕ} (hu : 1<u) (ho : u%2=1) : (u ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
  have bit : ∃ s : ℕ, 0<s ∧ u.testBit s = true := by
    by_contra! none
    have eq1 : u=1 := by
      apply Nat.eq_of_testBit_eq
      intro k
      cases k with
      | zero => simp [Nat.testBit_zero, ho]
      | succ k =>
        have hz := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega : k+1 ≠ 0))
        simp [none _ (by omega : 0 < k+1), hz]
    omega
  obtain ⟨s,hs,hbit⟩ := bit
  let L := u+1
  have hsmall : u<2^L := by dsimp [L]; have := Nat.lt_two_pow_self (n := u+1); omega
  have hlow : 2^s ≤ u := le_of_not_gt fun h => by simp [Nat.testBit_lt_two_pow h] at hbit
  have late : ∀ K : ℕ, ∃ j ≥ K, u ∣ ((terms j).headD 0) ∧ ((terms j).headD 0) % 2^L=2^s := by
    apply late_of_large (P := fun x => u ∣ x ∧ x%2^L=2^s)
    intro B
    obtain ⟨x,hx,hd,hres⟩ := multiples_at_residue hu ho (lt_of_le_of_lt hlow hsmall) (B+1)
    have hmod := Nat.mod_mod_of_dvd x (even_power (show 0<L by dsimp [L]; omega))
    rw [hres, Nat.mod_eq_zero_of_dvd (even_power hs)] at hmod
    exact ⟨x,by omega,evenHits x (by omega) (Nat.dvd_of_mod_eq_zero hmod.symm), hd,hres⟩
  obtain ⟨K,hK⟩ := escapes (u+1)
  obtain ⟨j,hj,hd,hres⟩ := late K
  by_contra never
  have unused : u ∉ terms j := fun hm => never (of_history hm hu)
  have hg : 1 < u.gcd (((terms j).headD 0)) := by rw [Nat.gcd_eq_left_iff_dvd.mpr hd]; exact hu
  have hbit' : popcount (u &&& ((terms j).headD 0))=1 := by
    rw [Nat.and_comm, common_bit hsmall hbit hres, count_power]
  have hle := least (by omega : 0<u) unused hg hbit'
  have hbig := hK (j+1) (by omega)
  change u+1 ≤ next (terms j) at hbig
  omega

theorem permutation_of_even_recurrence (evens : ∀ B : ℕ, ∃ j ≥ B, 2 ∣ ((terms j).headD 0)) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  have evenHits := even_seen_of_powers (powers_of_even_recurrence evens)
  apply OMA.R_oeis_a354087_R1.main (occupancy_of_even_recurrence evens)
  intro u L B hu ho hL
  apply late_of_large (P := fun x => u ∣ x ∧ x%2^L=1) _ B
  intro N
  have hone : 1 < 2^L := Nat.one_lt_two_pow (by omega)
  obtain ⟨v,hv,hd,hres⟩ := multiples_at_residue hu ho hone (N+1)
  have hmod := Nat.mod_mod_of_dvd v (even_power hL)
  rw [hres] at hmod
  exact ⟨v,by omega,odd_seen_from_evens evenHits (by omega) (by omega),hd,hres⟩


private theorem lengths (n : ℕ) : (terms n).length = n+2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

private theorem at_head (k : ℕ) : a (k+2) = (terms k).headD 0 := by
  rw [a, if_neg (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_reverse' (j := 2) (by rw [lengths]; omega)]
  change ((terms k)[0]?).getD 0 = (terms k).headD 0
  cases terms k <;> rfl


/-- The original permutation conjecture is equivalent to the recurrence of even heads. -/
theorem permutation_iff_even_recurrence :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ↔
      ∀ B : ℕ, ∃ j ≥ B, 2 ∣ (terms j).headD 0 := by
  refine ⟨?_, permutation_of_even_recurrence⟩
  intro perm B
  let M := ∑ i ∈ Finset.range (B+2), a i
  let v := 2*(M+1)
  obtain ⟨n, _, hn⟩ := perm.surjOn (show v ∈ {m : ℕ | 1 ≤ m} by dsimp [v]; omega)
  have hlarge : B+2 ≤ n := by
    by_contra! h
    have hle : a n ≤ M := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr h)
    dsimp [v] at hn
    omega
  refine ⟨n-2,by omega,?_⟩
  have hhead := at_head (n-2)
  rw [show n-2+2=n by omega, hn] at hhead
  exact hhead ▸ dvd_mul_right 2 (M+1)


/-! ## Consecutive multiples of three and binary residues on an odd tail

On an eventually odd tail, the two positions in any sufficiently large two-bit
even multiple of three must agree at all sufficiently late multiples of three.
Otherwise that even number would be forced into the history. The resulting
agreement forces each fixed bit to equal one: an exceptional zero would force
odd three-bit masks into the history and those would force a missing even mask.
Consequently both repeated visits to 9 modulo 12 and repeated adjacent pairs
of multiples of three characterize the original permutation conjecture. -/

lemma positive_pop {n : ℕ} (hn : 0<n) : 0 < popcount n := by
  have hh := Nat.getLast_digit_ne_zero 2 hn.ne'
  have hm := List.getLast_mem (l := Nat.digits 2 n) (Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne')
  have hlt := Nat.digits_lt_base (by decide : 1<2) hm
  have he : (Nat.digits 2 n).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne') = 1 := by omega
  exact List.count_pos_iff.mpr (he ▸ hm)

lemma odd_pop_one {n : ℕ} (ho : n%2=1) (hc : popcount n=1) : n=1 := by
  by_contra hn
  have hpos : 0<n := by omega
  have hhalf : 0<n/2 := by omega
  have hh := positive_pop hhalf
  unfold popcount at hc hh
  rw [Nat.digits_eq_cons_digits_div (by decide : 1<2) hpos.ne', ho, List.count_cons_self] at hc
  omega

lemma no_shared_high {j t : ℕ} (h : Odd (((terms j).headD 0))) (h' : Odd (((terms (j+1)).headD 0))) (ht : 0<t) :
    ¬((((terms j).headD 0)).testBit t=true ∧ (((terms (j+1)).headD 0)).testBit t=true) := by
  obtain ⟨_,_,_,hc⟩ := fresh (terms j) (heads j)
  change popcount (((terms (j+1)).headD 0) &&& ((terms j).headD 0)) = 1 at hc
  have ho : (((terms (j+1)).headD 0) &&& ((terms j).headD 0))%2=1 := by
    apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
    rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero, Nat.odd_iff.mp h, Nat.odd_iff.mp h']
    decide
  have he := odd_pop_one ho hc
  intro ⟨hb,hb'⟩
  have ht1 := congrArg (fun z : ℕ => z.testBit t) he
  have hf : (1:ℕ).testBit t=false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow ht.ne')
  change (((terms (j+1)).headD 0) &&& ((terms j).headD 0)).testBit t = (1:ℕ).testBit t at ht1
  rw [Nat.testBit_and,hb,hb',hf] at ht1
  contradiction

lemma force_at {v j : ℕ} (hv : 1<v) (late : v<((terms (j+1)).headD 0)) (g : 1<v.gcd (((terms j).headD 0)))
    (hbits : popcount (v &&& ((terms j).headD 0))=1) : (v ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
  by_contra! never
  have hnot : v ∉ terms j := by
    intro hm
    obtain ⟨i,hi⟩ := of_history hm hv
    exact never ⟨i,hi⟩
  exact (Nat.not_le.mpr late) (least (by omega) hnot g hbits)

lemma coprime_three_neighbor {x v : ℕ} (hv : 0<v) (hd : 3 ∣ x) (hd' : 3 ∣ v) :
    1 < v.gcd x :=
  lt_of_lt_of_le (by decide : 1<3) (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hv) (Nat.dvd_gcd hd' hd))

/-- Positions 2i have weight 1 modulo 3. -/

lemma b_rem (i : ℕ) : (2^(2*i)) % 3=1 := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h : (2^(2*(i+1)))=(2^(2*i))*4 := by rw [Nat.mul_add, pow_add]; rfl
    rw [h,Nat.mul_mod,ih]

lemma b_large (i : ℕ) : i < (2^(2*i)) := by
  have h := Nat.lt_two_pow_self (n := 2*i)
  omega

lemma b_strict {i j : ℕ} (h : i < j) : (2^(2*i))<(2^(2*j)) :=
  Nat.pow_lt_pow_right (by decide) (by omega)

lemma odd_mask (i j : ℕ) (hi : 0 < i) (hij : i < j) :
    1 + (2^(2*i)) + (2^(2*j)) = (1 ||| (2^(2*i))) ||| (2^(2*j)) := by
  have hl : 1 < (2^(2*i)) := by have := b_large i; omega
  have hj : 1+(2^(2*i)) < (2^(2*j)) := by
    have h : 2^(2*i+1) ≤ (2^(2*j)) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at h
    change (2^(2*i)) * 2 ≤ (2^(2*j)) at h
    omega
  rw [Nat.add_comm (1+(2^(2*i))) ((2^(2*j))), high_or hj, Nat.or_comm ((2^(2*j))), Nat.add_comm 1 ((2^(2*i))),
    high_or hl,Nat.or_comm ((2^(2*i)))]

lemma even_mask (i j k : ℕ) (hij : i < j) (hjk : j < k) :
    (2^(2*i))+(2^(2*j))+(2^(2*k)) = ((2^(2*i)) ||| (2^(2*j))) ||| (2^(2*k)) := by
  have h1 := b_strict hij
  have h2 : (2^(2*i)) + (2^(2*j)) < (2^(2*k)) := by
    have h : 2^(2*j+1) ≤ (2^(2*k)) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at h
    change (2^(2*j)) * 2 ≤ (2^(2*k)) at h
    omega
  rw [Nat.add_comm ((2^(2*i))+(2^(2*j))) ((2^(2*k))), high_or h2, Nat.or_comm ((2^(2*k))), Nat.add_comm ((2^(2*i))) ((2^(2*j))),
    high_or h1, Nat.or_comm ((2^(2*j)))]

lemma three_odd_mask (i j : ℕ) : 3 ∣ 1+(2^(2*i))+(2^(2*j)) := by
  apply Nat.dvd_of_mod_eq_zero
  simp [Nat.add_mod, b_rem]

lemma three_even_mask (i j k : ℕ) : 3 ∣ (2^(2*i))+(2^(2*j))+(2^(2*k)) := by
  apply Nat.dvd_of_mod_eq_zero
  simp [Nat.add_mod, b_rem]


lemma odd_compatible {x i j : ℕ} (h : Odd x) (hi : 0 < i) (hij : i < j)
    (h1 : x.testBit (2*i) = false) (h2 : x.testBit (2*j) = false) :
    popcount ((1+(2^(2*i))+(2^(2*j))) &&& x) = 1 := by
  rw [odd_mask i j hi hij, Nat.and_comm, Nat.and_or_distrib_left, Nat.and_or_distrib_left]
  have hone : x &&& 1 = 1 := by
    change x &&& 2^0 = 1
    rw [Nat.and_two_pow, Nat.testBit_zero, Nat.odd_iff.mp h]
    decide
  simp only [ Nat.and_two_pow,h1,h2,Bool.toNat_false,zero_mul,Nat.or_zero,hone]
  decide

lemma even_compatible {x i j k : ℕ} (hij : i < j) (hjk : j < k)
    (h : (x.testBit (2*i)).toNat + (x.testBit (2*j)).toNat + (x.testBit (2*k)).toNat = 1) :
    popcount (((2^(2*i))+(2^(2*j))+(2^(2*k))) &&& x) = 1 := by
  rw [even_mask i j k hij hjk, Nat.and_comm, Nat.and_or_distrib_left, Nat.and_or_distrib_left]
  simp only [Nat.and_two_pow]
  cases hi : x.testBit (2*i) <;> cases hj : x.testBit (2*j) <;> cases hk : x.testBit (2*k) <;>
    simp_all [count_power]

lemma masks_conflict {M : ℕ} (bounded : ∀ v > M, 2 ∣ v → ¬(v ∈ Set.range (fun j : ℕ => (terms j).headD 0)))
    (masks : ∀ {i t : ℕ}, M < i → i < t → ((1+(2^(2*i))+(2^(2*t))) ∈ Set.range (fun j : ℕ => (terms j).headD 0))) : False := by
  let i := M+1
  let j := i+1
  let k := j+1
  have hi : M < i := by dsimp [i]; omega
  have hij : i < j := by dsimp [j]; omega
  have hjk : j < k := by dsimp [k]; omega
  let E := (2^(2*i))+(2^(2*j))+(2^(2*k))
  have leE : 2^(2*i) ≤ E :=
    (Nat.le_add_right _ (2^(2*j))).trans (Nat.le_add_right _ (2^(2*k)))
  have hbig : M < E ∧ 1 < E :=
    ⟨(hi.trans (b_large i)).trans_le leE,
     ((show 1 ≤ i by omega).trans_lt (b_large i)).trans_le leE⟩
  have ed : 2 ∣ E := dvd_add (dvd_add (even_power (by omega : 0<2*i))
    (even_power (by omega : 0<2*j))) (even_power (by omega : 0<2*k))
  obtain ⟨K,hK⟩ := escapes (E+1)
  have many : ∀ A : ℕ, ∃ l ≥ A, 3 ∣ ((terms l).headD 0) ∧ popcount (E &&& ((terms l).headD 0))=1 := by
    apply late_of_large (P := fun x => 3 ∣ x ∧ popcount (E &&& x)=1)
    intro R
    let t := k+R+1
    have ht : k<t ∧ R<t := by dsimp [t]; omega
    let y := 1+(2^(2*i))+(2^(2*t))
    have hy := masks hi (show i < t by omega)
    have positiveBit (v : ℕ) (hv : 0 < v) : (1:ℕ).testBit (2*v) = false :=
      Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
    have bit (v : ℕ) (hv : 0<v) :
        y.testBit (2*v) = (decide (i=v) || decide (t=v)) := by
      dsimp only [y]
      rw [odd_mask i t (by omega) (by omega), Nat.testBit_or, Nat.testBit_or, positiveBit v hv]
      simp [Nat.testBit_two_pow]
    have hRy : R ≤ y := (ht.2.trans (b_large t)).le.trans (Nat.le_add_left _ _)
    refine ⟨y,hRy,hy,three_odd_mask i t,?_⟩
    apply even_compatible hij hjk
    rw [bit i (by omega), bit j (by omega), bit k (by omega)]
    simp [show i≠j by omega, show i≠k by omega, show t≠j by omega, show t≠k by omega]
  obtain ⟨l,hl,hd,hbits⟩ := many K
  have late : E+1 ≤ ((terms (l+1)).headD 0) := hK (l+1) (by omega)
  exact bounded E hbig.1 ed (force_at hbig.2 (by omega : E < ((terms (l+1)).headD 0))
    (coprime_three_neighbor (by omega) hd (three_even_mask i j k)) hbits)



theorem prime_edges_of_permutation (perm : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m})
    {p : ℕ} (hp : p.Prime) : ∀ B : ℕ, ∃ j ≥ B, p ∣ ((terms j).headD 0) ∧ p ∣ ((terms (j+1)).headD 0) := by
  intro B
  let M := ∑ i ∈ Finset.range (B+2), a i
  let k := M+1
  let v := p^k
  have hpow : 2^k ≤ v := Nat.pow_le_pow_left hp.two_le k
  have hgt : M < v := by have := Nat.lt_two_pow_self (n := k); dsimp [k] at *; omega
  obtain ⟨n,_,hn⟩ := perm.surjOn (show v ∈ {m : ℕ | 1 ≤ m} by change 1 ≤ v; omega)
  have hlarge : B+2 ≤ n := by
    by_contra! h
    have hm : a n ≤ M := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr h)
    omega
  let j := n-2
  have hj : B ≤ j := by dsimp [j]; omega
  have hhead : ((terms j).headD 0)=v := by
    have hh := at_head j
    rw [show j+2=n by dsimp [j]; omega, hn] at hh
    exact hh.symm
  obtain ⟨_,_,hg,_⟩ := fresh (terms j) (heads j)
  change 1 < (((terms (j+1)).headD 0)).gcd (((terms j).headD 0)) at hg
  obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hg)
  have hrp := hd.trans (Nat.gcd_dvd_right (((terms (j+1)).headD 0)) (((terms j).headD 0)))
  rw [hhead] at hrp
  obtain rfl : r=p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrp)
  refine ⟨j,hj,?_,hd.trans (Nat.gcd_dvd_left _ _)⟩
  rw [hhead]
  exact dvd_pow_self _ (by dsimp [k]; omega)


open Filter

lemma different_bits {x i j : ℕ} (hne : i≠j) (ha : x.testBit i ≠ x.testBit j) :
    popcount ((2^i+2^j) &&& x) = 1 := by
  have hh : 2^i+2^j = 2^i ||| 2^j := by
    rcases lt_or_gt_of_ne hne with h | h
    · rw [Nat.add_comm, high_or (Nat.pow_lt_pow_right (by decide : 1<2) h), Nat.or_comm]
    · exact high_or (Nat.pow_lt_pow_right (by decide : 1<2) h)
  rw [hh,Nat.and_comm,Nat.and_or_distrib_left,Nat.and_two_pow,Nat.and_two_pow]
  cases hb : x.testBit i <;> cases hc : x.testBit j <;> simp_all [count_power]

lemma sync_pair {M i j : ℕ} (bounded : ∀ v > M, 2 ∣ v → ¬(v ∈ Set.range (fun j : ℕ => (terms j).headD 0)))
    (hi : 0 < i) (hj : 0<j) (hne : i≠j) (large : M<2^i+2^j)
    (hd : 3 ∣ 2^i+2^j) :
    ∀ᶠ l : ℕ in atTop, 3 ∣ ((terms l).headD 0) → (((terms l).headD 0)).testBit i=(((terms l).headD 0)).testBit j := by
  obtain ⟨K,hK⟩ := escapes (2^i+2^j+1)
  filter_upwards [eventually_ge_atTop K] with l hl hg
  by_contra bad
  have hlate : 2^i+2^j+1 ≤ ((terms (l+1)).headD 0) := hK _ (by omega)
  have hp := Nat.two_pow_pos i
  have hp' := Nat.two_pow_pos j
  exact bounded _ large (dvd_add (even_power hi) (even_power hj)) (force_at (by omega)
    (by omega : 2^i+2^j < ((terms (l+1)).headD 0)) (coprime_three_neighbor (by omega) hg hd)
    (different_bits hne bad))

lemma opposite_sum (a b : ℕ) : 3 ∣ 2^(2*a)+2^(2*b+1) := by
  apply Nat.dvd_of_mod_eq_zero
  rw [pow_succ,Nat.add_mod,Nat.mul_mod]
  rw [show 2^(2*a)%3=1 from b_rem a, show 2^(2*b)%3=1 from b_rem b]

lemma sync_to_even_position {M : ℕ} (bounded : ∀ v > M, 2 ∣ v → ¬(v ∈ Set.range (fun j : ℕ => (terms j).headD 0)))
    {s i : ℕ} (hs : 0<s) (hi : M < i) :
    ∀ᶠ l : ℕ in atTop, 3 ∣ ((terms l).headD 0) → (((terms l).headD 0)).testBit s=(((terms l).headD 0)).testBit (2*i) := by
  have big := b_large i
  change i < 2^(2*i) at big
  rcases Nat.even_or_odd s with ⟨a,ha⟩ | ⟨a,ha⟩
  · let q := 2*(M+s+i+1)+1
    have hq : M<q ∧ s<q ∧ 2*i<q := by dsimp [q]; omega
    have hpow : q < 2^q := Nat.lt_two_pow_self
    have ha' : s=2*a := by omega
    have x := sync_pair (i := s) (j := q) bounded hs (by omega : 0<q) (by omega) (lt_of_lt_of_le (hq.1.trans hpow) (Nat.le_add_left _ _))
      (ha' ▸ opposite_sum a (M+s+i+1))
    have y := sync_pair (i := 2*i) (j := q) bounded (by omega : 0<2*i) (by omega : 0<q) (by omega) (lt_of_lt_of_le (hq.1.trans hpow) (Nat.le_add_left _ _))
      (opposite_sum i (M+s+i+1))
    filter_upwards [x,y] with l hx hy hp
    exact (hx hp).trans (hy hp).symm
  · have ha' : s=2*a+1 := by omega
    have hd : 3 ∣ 2^s+2^(2*i) := by simpa only [ha', Nat.add_comm (2^(2*a+1))] using opposite_sum i a
    exact sync_pair (i := s) (j := 2*i) bounded hs (by omega) (by omega) (lt_of_lt_of_le (hi.trans big) (Nat.le_add_left _ _)) hd

/-- On a hypothetical all-odd tail, each fixed positive bit is eventually
one whenever the head is divisible by three. -/
theorem bits_of_three_on_odd_tail (tail : ∃ B, ∀ j ≥ B, Odd (((terms j).headD 0))) {s : ℕ} (hs : 0<s) :
    ∀ᶠ l : ℕ in atTop, 3 ∣ ((terms l).headD 0) → (((terms l).headD 0)).testBit s = true := by
  obtain ⟨B,hB⟩ := tail
  let M := ∑ j ∈ Finset.range B, ((terms j).headD 0)
  have bound (v : ℕ) (hv : M<v) (he : 2 ∣ v) : ¬(v ∈ Set.range (fun j : ℕ => (terms j).headD 0)) := by
    rintro ⟨j,rfl⟩
    by_cases hj : B ≤ j
    · exact (Nat.not_even_iff_odd.mpr (hB j hj)) (even_iff_two_dvd.mpr he)
    · have hle : ((terms j).headD 0) ≤ M := Finset.single_le_sum (f := fun j : ℕ => (terms j).headD 0) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
      exact (Nat.not_lt_of_ge hle) hv
  by_contra fail
  rw [eventually_atTop] at fail
  push Not at fail
  apply masks_conflict bound
  intro i t hi ht
  let y := 1+(2^(2*i))+(2^(2*t))
  obtain ⟨K,hK⟩ := escapes (y+1)
  have sync := (sync_to_even_position bound hs hi).and (sync_to_even_position bound hs (hi.trans ht))
  obtain ⟨L,hL⟩ := eventually_atTop.mp sync
  obtain ⟨j,hj,hd,hbit⟩ := fail (B+K+L)
  obtain ⟨h1,h2⟩ := hL j (by omega)
  have z1 : (((terms j).headD 0)).testBit (2*i)=false := by cases hh : (((terms j).headD 0)).testBit s <;> simp_all
  have z2 : (((terms j).headD 0)).testBit (2*t)=false := by cases hh : (((terms j).headD 0)).testBit s <;> simp_all
  have hp : 1<y := (show 1 < 1 + 2^(2*i) from Nat.lt_add_of_pos_right (Nat.two_pow_pos _)).trans_le (Nat.le_add_right _ _)
  have late : y+1 ≤ ((terms (j+1)).headD 0) := hK _ (by omega)
  exact force_at hp (by omega : y < ((terms (j+1)).headD 0)) (coprime_three_neighbor (by omega) hd (three_odd_mask i t))
    (odd_compatible (hB j (by omega)) (by omega) ht z1 z2)

/-- On an eventually odd tail, multiples of three eventually have all their
low bits set, at every fixed precision. -/
theorem residues_of_three_on_odd_tail (tail : ∃ B, ∀ j ≥ B, Odd (((terms j).headD 0))) (L : ℕ) :
    ∀ᶠ j : ℕ in atTop, 3 ∣ ((terms j).headD 0) → ((terms j).headD 0) % 2^L = 2^L-1 := by
  obtain ⟨K,hK⟩ := tail
  have hb : ∀ᶠ j : ℕ in atTop, ∀ s ∈ Finset.range L, 3 ∣ ((terms j).headD 0) → (((terms j).headD 0)).testBit s=true := by
    apply (eventually_all_finset _).mpr
    intro s _
    cases s with
    | zero =>
      filter_upwards [eventually_ge_atTop K] with j hj _
      exact Nat.mod_two_eq_one_iff_testBit_zero.mp (Nat.odd_iff.mp (hK j hj))
    | succ s => exact bits_of_three_on_odd_tail ⟨K,hK⟩ (by omega)
  filter_upwards [hb] with j hbits hd
  apply Nat.eq_of_testBit_eq
  intro s
  rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one]
  by_cases h : s<L
  · rw [hbits s (Finset.mem_range.mpr h) hd]; simp [h]
  · simp [h]

theorem permutation_iff_nine_mod_twelve :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ↔
      ∀ B : ℕ, ∃ j ≥ B, ((terms j).headD 0) % 12 = 9 := by
  constructor
  · intro perm B
    let M := ∑ i ∈ Finset.range (B+2), a i
    let v := 12*M+9
    have hv : M<v := by dsimp [v]; omega
    obtain ⟨n,_,hn⟩ := perm.surjOn (show v ∈ {m : ℕ | 1 ≤ m} by change 1 ≤ v; omega)
    have hlarge : B+2 ≤ n := by
      by_contra! h
      have hm : a n ≤ M := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr h)
      omega
    have hh := at_head (n-2)
    rw [show n-2+2=n by omega, hn] at hh
    refine ⟨n-2,by omega,?_⟩
    rw [← hh]; dsimp [v]; omega
  · intro recurrent
    apply permutation_of_even_recurrence
    by_contra fail
    push Not at fail
    obtain ⟨B,hB⟩ := fail
    have oddTail : ∃ K, ∀ j ≥ K, Odd (((terms j).headD 0)) :=
      ⟨B,fun j hj => Nat.not_even_iff_odd.mp (fun he => hB j hj he.two_dvd)⟩
    obtain ⟨K,hK⟩ := eventually_atTop.mp (residues_of_three_on_odd_tail oddTail 2)
    obtain ⟨j,hj,hv⟩ := recurrent K
    have h3 : 3 ∣ ((terms j).headD 0) := by omega
    have hc : ((terms j).headD 0)%4=3 := hK j hj h3
    omega

/-- The binary expansion of a sum of distinct powers of two records exactly its summands. -/
private theorem bit_of_mask (S : Finset ℕ) (k : ℕ) :
    (∑ i ∈ S, (2:ℕ)^i).testBit k = true ↔ k ∈ S := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset]
  simp

private theorem mask_one_intersection {S : Finset ℕ} {x a : ℕ}
    (one : ∀ k : ℕ, (k ∈ S ∧ x.testBit k = true) ↔ k = a) :
    popcount ((∑ i ∈ S, (2:ℕ)^i) &&& x) = 1 := by
  have h : (∑ i ∈ S, (2:ℕ)^i) &&& x = 2^a := by
    apply Nat.eq_of_testBit_eq
    intro k
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.testBit_and, Bool.and_eq_true, bit_of_mask, Nat.testBit_two_pow, decide_eq_true_eq]
    exact (one k).trans eq_comm
  rw [h, count_power]

private theorem mask_mod_card {p : ℕ} (S : Finset ℕ)
    (weights : ∀ i ∈ S, (2:ℕ)^i ≡ 1 [MOD p]) :
    (∑ i ∈ S, (2:ℕ)^i) ≡ S.card [MOD p] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert k S hk ih =>
    rw [Finset.sum_insert hk, Finset.card_insert_of_notMem hk, Nat.add_comm S.card]
    exact (weights k (by simp)).add (ih (fun i hi => weights i (by simp [hi])))

private theorem infinitely_many_unit_positions {p : ℕ} (ho : Odd p) (hp : 0 < p) :
    {i : ℕ | 0 < i ∧ (2:ℕ)^i ≡ 1 [MOD p]}.Infinite := by
  let f := fun i : ℕ => p.totient * (i+1)
  have hpos := Nat.totient_pos.mpr hp
  have inj : Function.Injective f := by
    intro i j h
    change p.totient * (i+1) = p.totient * (j+1) at h
    have := Nat.eq_of_mul_eq_mul_left hpos h
    omega
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨i,rfl⟩
  refine ⟨Nat.mul_pos hpos (by omega),?_⟩
  change 2^(p.totient*(i+1)) ≡ 1 [MOD p]
  rw [pow_mul]
  simpa using (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr ho)).pow (i+1)

/-- For multiples of an odd integer on an odd tail, the limiting binary expansions
cannot have infinitely many zero bits at positions of weight one modulo that integer. -/
private theorem no_infinite_zero_positions {p B M : ℕ} (hp : 2 < p)
    (odd : ∀ j ≥ B, Odd ((terms j).headD 0))
    (bound : ∀ v > M, 2 ∣ v → v ∉ Set.range (fun j : ℕ => (terms j).headD 0))
    (u : Ultrafilter ℕ) (index : ℕ → ℕ)
    (lateIndex : ∀ n, n ≤ index n) (cofinal : (u : Filter ℕ) ≤ atTop)
    (divides : ∀ n, p ∣ (terms (index n)).headD 0)
    (S : Set ℕ) (inf : S.Infinite)
    (weights : ∀ i ∈ S, 0 < i ∧ (2:ℕ)^i ≡ 1 [MOD p])
    (zeros : ∀ i ∈ S, ∀ᶠ n in u, ((terms (index n)).headD 0).testBit i = false) : False := by
  classical
  let mask := fun A : Finset ℕ => ∑ i ∈ A, (2:ℕ)^i
  have common {v x : ℕ} (hv : 0 < v) (h1 : p ∣ v) (h2 : p ∣ x) : 1 < v.gcd x :=
    (show 1 < p by omega).trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hv) (Nat.dvd_gcd h1 h2))
  have oddSeen (A : Finset ℕ) (sub : (A : Set ℕ) ⊆ S) (card : A.card = p-1) :
      let T := insert 0 A
      p ∣ mask T ∧ mask T ∈ Set.range (fun j : ℕ => (terms j).headD 0) := by
    let T := insert 0 A
    have nz : 0 ∉ A := by
      intro hh
      exact Nat.lt_irrefl 0 (weights 0 (sub hh)).1
    have hd : p ∣ mask T := by
      have h := mask_mod_card (p := p) T (by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simp [Nat.ModEq]
        · exact (weights i (sub hi)).2)
      have hc : T.card=p := by rw [Finset.card_insert_of_notMem nz,card]; omega
      exact Nat.modEq_zero_iff_dvd.mp (h.trans (by rw [hc]; simp [Nat.ModEq]))
    have hn : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i,hi⟩ := hn
    have hgt : 1 < mask T := by
      have hle := Finset.lt_geomSum_of_mem (by decide : 2 ≤ 2) (show i ∈ T from Finset.mem_insert_of_mem hi)
      exact (show 1 ≤ i from (weights i (sub hi)).1).trans_lt hle
    obtain ⟨K,hK⟩ := escapes (mask T+1)
    have hz := (eventually_all_finset A).mpr (fun i hi => zeros i (sub hi))
    have hb := (eventually_ge_atTop (max B K)).filter_mono cofinal
    obtain ⟨n,hn,hbits⟩ := (hb.and hz).exists
    have jbig := lateIndex n
    have hodd := odd (index n) (by omega)
    have bits : popcount (mask T &&& (terms (index n)).headD 0) = 1 := by
      apply mask_one_intersection (a := 0)
      intro k
      constructor
      · rintro ⟨hk, hb⟩
        rcases Finset.mem_insert.mp hk with hk | hk
        · exact hk
        · rw [hbits k hk] at hb
          contradiction
      · rintro rfl
        exact ⟨Finset.mem_insert_self _ _,Nat.mod_two_eq_one_iff_testBit_zero.mp (Nat.odd_iff.mp hodd)⟩
    have hnext := hK (index n+1) (by omega)
    change p ∣ mask T ∧ mask T ∈ Set.range (fun j : ℕ => (terms j).headD 0)
    exact ⟨hd, force_at hgt (Nat.lt_of_succ_le hnext) (common (Nat.zero_lt_of_lt hgt) hd (divides n)) bits⟩
  -- Choose a missing even multiple with p set bits, then force it.
  have distant := inf.sdiff (Set.finite_Iic (M+1))
  obtain ⟨E,subE,cardE⟩ := distant.exists_subset_card_eq p
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < E.card by omega)
  have hlarge : M < mask E ∧ 1 < mask E := by
    have h1 := (subE ha).2
    have h2 := Finset.lt_geomSum_of_mem (by decide : 2 ≤ 2) ha
    change ¬ a ≤ M+1 at h1
    change a < mask E at h2
    omega
  have evenE : 2 ∣ mask E := by
    exact Finset.dvd_sum (fun i hi => even_power (weights i (subE hi).1).1)
  have divE : p ∣ mask E := by
    have h := mask_mod_card (p := p) E (fun i hi => (weights i (subE hi).1).2)
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (by rw [cardE]; simp [Nat.ModEq]))
  obtain ⟨K,hK⟩ := escapes (mask E+1)
  have often : ∀ L : ℕ, ∃ j ≥ L, p ∣ (terms j).headD 0 ∧ popcount (mask E &&& (terms j).headD 0) = 1 := by
    apply late_of_large (P := fun v => p ∣ v ∧ popcount (mask E &&& v)=1)
    intro R
    have outside := inf.sdiff (E.finite_toSet.union (Set.finite_Iic R))
    obtain ⟨D,subD,cardD⟩ := outside.exists_subset_card_eq (p-2)
    have disj {k} (hk : k ∈ D) : k ∉ E ∧ R < k := by
      have h := (subD hk).2
      change ¬ (k ∈ E ∨ k ≤ R) at h
      exact ⟨fun hE => h (Or.inl hE), Nat.lt_of_not_ge (fun hle => h (Or.inr hle))⟩
    let A := insert a D
    have subA : (A : Set ℕ) ⊆ S := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact (subE ha).1
      · exact (subD hk).1
    have cardA : A.card=p-1 := by
      rw [Finset.card_insert_of_notMem (fun h => (disj h).1 ha),cardD]
      omega
    obtain ⟨hd,hs⟩ := oddSeen A subA cardA
    obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0<D.card by omega)
    let T := insert 0 A
    have htT : t ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
    have large : R ≤ mask T := ((disj ht).2.trans (Finset.lt_geomSum_of_mem (by decide : 2 ≤ 2) htT)).le
    refine ⟨mask T,large,hs,hd,?_⟩
    apply mask_one_intersection (a := a)
    intro k
    rw [show (mask T).testBit k = true ↔ k ∈ T from bit_of_mask T k]
    constructor
    · rintro ⟨hkE,hkT⟩
      rcases Finset.mem_insert.mp hkT with rfl | hkA
      · exact False.elim ((Nat.lt_irrefl 0) (weights 0 (subE hkE).1).1)
      · rcases Finset.mem_insert.mp hkA with eq | hkD
        · exact eq
        · exact False.elim ((disj hkD).1 hkE)
    · rintro rfl
      exact ⟨ha, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  obtain ⟨j,hj,hd,hbits⟩ := often K
  have late := hK (j+1) (by omega)
  exact bound (mask E) hlarge.1 evenE (force_at hlarge.2 (by omega)
    (common (by omega) divE hd) hbits)

/-- Even if the two primes differ, adjacent terms with these fixed divisors
arbitrarily late force the entire permutation. -/
theorem permutation_of_recurrent_neighbor_factors {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (recurrent : ∀ B : ℕ, ∃ j ≥ B, p ∣ (terms j).headD 0 ∧ q ∣ (terms (j+1)).headD 0) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  classical
  apply permutation_of_even_recurrence
  by_cases htwo : p=2
  · subst p
    exact fun B => (recurrent B).imp fun j hj => ⟨hj.1,hj.2.1⟩
  by_cases hq2 : q=2
  · subst q
    intro B
    obtain ⟨j,hj,_,he⟩ := recurrent B
    exact ⟨j+1,by omega,he⟩
  by_contra fail
  push Not at fail
  obtain ⟨B,hB⟩ := fail
  have odd (j : ℕ) (hj : B ≤ j) : Odd ((terms j).headD 0) :=
    Nat.not_even_iff_odd.mp fun he => hB j hj he.two_dvd
  let M := ∑ i ∈ Finset.range B, (terms i).headD 0
  have bound (v : ℕ) (hv : M < v) (he : 2 ∣ v) : v ∉ Set.range (fun j : ℕ => (terms j).headD 0) := by
    rintro ⟨j,rfl⟩
    by_cases hj : B ≤ j
    · exact hB j hj he
    · exact (Nat.not_lt_of_ge (Finset.single_le_sum (f := fun i => (terms i).headD 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_of_not_ge hj)))) hv
  choose index late left right using recurrent
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have cofinal : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let W := {i : ℕ | 0 < i ∧ (2:ℕ)^i ≡ 1 [MOD p*q]}
  let L := {i ∈ W | ∀ᶠ n in u, ((terms (index n)).headD 0).testBit i = false}
  let R := {i ∈ W | ∀ᶠ n in u, ((terms (index n+1)).headD 0).testBit i = false}
  have cover : W ⊆ L ∪ R := by
    intro i hi
    have split : ∀ᶠ n in u, ((terms (index n)).headD 0).testBit i = false ∨
        ((terms (index n+1)).headD 0).testBit i = false := by
      filter_upwards [(eventually_ge_atTop B).filter_mono cofinal] with n hn
      have hj : B ≤ index n := hn.trans (late n)
      have h := no_shared_high (odd _ hj) (odd _ (by omega)) hi.1
      cases ha : ((terms (index n)).headD 0).testBit i <;>
        cases hb : ((terms (index n+1)).headD 0).testBit i <;> simp_all
    rcases Ultrafilter.eventually_or.mp split with hl | hr
    · exact Or.inl ⟨hi,hl⟩
    · exact Or.inr ⟨hi,hr⟩
  have infW : W.Infinite := infinitely_many_unit_positions ((hp.odd_of_ne_two htwo).mul (hq.odd_of_ne_two hq2)) (Nat.mul_pos hp.pos hq.pos)
  have greater : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm htwo)
  have greaterQ : 2 < q := lt_of_le_of_ne hq.two_le (Ne.symm hq2)
  rcases Set.infinite_union.mp (infW.mono cover) with hl | hr
  · exact no_infinite_zero_positions greater odd bound u index late cofinal left L hl
      (fun _ hi => ⟨hi.1.1, hi.1.2.of_dvd (dvd_mul_right p q)⟩) (fun _ hi => hi.2)
  · exact no_infinite_zero_positions greaterQ odd bound u (fun n => index n+1) (fun n => (late n).trans (by omega))
      cofinal right R hr (fun _ hi => ⟨hi.1.1, hi.1.2.of_dvd (dvd_mul_left q p)⟩) (fun _ hi => hi.2)

/-- Any prescribed prime can serve as the common divisor in the adjacent-pair criterion. -/
theorem permutation_iff_prime_edges {p : ℕ} (hp : p.Prime) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ↔
      ∀ B : ℕ, ∃ j ≥ B, p ∣ (terms j).headD 0 ∧ p ∣ (terms (j+1)).headD 0 :=
  ⟨fun perm => prime_edges_of_permutation perm hp, permutation_of_recurrent_neighbor_factors hp hp⟩

/-- In a counterexample, for every fixed bound, at least one endpoint of every
sufficiently late edge has all of its prime divisors above that bound. -/
theorem not_permutation_iff_neighbor_minFac_escape :
    (¬ Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}) ↔
      Tendsto (fun j : ℕ => max ((terms j).headD 0).minFac ((terms (j+1)).headD 0).minFac)
        atTop atTop := by
  classical
  constructor
  · intro nonperm
    apply tendsto_atTop.mpr
    intro C
    have exclude (p q : ℕ) : ∀ᶠ j : ℕ in atTop,
        ¬ (((terms j).headD 0).minFac = p ∧ ((terms (j+1)).headD 0).minFac = q) := by
      by_contra fail
      have often := frequently_atTop.mp (not_eventually.mp fail)
      have values (B : ℕ) : ∃ j ≥ B, ((terms j).headD 0).minFac=p ∧ ((terms (j+1)).headD 0).minFac=q := by
        obtain ⟨j,hj,h⟩ := often B
        exact ⟨j,hj,Classical.not_not.mp h⟩
      obtain ⟨j,_,hl,hr⟩ := values 0
      have hp : p.Prime := hl ▸ Nat.minFac_prime (ne_of_gt (heads j))
      have hq : q.Prime := hr ▸ Nat.minFac_prime (ne_of_gt (heads (j+1)))
      apply nonperm (permutation_of_recurrent_neighbor_factors hp hq ?_)
      intro B
      obtain ⟨i,hi,hl,hr⟩ := values B
      exact ⟨i,hi,hl ▸ Nat.minFac_dvd _,hr ▸ Nat.minFac_dvd _⟩
    have both := (eventually_all_finset (Finset.range C)).mpr (fun p _ =>
      (eventually_all_finset (Finset.range C)).mpr (fun q _ => exclude p q))
    filter_upwards [both] with j hj
    by_contra! h
    exact hj _ (Finset.mem_range.mpr (lt_of_le_of_lt (le_max_left _ _) h)) _
      (Finset.mem_range.mpr (lt_of_le_of_lt (le_max_right _ _) h)) ⟨rfl,rfl⟩
  · intro escape perm
    obtain ⟨B,hB⟩ := eventually_atTop.mp ((tendsto_atTop.mp escape) 3)
    obtain ⟨j,hj,h1,h2⟩ := prime_edges_of_permutation perm Nat.prime_two B
    have left : ((terms j).headD 0).minFac = 2 := (Nat.minFac_eq_two_iff _).mpr h1
    have right : ((terms (j+1)).headD 0).minFac = 2 := (Nat.minFac_eq_two_iff _).mpr h2
    have h := hB j hj
    change 3 ≤ max ((terms j).headD 0).minFac ((terms (j+1)).headD 0).minFac at h
    rw [left,right] at h
    exact (by decide : ¬ 3 ≤ max 2 2) h

theorem permutation_iff_three_edges :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ↔
      ∀ B : ℕ, ∃ j ≥ B, 3 ∣ (terms j).headD 0 ∧ 3 ∣ (terms (j+1)).headD 0 :=
  permutation_iff_prime_edges Nat.prime_three

/-- On an eventually odd trajectory, the prime divisors cannot all escape. -/
def H1 : Prop :=
  (∃ B : ℕ, ∀ j ≥ B, Odd ((terms j).headD 0)) →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ∀ B : ℕ, ∃ j ≥ B, p ∣ (terms j).headD 0

/-- Repeated visits to multiples of a fixed odd prime force even terms to recur. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    (∀ B : ℕ, ∃ j ≥ B, p ∣ (terms j).headD 0) →
    ∀ B : ℕ, ∃ j ≥ B, 2 ∣ (terms j).headD 0

theorem main : H1 → H2 → OMA.R_oeis_a354087_R1.H1 := by
  intro recurrence returnToEven
  apply occupancy_of_even_recurrence
  by_contra noEven
  push Not at noEven
  obtain ⟨B, hB⟩ := noEven
  have oddTail : ∀ j ≥ B, Odd ((terms j).headD 0) := by
    intro j hj
    exact Nat.not_even_iff_odd.mp (fun he => hB j hj he.two_dvd)
  obtain ⟨p, hp, hp2, often⟩ := recurrence ⟨B, oddTail⟩
  obtain ⟨j, hj, even⟩ := returnToEven p hp hp2 often B
  exact hB j hj even

end OMA.R_oeis_a354087_R1_H1_R1