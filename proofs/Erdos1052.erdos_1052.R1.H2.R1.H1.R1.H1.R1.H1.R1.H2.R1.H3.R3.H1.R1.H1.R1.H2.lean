import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1

/-! After cancelling the eight prescribed primes, the unused odd factors are 5, 11, 13 and 17.
A least remaining prime consumes the odd part of its successor and enters the unused list.
To bound the remaining abundance, attach each successor to an internal prime factor whenever
possible. The terminal primes below a cutoff are enumerated and the higher chains telescope.
A path cannot receive a successor at a ruled-out multiple: for each root we check the
first three even multiples minus one for compositeness. This sharpens its contribution
to j(p+1)/(jp-1), where 2jp-1 is the first remaining possibility.
The finite table contains proper divisors for discarded candidates. All table entries and all
search branches are checked in the kernel.

The path and Mersenne bounds are from @adammcarter's parent reduction. The resource
interpretation also appears in @nocluetoday's work, and the common-denominator cutoff follows
@alanaut24's Bernoulli estimate. @ruben-deev independently checked the bounded search and
described prioritizing internal factors in note 348709. @manolosake independently checked
the initial cancellation. The intervals, witnesses and traversal here are specific to this leaf.
-/
-- uses note #348709

namespace SixFactorGap
open Finset
open scoped BigOperators

private def fixed : Finset ℕ := {5, 7, 11, 13, 17, 23, 137, 547}

private theorem cancel_fixed (P : Finset ℕ) (contains : fixed ⊆ P) (a : ℕ)
    (ledger : (∏ p ∈ P, (p + 1)) ∣ 2^a * 3^6 * ∏ p ∈ P.erase 547, p)
    (below : 2188 * (∏ p ∈ P, (p + 1)) < 4374 * ∏ p ∈ P, p)
    (near : 2^256 * 4374 * (∏ p ∈ P, p) ≤ (2^256+1) * 2188 * ∏ p ∈ P, (p+1)) :
    let Q := P \ fixed
    (∏ q ∈ Q, (q+1)) ∣ 2^a * 12155 * ∏ q ∈ Q,q ∧
    32768 * (∏ q ∈ Q, (q+1)) < 36465 * ∏ q ∈ Q,q ∧
    2^256 * 36465 * (∏ q ∈ Q,q) ≤ (2^256+1) * 32768 * ∏ q ∈ Q,(q+1) := by
  dsimp only
  have hsucc := Finset.prod_sdiff (f := fun q : ℕ => q+1) contains
  have hprime := Finset.prod_sdiff (f := fun q : ℕ => q) contains
  have herase : fixed.erase 547 ⊆ P.erase 547 := by
    intro p hp
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hp).1, contains (Finset.mem_erase.mp hp).2⟩
  have hsplit := Finset.prod_sdiff (f := fun q : ℕ => q) herase
  have hset : P.erase 547 \ fixed.erase 547 = P \ fixed := by
    ext q
    by_cases e : q = 547
    · subst q
      simp [fixed]
    · simp [Finset.mem_sdiff, Finset.mem_erase, e]
  rw [hset] at hsplit
  rw [show (∏ q ∈ fixed, (q+1)) = 263447396352 by decide +kernel] at hsucc
  rw [show (∏ q ∈ fixed, q) = 146652250745 by decide +kernel] at hprime
  rw [show (∏ q ∈ fixed.erase 547, q) = 268102835 by decide +kernel] at hsplit
  rw [← hsucc, ← hsplit] at ledger
  rw [← hsucc, ← hprime] at below near
  constructor
  · obtain ⟨w, hw⟩ := ledger
    refine ⟨16384*w, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16079553)
    calc
      _ = 2^a * 3^6 * ((∏ q ∈ P \ fixed, q) * 268102835) := by ring
      _ = _ := hw.trans (by ring)
  constructor <;> omega

private theorem factorProduct (S : Finset ℕ) (pr : ∀ x ∈ S, x.Prime) (r : ℕ) :
    (∏ x ∈ S, x).factorization r = if r ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod (fun x hx => (pr x hx).ne_zero), Finsupp.finsetSum_apply]
  have eq : ∀ x ∈ S, x.factorization r = if r = x then 1 else 0 := by
    intro x hx
    rw [(pr x hx).factorization, Finsupp.single_apply]
    simp [eq_comm]
  rw [Finset.sum_congr rfl eq]
  simp

private theorem factorBudget {R F : Finset ℕ} (prime : ∀ q ∈ R ∪ F, q.Prime)
    (separate : Disjoint R F) {a : ℕ}
    (ledger : (∏ q ∈ R,(q+1)) ∣ 2^a * (∏ q ∈ F,q) * ∏ q ∈ R,q)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    ∑ q ∈ R, (q+1).factorization r ≤ if r ∈ R ∪ F then 1 else 0 := by
  have target : (∏ q ∈ R,(q+1)) ∣ 2^a * ∏ q ∈ R ∪ F,q := by
    rw [Finset.prod_union separate]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using ledger
  have npos := Finset.prod_ne_zero_iff.mpr (fun q hq => (prime q hq).ne_zero)
  have zero : (2^a).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)))
  have sp : (∏ q ∈ R, (q+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => Nat.succ_ne_zero q)
  have tp : 2^a * (∏ q ∈ R ∪ F,q) ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ (by decide)) npos
  have val := (Nat.factorization_le_iff_dvd sp tp).mpr target r
  simpa only [Nat.factorization_prod (fun q _ => Nat.succ_ne_zero q), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by positivity : 2^a ≠ 0) npos, Finsupp.add_apply, zero, zero_add,
    factorProduct (R ∪ F) prime r] using val

private def weight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B
   two_pow_of_no_odd_prime)

/-- Each nonbinary path has a different unused prime at its lower end. The
remaining roots are Mersenne numbers and are separated by at least a factor of two. -/
private theorem tailEstimate {R F : Finset ℕ} {N : ℕ} (hN : 5 ≤ N)
    (large : ∀ q ∈ R, N ≤ q) (prime : ∀ q ∈ R ∪ F, q.Prime)
    (budget : ∀ r : ℕ, r.Prime → r ≠ 2 →
      ∑ q ∈ R, (q+1).factorization r ≤ if r ∈ R ∪ F then 1 else 0) :
    ∏ q ∈ R, (1 + 1/(q:ℚ)) ≤ weight N ^ F.card * (((N:ℚ)+1)/((N:ℚ)-3)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child ∅
  have pr (p : ℕ) (hp : p ∈ R) := prime p (Finset.mem_union_left _ hp)
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have info (p : ℕ) (hp : p ∈ R) (hne : g p ≠ 1) :
      (g p).Prime ∧ g p ≠ 2 ∧ g p ∈ R ∪ F ∧ 2 * g p ≤ p+1 := by
    obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 hne
    have d := demand (hg p).1 hr
    have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization (g p)) (fun q _ => Nat.zero_le _) hp
    have b := budget (g p) hr h2
    have mem : g p ∈ R ∪ F := by by_contra h; rw [if_neg h] at b; omega
    exact ⟨hr,h2,mem,two_mul_le hr h2 (pr p hp) (by have := large p hp; omega) (hg p).1⟩
  have unique {p q : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hne : g p ≠ 1) (eq : g p = g q) : p = q := by
    by_contra ne
    obtain ⟨hr,h2,hm,_⟩ := info p hp hne
    have dp := demand (hg p).1 hr
    have dq := demand (show g p ∣ q+1 by rw [eq]; exact (hg q).1) hr
    have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization (g p)) pair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at le
    have b := budget (g p) hr h2
    rw [if_pos hm] at b
    omega
  have internal {p : ℕ} (h : g p ∈ R) : g p ≠ 1 := fun eq => (pr _ h).ne_one eq
  have paths := path_bound g weight R.card R rfl (fun q hq => (pr q hq).pos)
    (fun p hp h => by have k := (info p hp (internal h)).2.2.2; have := (pr _ h).two_le; omega)
    (fun p hp q hq h eq => unique hp hq (internal h) eq)
    (fun p hp => one_add_le_B (pr p hp).two_le)
    (fun p hp h => B_step (pr _ h).two_le (info p hp (internal h)).2.2.2)
  let B := R.filter (fun p => g p ∉ R)
  let V := B.filter (fun p => g p ≠ 1)
  let M := B.filter (fun p => ¬ g p ≠ 1)
  have inR {p : ℕ} (h : p ∈ B) : p ∈ R := (Finset.mem_filter.mp h).1
  have cardV : V.card ≤ F.card := Finset.card_le_card_of_injOn g (by
    intro p hp
    obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
    exact (Finset.mem_union.mp (info p (inR hb) hne).2.2.1).resolve_left (Finset.mem_filter.mp hb).2)
    (by
      intro p hp q hq eq
      exact unique (inR (Finset.mem_filter.mp hp).1) (inR (Finset.mem_filter.mp hq).1)
        (Finset.mem_filter.mp hp).2 eq)
  have hV : ∏ p ∈ V, weight p ≤ weight N ^ V.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp; exact B_nonneg (pr _ (inR (Finset.mem_filter.mp hp).1)).pos
    · intro p hp; exact B_anti (by omega) (large p (inR (Finset.mem_filter.mp hp).1))
  have form (q : ℕ) (hq : q ∈ M) : ∃ k, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro c hc h2 hd
    exact Finset.notMem_empty c ((hg q).2.1 (not_not.mp (Finset.mem_filter.mp hq).2) c hc h2 hd)
  have hM : ∏ p ∈ M, weight p ≤ ((N:ℚ)+1)/((N:ℚ)-3) := by
    apply tail_bound _ _ N rfl (by omega) (fun q h => large q (inR (Finset.mem_filter.mp h).1))
    intro p hp q hq lt
    obtain ⟨i,hi⟩ := form p hp
    obtain ⟨j,hj⟩ := form q hq
    have hij : i < j := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hij)
    rw [pow_succ] at this
    omega
  have one : 1 ≤ weight N := by
    have nn : (5:ℚ) ≤ N := by exact_mod_cast hN
    unfold weight
    rw [le_div_iff₀ (by linarith)]
    linarith
  have nonneg : 0 ≤ ∏ p ∈ M, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (inR (Finset.mem_filter.mp hp).1)).pos)
  calc
    _ ≤ ∏ p ∈ B, weight p := paths
    _ = (∏ p ∈ V, weight p) * ∏ p ∈ M, weight p := (Finset.prod_filter_mul_prod_filter_not B (fun p => g p ≠ 1) weight).symm
    _ ≤ _ := mul_le_mul (hV.trans (pow_le_pow_right₀ one cardV)) hM nonneg (pow_nonneg (zero_le_one.trans one) _)

/-- A partition records its selected product and the reserves that were left unused. -/
private def splits : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | c :: cs => (splits cs).map (fun u => (u.1, c :: u.2)) ++
               (splits cs).map (fun u => (c*u.1, u.2))

private theorem split_of_dvd : ∀ (O : List ℕ), (∀ c ∈ O, c.Prime) →
    ∀ w : ℕ, w ∣ O.prod → ∃ F, (w,F) ∈ splits O
  | [], _, w, hw => by
    have h : w = 1 := Nat.dvd_one.mp hw
    exact ⟨[], by simp [splits,h]⟩
  | c :: cs, prime, w, hw => by
    have pc := prime c List.mem_cons_self
    have rest : ∀ x ∈ cs, x.Prime := fun x hx => prime x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hw
    by_cases hc : c ∣ w
    · obtain ⟨d,rfl⟩ := hc
      obtain ⟨F,hF⟩ := split_of_dvd cs rest d (Nat.dvd_of_mul_dvd_mul_left pc.pos hw)
      exact ⟨F, List.mem_append_right _ (List.mem_map.mpr ⟨(d,F),hF,rfl⟩)⟩
    · have cop : w.Coprime c := (pc.coprime_iff_not_dvd.mpr hc).symm
      obtain ⟨F,hF⟩ := split_of_dvd cs rest w (cop.dvd_of_dvd_mul_left hw)
      exact ⟨c::F, List.mem_append_left _ (List.mem_map.mpr ⟨(w,F),hF,rfl⟩)⟩

private theorem split_resources : ∀ {O : List ℕ} {d : ℕ} {F : List ℕ},
    (d,F) ∈ splits O → F.Sublist O ∧ O.prod = d*F.prod
  | [], _, _, h => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simp
  | c::cs, _, _, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨⟨v,W⟩,hw,hp⟩ := List.mem_map.mp h
      cases hp
      obtain ⟨hs,he⟩ := split_resources hw
      exact ⟨hs.cons_cons _, by simp only [List.prod_cons,he]; ring⟩
    · obtain ⟨⟨v,W⟩,hw,hp⟩ := List.mem_map.mp h
      cases hp
      obtain ⟨hs,he⟩ := split_resources hw
      exact ⟨hs.cons _, by simp only [List.prod_cons,he]; ring⟩

private structure Feasible (R : Finset ℕ) (O : List ℕ) (N A B : ℕ) : Prop where
  primes : ∀ q ∈ R, q.Prime ∧ 3 < q
  reserves : ∀ q ∈ O, q.Prime
  distinct : O.Nodup
  free : ∀ q ∈ O, q ∉ R
  absent : ∀ q ∈ fixed, q ∉ R
  floor : ∀ q ∈ R, N ≤ q
  ledger : ∃ a : ℕ, (∏ q ∈ R, (q+1)) ∣ 2^a * O.prod * ∏ q ∈ R,q
  below : B * (∏ q ∈ R,(q+1)) < A * ∏ q ∈ R,q
  near : 2^64 * A * (∏ q ∈ R,q) ≤ (2^64+1) * B * ∏ q ∈ R,(q+1)

private theorem least_shape {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q) :
    ∃ i d F, 1 ≤ i ∧ (d,F) ∈ splits O ∧ p+1 = 2^i*d := by
  obtain ⟨i,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (Nat.succ_ne_zero _) 2 (by decide)
  have pr := (s.primes p hp).1
  have pgt := (s.primes p hp).2
  have evenSucc : 2 ∣ p+1 := by rcases pr.eq_two_or_odd with h|h <;> omega
  have ipos : 1 ≤ i := by
    by_contra! hz
    have : i=0 := by omega
    rw [this,pow_zero,one_mul] at eq
    exact hd (eq ▸ evenSucc)
  have cop : d.Coprime (∏ q ∈ R,q) := Nat.coprime_prod_right_iff.mpr (fun q hq => by
    refine ((s.primes q hq).1.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hdvd : q ∣ p+1 := eq ▸ h.trans (dvd_mul_left _ _)
    have bound := two_mul_le (s.primes q hq).1 (by have := (s.primes q hq).2; omega)
      pr (by omega) hdvd
    have := least q hq
    omega)
  obtain ⟨a,ledger⟩ := s.ledger
  have dd : d ∣ 2^a*O.prod*(∏ q ∈ R,q) :=
    (show d ∣ p+1 by rw [eq]; exact dvd_mul_left _ _).trans
      ((Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp).trans ledger)
  have copTwo : d.Coprime (2^a) := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right a
  obtain ⟨F,hF⟩ := split_of_dvd O s.reserves d (copTwo.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right dd))
  exact ⟨i,d,F,ipos,hF,eq⟩

private theorem next_state {R : Finset ℕ} {O F : List ℕ} {N A B p i d : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q)
    (hf : (d,F) ∈ splits O) (eq : p+1=2^i*d) :
    Feasible (R.erase p) (p::F) (p+1) (A*p) (B*(p+1)) := by
  obtain ⟨sub,prodF⟩ := split_resources hf
  have hsucc := Finset.mul_prod_erase R (fun q : ℕ => q+1) hp
  have hprod := Finset.mul_prod_erase R (fun q : ℕ => q) hp
  have pnot : p ∉ F := fun h => s.free p (sub.subset h) hp
  refine ⟨fun q hq => s.primes q (Finset.mem_of_mem_erase hq), ?_,
    List.nodup_cons.mpr ⟨pnot,s.distinct.sublist sub⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|h
    · exact (s.primes _ hp).1
    · exact s.reserves q (sub.subset h)
  · intro q hq hR
    rcases List.mem_cons.mp hq with rfl|h
    · exact (Finset.mem_erase.mp hR).1 rfl
    · exact s.free q (sub.subset h) (Finset.mem_of_mem_erase hR)
  · exact fun q hq h => s.absent q hq (Finset.mem_of_mem_erase h)
  · intro q hq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    have := least q mem
    omega
  · obtain ⟨a,k,hk⟩ := s.ledger
    have dp : 0 < d := by
      by_contra! h
      have hz : d = 0 := by omega
      simp [hz] at eq
    refine ⟨a,2^i*k,?_⟩
    apply Nat.eq_of_mul_eq_mul_left dp
    calc
      _ = 2^a * O.prod * (∏ q ∈ R,q) := by rw [←hprod,prodF]; simp only [List.prod_cons]; ring
      _ = _ := hk.trans (by rw [←hsucc,eq]; ring)
  · have h := s.below
    rw [←hsucc,←hprod] at h
    simpa only [mul_assoc] using h
  · have h := s.near
    rw [←hsucc,←hprod] at h
    simpa only [mul_assoc] using h
private def cutoff (A B e : ℕ) := 4 + (2*e+4)*2^64*A / (A*2^64-B*(2^64+1))
private def tailCheck (A B E U : ℕ) : Bool :=
  decide (5 ≤ U) && decide ((2^64+1)*B*(U+1)^(E+1) < 2^64*A*(U-1)^E*(U-3))
/-- A common-denominator Bernoulli bound for the open paths and the Mersenne tail. -/
private theorem tail_loss (x : ℕ) : ∀ e : ℕ,
    (x+4)^(e+1) ≤ (x+2)^e*x + (2*e+4)*(x+4)^e
  | 0 => by simp
  | e+1 => by
    have h := Nat.mul_le_mul_right (x+4) (tail_loss x e)
    have hsmall : (x+2)^e*x ≤ (x+4)^(e+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) e) (by omega)
    calc
      (x+4)^(e+1+1) ≤ ((x+2)^e*x + (2*e+4)*(x+4)^e)*(x+4) := by simpa only [pow_succ (x+4) (e+1)] using h
      _ = (x+2)^(e+1)*x + (2*e+4)*(x+4)^(e+1) + 2*((x+2)^e*x) := by ring
      _ ≤ (x+2)^(e+1)*x + (2*e+4)*(x+4)^(e+1) + 2*(x+4)^(e+1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left 2 hsmall) _
      _ = (x+2)^(e+1)*x + (2*(e+1)+4)*(x+4)^(e+1) := by ring

private theorem cutoff_valid (A B e : ℕ) (hdelta : B*(2^64+1) < A*2^64) :
    tailCheck A B e (cutoff A B e) = true := by
  let c := A*2^64
  let b := B*(2^64+1)
  let d := c-b
  let g := 2*e+4
  let x := 1+g*c/d
  have hd : 0 < d := by dsimp [d,c,b]; omega
  have hdc : d+b=c := Nat.sub_add_cancel (by exact Nat.le_of_lt hdelta)
  have hg : g*c < (x+4)*d := (Nat.div_lt_iff_lt_mul hd).1 (by dsimp [x]; omega)
  have hs : b*(x+4) + g*c < c*(x+4) := by
    calc
      b*(x+4) + g*c < b*(x+4) + (x+4)*d := Nat.add_lt_add_left hg _
      _ = c*(x+4) := by rw [← hdc]; ring
  have hxpos : 0 < (x+4)^e := by positivity
  have hmul := Nat.mul_lt_mul_of_pos_right hs hxpos
  have hloss := Nat.mul_le_mul_left c (tail_loss x e)
  have hstrict : b*(x+4)^(e+1) + c*(g*(x+4)^e) < c*(x+4)^(e+1) := by
    convert hmul using 1 <;> ring
  have hbound : c*(x+4)^(e+1) ≤ c*((x+2)^e*x) + c*(g*(x+4)^e) := by
    simpa only [Nat.mul_add, g] using hloss
  have hh : b*(x+4)^(e+1) < c*((x+2)^e*x) :=
    Nat.lt_of_add_lt_add_right (hstrict.trans_le hbound)
  have heq : cutoff A B e = x+3 := by
    dsimp only [cutoff,x,g,c,d,b]
    rw [show (2*e+4)*2^64*A = (2*e+4)*(A*2^64) by ring]
    omega
  have hc : 0 < c := by omega
  have hdiv : 0 < g*c/d := by
    apply Nat.div_pos
    · have hg1 : 1 ≤ g := by dsimp [g]; omega
      exact (by omega : d ≤ c).trans (Nat.le_mul_of_pos_left c (by omega))
    · exact hd
  have hx2 : 2 ≤ x := by dsimp only [x]; omega
  simp only [tailCheck, heq, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, ?_⟩
  rw [show x+3-1=x+2 by omega, show x+3-3=x by omega, show x+3+1=x+4 by omega]
  simpa only [b,c,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

private theorem ratio_bound {R : Finset ℕ} {O : List ℕ} {N A B U : ℕ}
    (s : Feasible R O N A B) (hU : tailCheck A B O.length U = true) :
    ∃ p ∈ R, p < U := by
  classical
  by_contra! no
  simp only [tailCheck, Bool.and_eq_true, decide_eq_true_eq] at hU
  obtain ⟨h5,hn⟩ := hU
  obtain ⟨a,hled⟩ := s.ledger
  have ids : (∏ q ∈ O.toFinset,q) = O.prod := by rw [List.prod_toFinset _ s.distinct,List.map_id']
  rw [←ids] at hled
  have primes : ∀ q ∈ R ∪ O.toFinset, q.Prime := by
    intro q hq
    exact (Finset.mem_union.mp hq).elim (fun h => (s.primes q h).1) (fun h => s.reserves q (List.mem_toFinset.mp h))
  have sep : Disjoint R O.toFinset := Finset.disjoint_left.mpr (fun q hR hF => s.free q (List.mem_toFinset.mp hF) hR)
  have tail := tailEstimate h5 no primes (fun r hr h2 => factorBudget primes sep hled hr h2)
  rw [List.toFinset_card_of_nodup s.distinct] at tail
  have product (q : ℕ) (hq : q ∈ R) : (1 + 1/(q:ℚ)) * q = (q:ℚ)+1 := by
    have pos : (0:ℚ)<q := by exact_mod_cast (s.primes q hq).1.pos
    field_simp
  have ident : (∏ q ∈ R, (1+1/(q:ℚ))) * ∏ q ∈ R,(q:ℚ) = ∏ q ∈ R,((q:ℚ)+1) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl product
  have ppos : (0:ℚ) < ∏ q ∈ R, (q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (s.primes q hq).1.pos)
  have near := (Nat.cast_le (α:=ℚ)).mpr s.near
  push_cast at near
  rw [←ident] at near
  have near' : 2^64*(A:ℚ) ≤ (2^64+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
    apply le_of_mul_le_mul_right _ ppos
    norm_num [mul_assoc] at near ⊢
    exact near
  have contradicts : (2^64+1)*(B:ℚ)*(weight U^O.length*(((U:ℚ)+1)/((U:ℚ)-3))) < 2^64*(A:ℚ) := by
    have hu : (5:ℚ) ≤ U := by exact_mod_cast h5
    have ht := (Nat.cast_lt (α:=ℚ)).mpr hn
    push_cast [Nat.cast_sub (by omega : 1 ≤ U), Nat.cast_sub (by omega : 3 ≤ U)] at ht
    unfold weight
    rw [div_pow]
    field_simp [show (0:ℚ) < U-1 by linarith, show (0:ℚ) < U-3 by linarith]
    rw [pow_succ] at ht
    nlinarith only [ht]
  exact (not_lt_of_ge (near'.trans (mul_le_mul_of_nonneg_left tail (by positivity)))) contradicts

private theorem within {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ} (s : Feasible R O N A B)
    (hp : p ∈ R) : B / (A-B) < p := by
  have prpos : 0 < ∏ q ∈ R.erase p,q := Finset.prod_pos (fun q h => (s.primes q (Finset.mem_of_mem_erase h)).1.pos)
  have cheap : (∏ q ∈ R.erase p,q) ≤ ∏ q ∈ R.erase p,(q+1) :=
    Finset.prod_le_prod (fun q _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
  have large := s.below
  rw [← Finset.mul_prod_erase R (fun q : ℕ => q+1) hp, ← Finset.mul_prod_erase R (fun q : ℕ => q) hp] at large
  have step : B*(p+1) < A*p := by
    have st : B*(p+1)*(∏ q ∈ R.erase p,q) < A*p*(∏ q ∈ R.erase p,q) :=
      (Nat.mul_le_mul_left (B*(p+1)) cheap).trans_lt (by simpa only [mul_assoc] using large)
    exact Nat.lt_of_mul_lt_mul_right st
  have pos : 0 < A-B := by
    by_contra! h
    have e : A ≤ B := by omega
    nlinarith only [step,Nat.mul_le_mul_right p e]
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  rw [Nat.mul_sub,Nat.lt_sub_iff_add_lt]
  nlinarith only [step]
/-- Small prime factors are checked in bulk. Larger factors in a row are stored
as base-64 digits, with the seventh bit indicating a following digit. -/
private def readFactor : ℕ → ℕ → ℕ × ℕ
  | 0, s => (0,s)
  | k+1, s =>
    let v := s%128
    if v < 64 then (v,s/128) else
      let tail := readFactor k (s/128)
      (v%64 + 64*tail.1,tail.2)

private def properFactor (p f : ℕ) : Bool := decide (1 < f ∧ f < p) && (p%f == 0)

private theorem noFactor {p : ℕ} (hp : p.Prime) (f : ℕ) : properFactor p f = false := by
  cases h : properFactor p f with
  | false => rfl
  | true =>
    simp only [properFactor,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with eq|eq <;> obtain ⟨low,high⟩ := h.1 <;> omega

private def verifyCell (p s : ℕ) (hits : List ℕ) : Bool × ℕ :=
  if p ∈ hits then (true,s) else
    let g := Nat.gcd p 2305567963945518424753102147331756070
    if properFactor p g then (true,s) else
      let factor := readFactor 12 s
      (properFactor p factor.1,factor.2)

private theorem verifyCell_sound {p s : ℕ} {hits : List ℕ} (hp : p.Prime)
    (ok : (verifyCell p s hits).1 = true) : p ∈ hits := by
  by_contra h
  simp [verifyCell,h,noFactor hp] at ok

private def verifyRow (hits : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, b, cert =>
    let cell := verifyCell (b-1) cert hits
    cell.1 && verifyRow hits k (2*b) cell.2

private theorem verifyRow_sound {hits : List ℕ} : ∀ k b cert j : ℕ,
    j < k → verifyRow hits k b cert = true → (2^j*b-1).Prime → 2^j*b-1 ∈ hits
  | 0, _, _, _, h, _, _ => by omega
  | k+1, b, cert, 0, _, h, hp => by
    simp only [verifyRow,Bool.and_eq_true] at h
    simp only [pow_zero,one_mul] at hp ⊢
    exact verifyCell_sound hp h.1
  | k+1, b, cert, j+1, small, h, hp => by
    simp only [verifyRow,Bool.and_eq_true] at h
    have eq : 2^(j+1)*b = 2^j*(2*b) := by rw [pow_succ]; ring
    rw [eq] at hp ⊢
    exact verifyRow_sound k (2*b) _ j (by omega) h.2 hp

private structure RowData where
  w : ℕ
  k : ℕ
  hits : List ℕ
  cert : ℕ
  deriving Inhabited

private def knownComposite (n : ℕ) : Bool := properFactor n (Nat.gcd n 2305567963945518424753102147331756070)
private def jump (p : ℕ) : ℕ :=
  if knownComposite (2*p-1) then
    if knownComposite (4*p-1) then
      if knownComposite (6*p-1) then 4 else 3
    else 2
  else 1

private def hitPrime (z : ℕ) := z/4
private def hitJump (z : ℕ) := z%4+1

private def RowData.valid (r : RowData) : Bool :=
  verifyRow (r.hits.map hitPrime) r.k (2*r.w) r.cert &&
    r.hits.all (fun z => hitJump z == jump (hitPrime z))

private theorem next_dyadic {R : Finset ℕ} {O F : List ℕ} {N t p i d : ℕ}
    (s : Feasible R O N (3*O.prod) (2^t)) (hp : p ∈ R) (least : ∀ q ∈ R, p ≤ q)
    (hf : (d,F) ∈ splits O) (eq : p+1=2^i*d) :
    Feasible (R.erase p) (p::F.reverse) (p+1) (3*(p::F.reverse).prod) (2^(t+((p+1)/d).log2)) := by
  have x := next_state s hp least hf eq
  have dd : 0 < d := by
    by_contra! h
    have hz : d=0 := by omega
    simp [hz] at eq
  have eqi : ((p+1)/d).log2 = i := by rw [eq,Nat.mul_div_cancel _ dd, Nat.log2_two_pow]
  rw [eqi]
  have perm : (p::F).Perm (p::F.reverse) := List.Perm.cons p (List.reverse_perm F).symm
  have prodEq := perm.prod_eq
  have scaleA : 3*O.prod*p = d*(3*(p::F.reverse).prod) := by
    rw [←prodEq,(split_resources hf).2,List.prod_cons]; ring
  have scaleB : 2^t*(p+1)=d*2^(t+i) := by rw [eq,pow_add]; ring
  refine ⟨x.primes,fun q h => x.reserves q (perm.mem_iff.mpr h), perm.nodup_iff.mp x.distinct,
    fun q h => x.free q (perm.mem_iff.mpr h),x.absent,x.floor,?_,?_,?_⟩
  · simpa only [←prodEq] using x.ledger
  · have h := x.below
    rw [scaleA,scaleB,mul_assoc,mul_assoc] at h
    exact Nat.lt_of_mul_lt_mul_left h
  · have h := x.near
    rw [scaleA,scaleB] at h
    apply Nat.le_of_mul_le_mul_left (c:=d) _ dd
    simpa only [mul_assoc,mul_left_comm,mul_comm] using h

private def Dead (N t : ℕ) (O : List ℕ) : Prop := ∀ R : Finset ℕ, ¬ Feasible R O N (3*O.prod) (2^t)

private theorem shape_no_internal {R : Finset ℕ} {O : List ℕ} {N A B p : ℕ}
    (s : Feasible R O N A B) (hp : p ∈ R) (no : ∀ q ∈ R, ¬ q ∣ p+1) :
    ∃ i d F, 1 ≤ i ∧ (d,F) ∈ splits O ∧ p+1 = 2^i*d := by
  obtain ⟨i,d,hd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (Nat.succ_ne_zero _) 2 (by decide)
  have pr := (s.primes p hp).1
  have pgt := (s.primes p hp).2
  have evenSucc : 2 ∣ p+1 := by rcases pr.eq_two_or_odd with h|h <;> omega
  have ipos : 1 ≤ i := by
    by_contra! hz
    have : i=0 := by omega
    rw [this,pow_zero,one_mul] at eq
    exact hd (eq ▸ evenSucc)
  have cop : d.Coprime (∏ q ∈ R,q) := Nat.coprime_prod_right_iff.mpr (fun q hq => by
    refine ((s.primes q hq).1.coprime_iff_not_dvd.mpr ?_).symm
    intro h
    have hdvd : q ∣ p+1 := eq ▸ h.trans (dvd_mul_left _ _)
    exact no q hq hdvd)
  obtain ⟨a,ledger⟩ := s.ledger
  have dd : d ∣ 2^a*O.prod*(∏ q ∈ R,q) :=
    (show d ∣ p+1 by rw [eq]; exact dvd_mul_left _ _).trans
      ((Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp).trans ledger)
  have copTwo : d.Coprime (2^a) := (Nat.prime_two.coprime_iff_not_dvd.mpr hd).symm.pow_right a
  obtain ⟨F,hF⟩ := split_of_dvd O s.reserves d (copTwo.dvd_of_dvd_mul_left (cop.dvd_of_dvd_mul_right dd))
  exact ⟨i,d,F,ipos,hF,eq⟩

private theorem weight_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ weight p := by
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold weight
  rw [le_div_iff₀ (by linarith)]
  linarith

private theorem jump_pos (p : ℕ) : 1 ≤ jump p := by
  unfold jump
  repeat' split
  all_goals decide

private theorem jump_excludes (p j : ℕ) (hj : 1 ≤ j) (lt : j < jump p) :
    ¬ (2*j*p-1).Prime := by
  intro prime
  have bad (n : ℕ) (h : knownComposite n = true) : ¬n.Prime := fun hp =>
    Bool.false_ne_true ((noFactor hp _).symm.trans h)
  by_cases a : knownComposite (2*p-1) = true
  · by_cases b : knownComposite (4*p-1) = true
    · by_cases c : knownComposite (6*p-1) = true
      · simp [jump,a,b,c] at lt
        rcases (by omega : j=1 ∨ j=2 ∨ j=3) with rfl|rfl|rfl
        · exact bad _ a prime
        · exact bad _ b prime
        · exact bad _ c prime
      · simp [jump,a,b,c] at lt
        rcases (by omega : j=1 ∨ j=2) with rfl|rfl
        · exact bad _ a prime
        · exact bad _ b prime
    · simp [jump,a,b] at lt
      obtain rfl : j=1 := by omega
      exact bad _ a prime
  · simp [jump,a] at lt
    omega

private theorem edge_floor {r q : ℕ} (hr : r.Prime) (hq : q.Prime) (rgt : 3<r) (qgt : 3<q)
    (hd : r ∣ q+1) : 2*jump r*r-1 ≤ q := by
  obtain ⟨m,hm⟩ := hd
  have evenQ : 2 ∣ q+1 := by rcases hq.eq_two_or_odd with h|h <;> omega
  have oddR : ¬2 ∣ r := by rcases hr.eq_two_or_odd with h|h <;> omega
  obtain ⟨j,hj⟩ := (Nat.prime_two.dvd_mul.mp (hm ▸ evenQ)).resolve_left oddR
  have eq : q+1=2*j*r := by rw [hm,hj]; ring
  have pos : 1 ≤ j := by
    by_contra! h
    obtain rfl : j=0 := by omega
    simp at eq
  have bound : jump r ≤ j := by
    by_contra! hjump
    exact jump_excludes r j pos hjump ((show 2*j*r-1=q by omega).symm ▸ hq)
  have scaled := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 bound)
  omega

private def chainWeight (p : ℕ) : ℚ := (1+1/(p:ℚ))*weight (2*jump p*p-1)

private theorem jump_floor {p : ℕ} (hp : 2 ≤ p) : 2*p-1 ≤ 2*jump p*p-1 := by
  have h := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 (jump_pos p))
  omega

private theorem chain_le {p : ℕ} (hp : 2 ≤ p) : chainWeight p ≤ weight p := by
  have hf := jump_floor hp
  have floor : 2 ≤ 2*p-1 := by omega
  have hw := B_anti floor hf
  have nn : (0:ℚ) ≤ 1+1/(p:ℚ) := by positivity
  have pos : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold chainWeight
  calc
    _ ≤ (1+1/(p:ℚ))*weight (2*p-1) := mul_le_mul_of_nonneg_left hw nn
    _ = weight p := by
      unfold weight
      push_cast [Nat.cast_sub (by omega : 1≤2*p)]
      have u : (p:ℚ) ≠ 0 := by linarith
      have frac : (1:ℚ)+1/p = ((p:ℚ)+1)/p := by
        apply (eq_div_iff u).2
        rw [add_mul,one_mul,div_mul_cancel₀ _ u]
      rw [frac,div_mul_div_comm]
      apply (div_eq_div_iff (mul_ne_zero u (by linarith)) (by linarith)).2
      ring

private theorem chain_base {p : ℕ} (hp : 2 ≤ p) : 1+1/(p:ℚ) ≤ chainWeight p := by
  have h := jump_floor hp
  have w := weight_one (show 2 ≤ 2*jump p*p-1 by omega)
  exact le_mul_of_one_le_right (by positivity) w

private theorem chain_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ chainWeight p :=
  (le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(p:ℚ))).trans (chain_base hp)

private theorem chain_step {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (qgt : 3<q)
    (pgt : 3<p) (hd : q ∣ p+1) : (1+1/(q:ℚ))*chainWeight p ≤ chainWeight q := by
  have lo := edge_floor hq hp qgt pgt hd
  have elementary := jump_floor hq.two_le
  exact mul_le_mul_of_nonneg_left ((chain_le hp.two_le).trans (B_anti (by omega) lo)) (by positivity)

private theorem chain_ratio {p : ℕ} (hp : 2 ≤ p) :
    chainWeight p = ((jump p * (p+1) : ℕ) : ℚ) / ((jump p*p-1 : ℕ) : ℚ) := by
  have j := jump_pos p
  have jp : 2 ≤ jump p*p := (Nat.le_mul_of_pos_left p j).trans' hp
  have hh : (2:ℚ) ≤ p := by exact_mod_cast hp
  have jj : (1:ℚ) ≤ jump p := by exact_mod_cast j
  have hhj : (2:ℚ) ≤ (jump p:ℚ)*p := by exact_mod_cast jp
  unfold chainWeight weight
  rw [Nat.mul_assoc 2 (jump p) p]
  push_cast [Nat.cast_sub (by omega : 1≤2*(jump p*p)),Nat.cast_sub (by omega : 1≤jump p*p)]
  have u : (p:ℚ) ≠ 0 := by linarith
  have frac : (1:ℚ)+1/p = ((p:ℚ)+1)/p := by
    apply (eq_div_iff u).2
    rw [add_mul,one_mul,div_mul_cancel₀ _ u]
  rw [frac,div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero u (by linarith)) (by linarith)).2
  ring

private theorem roots_bound {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (C : Finset ℕ)
    (cp : ∀ p ∈ C, 2 ≤ p)
    (cover : ∀ p ∈ R, p < H → (∀ q ∈ R, ¬q ∣ p+1) → p ∈ C) :
    ∏ q ∈ R, (1+1/(q:ℚ)) ≤
      (∏ q ∈ C, chainWeight q) * (weight H ^ O.length * (((H:ℚ)+1)/((H:ℚ)-3))) := by
  classical
  let F := O.toFinset
  have ids : (∏ q ∈ F,q) = O.prod := by rw [List.prod_toFinset _ s.distinct,List.map_id']
  obtain ⟨a,hled⟩ := s.ledger
  rw [←ids] at hled
  have pr (p : ℕ) (hp : p ∈ R) := (s.primes p hp).1
  have ps : ∀ q ∈ R ∪ F, q.Prime := fun q hq =>
    (Finset.mem_union.mp hq).elim (pr q) (fun h => s.reserves q (List.mem_toFinset.mp h))
  have sep : Disjoint R F := Finset.disjoint_left.mpr (fun q hR hF => s.free q (List.mem_toFinset.mp hF) hR)
  have budget (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) := factorBudget ps sep hled hr h2
  have demand {q r : ℕ} (hd : r ∣ q+1) (hr : r.Prime) : 1 ≤ (q+1).factorization r :=
    hr.factorization_pos_of_dvd (Nat.succ_ne_zero _) hd
  have info {p r : ℕ} (hp : p ∈ R) (hr : r.Prime) (h2 : r ≠ 2) (hd : r ∣ p+1) :
      r ∈ R ∪ F ∧ 2*r ≤ p+1 := by
    have d := demand hd hr
    have le := Finset.single_le_sum (f := fun q : ℕ => (q+1).factorization r) (fun q _ => Nat.zero_le _) hp
    have b := budget r hr h2
    exact ⟨by by_contra h; rw [if_neg h] at b; omega,
      two_mul_le hr h2 (pr p hp) (by have := (s.primes p hp).2; omega) hd⟩
  have unique {p q r : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hr : r.Prime) (h2 : r ≠ 2)
      (hd : r ∣ p+1) (he : r ∣ q+1) : p=q := by
    by_contra ne
    have dp := demand hd hr
    have dq := demand he hr
    have pair : ({p,q} : Finset ℕ) ⊆ R := Finset.insert_subset_iff.mpr ⟨hp,Finset.singleton_subset_iff.mpr hq⟩
    have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z+1).factorization r) pair (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair ne] at le
    have b := budget r hr h2
    rw [if_pos (info hp hr h2 hd).1] at b
    omega
  obtain ⟨g,hg⟩ := exists_child F
  have internal {p : ℕ} (h : g p ∈ R) : g p ≠ 1 := fun eq => (pr _ h).ne_one eq
  have inc {p : ℕ} (hp : p ∈ R) (h : g p ∈ R) : 2*g p ≤ p+1 := by
    obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (internal h)
    exact (info hp hr h2 (hg p).1).2
  have paths := path_bound g chainWeight R.card R rfl (fun q hq => (pr q hq).pos)
    (fun p hp h => by have := inc hp h; have := (pr _ h).two_le; omega)
    (fun p hp q hq h eq => by
      obtain ⟨hr,h2,_⟩ := (hg p).2.2.1 (internal h)
      exact unique hp hq hr h2 (hg p).1 (eq ▸ (hg q).1))
    (fun p hp => chain_base (pr p hp).two_le)
    (fun p hp h => chain_step (pr _ h) (pr p hp) (s.primes _ h).2 (s.primes p hp).2 (hg p).1)
  let T := R.filter (fun p => g p ∉ R)
  have term {p : ℕ} (hp : p ∈ T) : ∀ q ∈ R, ¬q ∣ p+1 := by
    obtain ⟨hR,hn⟩ := Finset.mem_filter.mp hp
    have eq : g p = 1 := by
      by_contra h
      obtain ⟨hr,h2,notF⟩ := (hg p).2.2.1 h
      exact notF ((Finset.mem_union.mp (info hR hr h2 (hg p).1).1).resolve_left hn)
    intro q hq hd
    exact s.free q (List.mem_toFinset.mp ((hg p).2.1 eq q (pr q hq) (by have := (s.primes q hq).2; omega) hd)) hq
  let small := T.filter (fun p => p < H)
  let big := T.filter (fun p => ¬p < H)
  have bigR {p : ℕ} (hp : p ∈ big) : p ∈ R := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have bigH {p : ℕ} (hp : p ∈ big) : H ≤ p := Nat.le_of_not_gt (Finset.mem_filter.mp hp).2
  have sm : small ⊆ C := fun p hp => cover p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    (Finset.mem_filter.mp hp).2 (term (Finset.mem_filter.mp hp).1)
  have sml : ∏ p ∈ small, chainWeight p ≤ ∏ p ∈ C, chainWeight p := by
    apply Finset.prod_le_prod_of_subset_of_one_le sm
    · intro p hp; exact zero_le_one.trans (chain_one (cp p (sm hp)))
    · intro p hp _; exact chain_one (cp p hp)
  obtain ⟨f,hf⟩ := exists_child ∅
  let V := big.filter (fun p => f p ≠ 1)
  let M := big.filter (fun p => ¬f p ≠ 1)
  have cV : V.card ≤ F.card := Finset.card_le_card_of_injOn f (by
    intro p hp
    obtain ⟨hb,hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hr,h2,_⟩ := (hf p).2.2.1 hne
    exact (Finset.mem_union.mp (info (bigR hb) hr h2 (hf p).1).1).resolve_left
      (fun hR => term (Finset.mem_filter.mp hb).1 _ hR (hf p).1)) (by
    intro p hp q hq eq
    obtain ⟨hr,h2,_⟩ := (hf p).2.2.1 (Finset.mem_filter.mp hp).2
    exact unique (bigR (Finset.mem_filter.mp hp).1) (bigR (Finset.mem_filter.mp hq).1)
      hr h2 (hf p).1 (eq ▸ (hf q).1))
  have hV : ∏ p ∈ V, weight p ≤ weight H ^ V.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp; exact B_nonneg (pr _ (bigR (Finset.mem_filter.mp hp).1)).pos
    · intro p hp; exact B_anti (by omega) (bigH (Finset.mem_filter.mp hp).1)
  have form (q : ℕ) (hq : q ∈ M) : ∃ k, q+1=2^k := by
    apply two_pow_of_no_odd_prime
    intro c hc h2 hd
    exact Finset.notMem_empty c ((hf q).2.1 (not_not.mp (Finset.mem_filter.mp hq).2) c hc h2 hd)
  have hM : ∏ p ∈ M, weight p ≤ ((H:ℚ)+1)/((H:ℚ)-3) := by
    apply tail_bound _ _ H rfl (by omega) (fun q h => bigH (Finset.mem_filter.mp h).1)
    intro p hp q hq lt
    obtain ⟨i,hi⟩ := form p hp
    obtain ⟨j,hj⟩ := form q hq
    have hij : i < j := by by_contra! h; have := Nat.pow_le_pow_right (by decide : 0 < 2) h; omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hij)
    rw [pow_succ] at this
    omega
  have one := weight_one (show 2 ≤ H by omega)
  have nnM : 0 ≤ ∏ p ∈ M, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (bigR (Finset.mem_filter.mp hp).1)).pos)
  have nnB : 0 ≤ ∏ p ∈ big, weight p := Finset.prod_nonneg (fun p hp => B_nonneg (pr _ (bigR hp)).pos)
  have cV' : V.card ≤ O.length := cV.trans_eq (List.toFinset_card_of_nodup s.distinct)
  have bigBound : ∏ p ∈ big, weight p ≤ weight H^O.length * (((H:ℚ)+1)/((H:ℚ)-3)) := by
    rw [←Finset.prod_filter_mul_prod_filter_not big (fun p => f p ≠ 1) weight]
    exact mul_le_mul (hV.trans (pow_le_pow_right₀ one cV')) hM nnM (pow_nonneg (zero_le_one.trans one) _)
  have partialBig : (∏ p ∈ big, chainWeight p) ≤ ∏ p ∈ big, weight p :=
    Finset.prod_le_prod (fun p hp => zero_le_one.trans (chain_one (pr p (bigR hp)).two_le))
      (fun p hp => chain_le (pr p (bigR hp)).two_le)
  calc
    _ ≤ ∏ p ∈ T, chainWeight p := paths
    _ = (∏ p ∈ small, chainWeight p) * ∏ p ∈ big, chainWeight p :=
      (Finset.prod_filter_mul_prod_filter_not T (fun p => p < H) chainWeight).symm
    _ ≤ _ := mul_le_mul sml (partialBig.trans bigBound)
      (Finset.prod_nonneg (fun p hp => zero_le_one.trans (chain_one (pr p (bigR hp)).two_le)))
      (Finset.prod_nonneg (fun p hp => zero_le_one.trans (chain_one (cp p hp))))
private structure Entry where
  p : ℕ
  w : ℕ
  kept : List ℕ
  j : ℕ

private def entries (r : RowData) (w L H : ℕ) (kept : List ℕ) : Option (List Entry) :=
  if r.w == w && decide (H < 2^(r.k+1)*w) then
    some (((r.hits.filter (fun z => let p := hitPrime z; decide (L ≤ p ∧ p < H) && (decide (547 < p) || decide (p ∉ fixed)))).map
      (fun z => ⟨hitPrime z,w,kept,hitJump z⟩)))
  else none

private theorem entries_complete {r : RowData} {w L H p i : ℕ} {kept : List ℕ} {xs : List Entry}
    (ok : r.valid = true) (ip : 1 ≤ i) (eq : p+1=2^i*w) (hp : p.Prime)
    (lo : L ≤ p) (hi : p < H) (nf : p ∉ fixed) (out : entries r w L H kept = some xs) :
    (⟨p,w,kept,jump p⟩ : Entry) ∈ xs := by
  unfold entries at out
  split at out
  · rename_i yes
    cases out
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
    obtain ⟨tag,cap⟩ := yes
    obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
    have small : j < r.k := by
      by_contra! h
      have := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<2) (by omega : r.k+1 ≤ j+1))
      omega
    have peq : 2^j*(2*r.w)-1=p := by rw [tag,←mul_assoc,←pow_succ,←eq]; omega
    simp only [RowData.valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
    have mem := verifyRow_sound r.k (2*r.w) r.cert j small ok.1 (peq ▸ hp)
    rw [peq] at mem
    obtain ⟨z,hz,val⟩ := List.mem_map.mp mem
    exact List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨hz,by simp [val,lo,hi,nf]⟩,
      by simp only [ok.2 z hz,val]⟩
  · contradiction

private def gather (f : ℕ → List ℕ → Option (List Entry)) (H : ℕ) :
    List ℕ → ℕ → List ℕ → Option (List Entry)
  | [],d,kept => f d kept
  | c::cs,d,kept => do
    let left ← gather f H cs d (c::kept)
    if H < 2*(c*d) then return left
    let right ← gather f H cs (c*d) kept
    return left ++ right

private theorem gather_sound {f : ℕ → List ℕ → Option (List Entry)} {H : ℕ} :
    ∀ {O : List ℕ} {d w : ℕ} {F kept : List ℕ} {xs : List Entry}, (∀ c ∈ O, 0 < c) →
      (w,F) ∈ splits O → 2*(d*w) ≤ H → gather f H O d kept = some xs →
      ∃ ys, f (d*w) (F.reverse ++ kept) = some ys ∧ ∀ e ∈ ys, e ∈ xs
  | [],d,_,_,kept,xs,_,h,_,yes => by
    simp only [splits,List.mem_singleton,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨xs,by simpa [gather] using yes,fun _ h => h⟩
  | c::cs,d,_,_,kept,xs,pos,h,le,yes => by
    have ps : ∀ z ∈ cs, 0 < z := fun z hz => pos z (List.mem_cons_of_mem c hz)
    cases el : gather f H cs d (c::kept) with
    | none => simp [gather,el] at yes
    | some left =>
      have lsub : ∀ e ∈ left, e ∈ xs := by
        by_cases cut : H < 2*(c*d)
        · simp [gather,el,cut] at yes
          exact fun e he => yes ▸ he
        · cases er : gather f H cs (c*d) kept with
          | none => simp [gather,el,cut,er] at yes
          | some right =>
            simp [gather,el,cut,er] at yes
            exact fun e he => yes ▸ List.mem_append_left _ he
      rcases List.mem_append.mp h with h|h
      · obtain ⟨⟨v,W⟩,hw,e⟩ := List.mem_map.mp h
        cases e
        obtain ⟨ys,ey,sub⟩ := gather_sound ps hw le el
        exact ⟨ys,by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ey,
          fun e he => lsub e (sub e he)⟩
      · obtain ⟨⟨v,W⟩,hw,e⟩ := List.mem_map.mp h
        cases e
        have hv : 0 < v := by
          have rhs : cs.prod = v*W.prod := (split_resources hw).2
          apply Nat.pos_of_ne_zero
          intro hz
          exact (Nat.ne_of_gt (List.prod_pos ps)) (rhs.trans (by rw [hz,zero_mul]))
        have eq : d*(c*v)=(c*d)*v := by ring
        rw [eq] at le ⊢
        have low : 2*(c*d) ≤ H := (Nat.le_mul_of_pos_right _ hv).trans (by simpa only [mul_assoc] using le)
        cases er : gather f H cs (c*d) kept with
        | none => simp [gather,el,er,not_lt_of_ge low] at yes
        | some right =>
          simp [gather,el,er,not_lt_of_ge low] at yes
          obtain ⟨ys,ey,sub⟩ := gather_sound ps hw le er
          exact ⟨ys,ey,fun z hz => yes ▸ List.mem_append_right _ (sub z hz)⟩

private def collect (pool : ℕ → RowData) (L H : ℕ) (O : List ℕ) : Option (List Entry) :=
  gather (fun w kept => entries (pool w) w L H kept) H O 1 []

private theorem gather_agree {f : ℕ → List ℕ → Option (List Entry)} (H : ℕ)
    (leaf : ∀ w kept xs, f w kept = some xs → ∀ e ∈ xs, e.j = jump e.p) :
    ∀ O d kept xs, gather f H O d kept = some xs → ∀ e ∈ xs, e.j = jump e.p
  | [],d,kept,xs,yes => leaf d kept xs yes
  | c::cs,d,kept,xs,yes => by
    intro e he
    cases el : gather f H cs d (c::kept) with
    | none => simp [gather,el] at yes
    | some l =>
      by_cases small : H < 2*(c*d)
      · simp [gather,el,small] at yes
        exact gather_agree H leaf cs d (c::kept) l el e (yes.symm ▸ he)
      · cases er : gather f H cs (c*d) kept with
        | none => simp [gather,el,small,er] at yes
        | some r =>
          simp [gather,el,small,er] at yes
          rw [←yes] at he
          exact (List.mem_append.mp he).elim (gather_agree H leaf cs d (c::kept) l el e)
            (gather_agree H leaf cs (c*d) kept r er e)

private theorem collect_agree {pool : ℕ → RowData} (ok : ∀ w, (pool w).valid = true)
    {L H : ℕ} {O : List ℕ} {xs : List Entry} (yes : collect pool L H O = some xs) :
    ∀ e ∈ xs, e.j = jump e.p := by
  apply gather_agree H _ O 1 [] xs yes
  intro w kept ys out
  unfold entries at out
  split at out
  · cases out
    intro e he
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
    have val := ok w
    simp only [RowData.valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at val
    exact val.2 z (List.mem_filter.mp hz).1
  · contradiction

private theorem collect_complete {pool : ℕ → RowData} (valid : ∀ w, (pool w).valid = true)
    {O F : List ℕ} {L H p i w : ℕ} {xs : List Entry} (pos : ∀ c ∈ O, 0 < c)
    (sp : (w,F) ∈ splits O) (ip : 1 ≤ i) (eq : p+1=2^i*w) (hp : p.Prime)
    (lo : L ≤ p) (hi : p < H) (nf : p ∉ fixed) (yes : collect pool L H O = some xs) :
    (⟨p,w,F.reverse,jump p⟩ : Entry) ∈ xs := by
  have b := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<2) ip)
  simp only [pow_one] at b
  have le : 2*(1*w) ≤ H := by simp only [one_mul]; omega
  obtain ⟨ys,ey,sub⟩ := gather_sound pos sp le yes
  simp only [one_mul,List.append_nil] at ey
  exact sub _ (entries_complete (valid w) ip eq hp lo hi nf ey)
private theorem weight_list (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
    (∏ q ∈ qs.toFinset, chainWeight q) ≤ (qs.map chainWeight).prod := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hq := chain_one (ok q (by simp))
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem q hz))
    have pos : 0 ≤ (qs.map chainWeight).prod := List.prod_nonneg (fun z hz => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      exact zero_le_one.trans (chain_one (ok x (List.mem_cons_of_mem q hx))))
    by_cases present : q ∈ qs.toFinset
    · simp only [List.toFinset_cons, Finset.insert_eq_of_mem present,List.map_cons,List.prod_cons]
      exact rest.trans (le_mul_of_one_le_left pos hq)
    · simp only [List.toFinset_cons, Finset.prod_insert present,List.map_cons,List.prod_cons]
      exact mul_le_mul_of_nonneg_left rest (zero_le_one.trans hq)

private theorem weight_quotient (qs : List ℕ) (ok : ∀ q ∈ qs, 2 ≤ q) :
    (qs.map chainWeight).prod =
      (((qs.map (fun q => jump q*(q+1))).prod : ℕ) : ℚ) / (((qs.map (fun q => jump q*q-1)).prod : ℕ) : ℚ) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hp := ok q (by simp)
    have rest := ih (fun z hz => ok z (List.mem_cons_of_mem q hz))
    simp only [List.map_cons,List.prod_cons,rest,chain_ratio hp,Nat.cast_mul]
    rw [div_mul_div_comm]

private theorem reach_numbers {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (qs : List ℕ) (cp : ∀ q ∈ qs, 2 ≤ q)
    (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs) :
    (2^64*A*(H-1)^O.length*(H-3))*(qs.map (fun q => jump q*q-1)).prod ≤
    ((2^64+1)*B*(H+1)^(O.length+1))*(qs.map (fun q => jump q*(q+1))).prod := by
  classical
  have rtail := roots_bound s high qs.toFinset (fun q hq => cp q (List.mem_toFinset.mp hq))
    (fun q hq hh hn => List.mem_toFinset.mpr (cover q hq hh hn))
  have hH : (5:ℚ) ≤ H := by exact_mod_cast high
  have nonneg : 0 ≤ weight H ^ O.length * (((H:ℚ)+1)/((H:ℚ)-3)) :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (weight_one (by omega))) _) (div_nonneg (by linarith) (by linarith))
  have tail := rtail.trans (mul_le_mul_of_nonneg_right (weight_list qs cp) nonneg)
  have product (q : ℕ) (hq : q ∈ R) : (1+1/(q:ℚ))*q=(q:ℚ)+1 := by
    have : (0:ℚ)<q := by exact_mod_cast (s.primes q hq).1.pos
    field_simp
  have prodR : (∏ q ∈ R,(1+1/(q:ℚ))) * ∏ q ∈ R,(q:ℚ) = ∏ q ∈ R,((q:ℚ)+1) := by
    rw [←Finset.prod_mul_distrib]; exact Finset.prod_congr rfl product
  have posR : (0:ℚ) < ∏ q ∈ R,(q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (s.primes q hq).1.pos)
  have near := (Nat.cast_le (α:=ℚ)).mpr s.near
  push_cast at near
  rw [←prodR] at near
  have near' : 2^64*(A:ℚ) ≤ (2^64+1)*(B:ℚ)*∏ q ∈ R,(1+1/(q:ℚ)) := by
    apply le_of_mul_le_mul_right _ posR
    norm_num [mul_assoc] at near ⊢
    exact near
  have total := near'.trans (mul_le_mul_of_nonneg_left tail (by positivity))
  have dp : 0 < (qs.map (fun q => jump q*q-1)).prod := List.prod_pos (fun z hz => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    have hpos := (Nat.le_mul_of_pos_left x (jump_pos x)).trans' (cp x hx)
    omega)
  let num := (qs.map (fun q => jump q*(q+1))).prod
  let den := (qs.map (fun q => jump q*q-1)).prod
  have dpos : (0:ℚ) < den := by exact_mod_cast dp
  have h1 : (0:ℚ) < (H:ℚ)-1 := by linarith
  have h3 : (0:ℚ) < (H:ℚ)-3 := by linarith
  rw [weight_quotient qs cp] at total
  change 2^64*(A:ℚ) ≤ (2^64+1)*(B:ℚ)*((num:ℚ)/den*(weight H^O.length*(((H:ℚ)+1)/((H:ℚ)-3)))) at total
  unfold weight at total
  rw [div_pow] at total
  field_simp [ne_of_gt dpos,ne_of_gt h1,ne_of_gt h3] at total
  change 2^64*A*(H-1)^O.length*(H-3)*den ≤ (2^64+1)*B*(H+1)^(O.length+1)*num
  apply (Nat.cast_le (α:=ℚ)).mp
  push_cast [Nat.cast_sub (by omega : 1 ≤ H),Nat.cast_sub (by omega : 3 ≤ H)]
  rw [pow_succ ((H:ℚ)+1)]
  linarith only [total]
private def descending (a b : Entry) : Prop := b.p ≤ a.p
private instance : DecidableRel descending := fun a b => Nat.decLe b.p a.p
private instance : Std.Total descending := ⟨fun a b => Nat.le_total b.p a.p⟩
private instance : IsTrans Entry descending := ⟨fun _ _ _ ab bc => Nat.le_trans bc ab⟩

private def sweep (test : Entry → Bool) (U : ℕ) : List Entry → ℕ → ℕ → Bool
  | [],_,_ => true
  | e::es,X,Y =>
    let X' := X*(e.j*e.p-1)
    let Y' := Y*(e.j*(e.p+1))
    (decide (U ≤ e.p) || decide (Y' < X') || test e) && sweep test U es X' Y'

private def lowerProd (xs : List Entry) := (xs.map (fun z => z.j*z.p-1)).prod
private def upperProd (xs : List Entry) := (xs.map (fun z => z.j*(z.p+1))).prod

private theorem sweep_find {test : Entry → Bool} {U : ℕ} {e : Entry} (hi : e.p < U) :
    ∀ {xs X Y}, e ∈ xs → (∀ a b, xs = a ++ e::b →
      X*lowerProd (e::a) ≤ Y*upperProd (e::a)) → sweep test U xs X Y = true → test e = true
  | [],_,_,h,_,_ => by simp at h
  | z::zs,X,Y,mem,bound,yes => by
    simp only [sweep,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at yes
    rcases List.mem_cons.mp mem with eq|inTail
    · subst z
      have ok := bound [] zs rfl
      simp only [lowerProd,upperProd,List.map_cons,List.prod_cons,List.map_nil,List.prod_nil,mul_one] at ok
      exact yes.1.resolve_left (fun bad => bad.elim (not_le_of_gt hi) (not_lt_of_ge ok))
    · apply sweep_find hi inTail _ yes.2
      intro a b eq
      have lend := bound (z::a) b (by simpa only [List.cons_append,List.cons.injEq,true_and] using eq)
      simpa only [lowerProd,upperProd,List.map_cons,List.prod_cons,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using lend

private theorem sorted_reach {R : Finset ℕ} {O : List ℕ} {N A B H : ℕ}
    (s : Feasible R O N A B) (high : 5 ≤ H) (e : Entry) (low : 2 ≤ e.p)
    (cs : List Entry) (agree : ∀ z ∈ cs, z.j=jump z.p) (cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) →
      e.p ≤ q ∧ ∃ z ∈ cs, z.p=q) :
    ∀ a b, cs.insertionSort descending = a ++ e::b →
      (2^64*A*(H-1)^O.length*(H-3))*lowerProd (e::a) ≤
      ((2^64+1)*B*(H+1)^(O.length+1))*upperProd (e::a) := by
  intro a b eq
  have sorted := List.pairwise_insertionSort descending cs
  rw [eq] at sorted
  obtain ⟨_,right,cross⟩ := List.pairwise_append.mp sorted
  have pa : ∀ z ∈ a, e.p ≤ z.p := fun z hz => cross z hz e (by simp)
  have rightOrder := (List.pairwise_cons.mp right).1
  let qs := (e::a).map Entry.p
  have qlow : ∀ q ∈ qs, 2 ≤ q := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
    rcases List.mem_cons.mp hz with rfl|rest
    · exact low
    · exact low.trans (pa _ rest)
  have qc : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → q ∈ qs := by
    intro q hq hh hn
    obtain ⟨le,z,hz,eqz⟩ := cover q hq hh hn
    have hz' := (List.perm_insertionSort descending cs).mem_iff.mpr hz
    rw [eq] at hz'
    rcases List.mem_append.mp hz' with first|rest
    · exact List.mem_map.mpr ⟨z,List.mem_cons_of_mem _ first,eqz⟩
    rcases List.mem_cons.mp rest with he|last
    · exact List.mem_map.mpr ⟨e,by simp,he ▸ eqz⟩
    · have zle := rightOrder z last
      exact List.mem_map.mpr ⟨e,by simp,le_antisymm le (eqz ▸ zle)⟩
  have correct (z : Entry) (hz : z ∈ e::a) : z.j=jump z.p := by
    apply agree z
    apply (List.perm_insertionSort descending cs).mem_iff.mp
    rw [eq]
    rcases List.mem_cons.mp hz with hz|hz
    · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl hz))
    · exact List.mem_append_left _ hz
  have minus : ((e::a).map (fun z => z.j*z.p-1)) = (e::a).map (fun z => jump z.p*z.p-1) :=
    List.map_congr_left (fun z hz => by rw [correct z hz])
  have plus : ((e::a).map (fun z => z.j*(z.p+1))) = (e::a).map (fun z => jump z.p*(z.p+1)) :=
    List.map_congr_left (fun z hz => by rw [correct z hz])
  have h := reach_numbers s high qs qlow qc
  simp only [lowerProd,upperProd,minus,plus]
  simpa only [qs,List.map_map,Function.comp_def] using h
private def ordered (pool : ℕ → RowData) (cut : ℕ → ℕ → List ℕ → Bool) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0,_,_,_ => false
  | k+1,N,t,O =>
    if cut N t O then true else
      let A := 3*O.prod
      let B := 2^t
      let U := cutoff A B O.length
      let L := max N (B/(A-B)+1)
      let H := 8*U
      let X := 2^64*A*(H-1)^O.length*(H-3)
      let Y := (2^64+1)*B*(H+1)^(O.length+1)
      decide (B*(2^64+1) < A*2^64) && (decide (U ≤ L) ||
        match collect pool L H O with
        | none => false
        | some cs => sweep (fun e => ordered pool cut k (e.p+1) (t+((e.p+1)/e.w).log2) (e.p::e.kept))
          U (cs.insertionSort descending) X Y)

private theorem ordered_sound (pool : ℕ → RowData) (valid : ∀ w, (pool w).valid = true)
    (cut : ℕ → ℕ → List ℕ → Bool) (closed : ∀ N t O, cut N t O = true → Dead N t O) :
    ∀ k N t O, ordered pool cut k N t O = true → Dead N t O
  | 0,_,_,_,h => by simp [ordered] at h
  | k+1,N,t,O,h => by
    intro R s
    by_cases done : cut N t O = true
    · exact closed N t O done R s
    let A := 3*O.prod
    let B := 2^t
    let U := cutoff A B O.length
    let L := max N (B/(A-B)+1)
    let H := 8*U
    simp only [ordered,if_neg done,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    obtain ⟨margin,run⟩ := h
    obtain ⟨z,hz,hzU⟩ := ratio_bound s (cutoff_valid A B O.length margin)
    let p := R.min' ⟨z,hz⟩
    have hp : p ∈ R := R.min'_mem _
    have least : ∀ q ∈ R, p ≤ q := fun q hq => R.min'_le q hq
    have hi : p < U := (least z hz).trans_lt hzU
    have lb : ∀ q ∈ R, L ≤ q := fun q hq => max_le (s.floor q hq) (within s hq)
    have hU : 4 ≤ U := Nat.le_add_right 4 _
    have high : 5 ≤ H := by dsimp only [H]; omega
    have uH : U ≤ H := by dsimp only [H]; omega
    have pass := run.resolve_left (not_le_of_gt ((lb p hp).trans_lt hi))
    change (match collect pool L H O with
      | none => false
      | some cs => sweep (fun e => ordered pool cut k (e.p+1) (t+((e.p+1)/e.w).log2) (e.p::e.kept))
          U (cs.insertionSort descending) (2^64*A*(H-1)^O.length*(H-3)) ((2^64+1)*B*(H+1)^(O.length+1))) = true at pass
    cases ec : collect pool L H O with
    | none => simp [ec] at pass
    | some cs =>
      rw [ec] at pass
      have pos : ∀ c ∈ O, 0<c := fun c h => (s.reserves c h).pos
      have free : ∀ q ∈ R, q ∉ fixed := fun q h hq => s.absent q hq h
      have cover : ∀ q ∈ R, q < H → (∀ r ∈ R, ¬r ∣ q+1) → p ≤ q ∧ ∃ z ∈ cs, z.p=q := by
        intro q hq hh hn
        obtain ⟨i,w,F,ip,sp,eq⟩ := shape_no_internal s hq hn
        have he := collect_complete valid pos sp ip eq (s.primes q hq).1 (lb q hq) hh (free q hq) ec
        exact ⟨least q hq,_,he,rfl⟩
      obtain ⟨i,w,F,ip,sp,eq⟩ := least_shape s hp least
      have he := collect_complete valid pos sp ip eq (s.primes p hp).1 (lb p hp) (hi.trans_le uH) (free p hp) ec
      let e : Entry := ⟨p,w,F.reverse,jump p⟩
      have reach := sorted_reach s high e (s.primes p hp).1.two_le cs (collect_agree valid ec) cover
      have recur := sweep_find (e:=e) hi ((List.perm_insertionSort descending cs).mem_iff.mpr he) reach pass
      exact ordered_sound pool valid cut closed k _ _ _ recur _ (next_dyadic s hp least sp eq)


private inductive RowTree where
  | x
  | n (row : RowData) (left right : RowTree)

private def RowTree.valid : RowTree → Bool
  | .x => true
  | .n r l h => r.valid && l.valid && h.valid

private def RowTree.seek (w : ℕ) : RowTree → RowData
  | .x => default
  | .n r l h => if w = r.w then r else if w < r.w then l.seek w else h.seek w

private theorem RowTree.seek_valid (w : ℕ) : ∀ t : RowTree, t.valid = true → (t.seek w).valid = true
  | .x,_ => rfl
  | .n r l h,yes => by
    simp only [RowTree.valid,Bool.and_eq_true] at yes
    unfold RowTree.seek
    split
    · exact yes.1.1
    · split
      · exact l.seek_valid w yes.1.2
      · exact h.seek_valid w yes.2

private structure GoodTree where
  tree : RowTree
  valid : tree.valid = true

private def GoodTree.join (r : RowData) (l h : GoodTree) (hr : r.valid = true) : GoodTree :=
  ⟨.n r l.tree h.tree, by simp only [RowTree.valid,hr,l.valid,h.valid,Bool.and_true]⟩


private def tip (r : RowData) : RowTree := .n r .x .x
private def leaf (w k c : ℕ) : RowTree := .n ⟨w,k,[],c⟩ .x .x
private def branch (w k c : ℕ) (l h : RowTree) : RowTree := .n ⟨w,k,[],c⟩ l h


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab3 : GoodTree := GoodTree.mk (.n ⟨1,60,[4,12,28,124,508,32764,524287,2097148,8589934588],128517769810822996713703890411234626055662855111043⟩ .x (.n ⟨43,43,[22012,369367187455],5423749⟩ (.n ⟨13,42,[412,6655,436207615],201602974339⟩ (.n ⟨11,41,[172,2952790014],42448568466815631747⟩ (tip ⟨5,40,[76,316,5116,20478,81919,327679,5242879,85899345919],7177353674874040123387986307⟩) .x) (.n ⟨19,39,[148,604,2428,159383550],3163750062862777758603⟩ (tip ⟨17,32,[268,1084,4348,4456444,71303167],23925418403070567389153245571⟩) (.n ⟨31,35,[246,3966,15868,253948,1015804,1040187390,1065151889407,4260607557630],2564190822188675⟩ .x (tip ⟨37,22,[292],389⟩)))) (.n ⟨67,40,[8574,137214,562036734],562394244579148167⟩ (.n ⟨61,35,[1949,7804,124927,1998847,31981564,127926271,8187281404],10568703606900703⟩ (tip ⟨55,6,[436,1756,7036],3⟩) (tip ⟨65,7,[4156,16636],50051⟩)) (.n ⟨103,40,[3292,52735,843774,216006654],6283794884940794268948283781⟩ (.n ⟨79,39,[628,2524,40445,10354687],281892551066009965⟩ (tip ⟨73,36,[37375,598015,153092094],1252180357⟩) (tip ⟨85,6,[10876],7⟩)) (leaf 109 5 6504839))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab6 : GoodTree := GoodTree.mk (.n ⟨487,49,[62334,1045824536574],11718260015747⟩ (.n ⟨271,38,[2164,138748,2273312767],32125526539079299991926925⟩ (.n ⟨157,44,[1254,20094,5394478923774],2835458750288800874953347⟩ (.n ⟨143,37,[2287,9150,36604,146430,2342910,149946364,38386270207,2456721293310,9826885173244,39307540692991],142306101098808630886248403206019⟩ .x (.n ⟨151,26,[19324],51335⟩ .x (tip ⟨155,5,[2476],4739⟩))) (.n ⟨209,32,[13375,214014,54788094,224412041215],483⟩ (tip ⟨187,19,[1493,98041855],15942021⟩) (.n ⟨221,15,[3534,56574],189059⟩ (tip ⟨215,14,[3438,55039,14090239],42115⟩) (leaf 247 22 1050930233745)))) (.n ⟨323,27,[5164,20668,21168124],21299802876428675⟩ (.n ⟨313,33,[10012,160254,656408574,168040595455],1043644745⟩ (leaf 305 7 677497731) .x) (.n ⟨341,30,[1396735,22347775,357564415],25859740181917⟩ (tip ⟨335,33,[351272956,1438814044156],46752423442840926334079778691⟩) (.n ⟨403,11,[3301375],5⟩ (tip ⟨373,30,[190974,200252850174],947241603⟩) (.n ⟨481,18,[15390,61564,985087,15761404,63045631],0⟩ (tip ⟨407,6,[6508],3⟩) .x))))) (.n ⟨559,32,[4468,286207,18317311,293076988,18756927487],273039178590012407⟩ (.n ⟨541,36,[17311,276988,17727484,72611790844],86094505111⟩ (.n ⟨527,11,[33727],98179⟩ (tip ⟨515,8,[527356],413⟩) .x) .x) (.n ⟨607,34,[4855,77693,5091885055,81470160894],92241⟩ (.n ⟨589,25,[301564],23050673737221219⟩ (tip ⟨571,31,[18268,1169407,4789895167],522560011873860632805⟩) .x) (.n ⟨671,32,[10732,171774,703594495],9552101⟩ (.n ⟨635,27,[10156,40638,162558,41615359,2663383038],355604138991108437⟩ (.n ⟨631,38,[330825724],3470960269⟩ (leaf 629 4 0) .x) .x) (branch 737 27 196234166501 (.n ⟨731,26,[47906815],37⟩ (tip ⟨715,1,[5716],0⟩) .x) .x))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab7 : GoodTree := GoodTree.mk (.n ⟨1651,30,[13204,3462397951],73087687293827⟩ (.n ⟨991,29,[31710,8118270],62144995⟩ (.n ⟨823,42,[6742014],857916926273601776296325⟩ (.n ⟨817,26,[1673212,26771454,6853492734],47767⟩ (tip ⟨803,29,[13156351,210501631],62019027399⟩) .x) (.n ⟨871,24,[6967,27868,445948],6014708404478573⟩ (.n ⟨859,29,[27487,109948,7036924,112590847,461172113407],1761591619⟩ .x (leaf 869 3 0)) (branch 935 1 3 (leaf 883 5 0) (tip ⟨949,11,[30364,121468],3⟩)))) (.n ⟨1213,32,[2543845375,10419590660094],123486539⟩ (.n ⟨1087,25,[145894670334],49833⟩ (.n ⟨1027,25,[8213,137841606655],1512095621⟩ .x (.n ⟨1037,16,[1061887],72401291⟩ .x (tip ⟨1039,3,[33247],31⟩))) (.n ⟨1133,31,[72510,1160188,74252287,4752146430,4866197946367],80563096452985526412008309881⟩ (.n ⟨1117,11,[2287615],391⟩ (leaf 1105 2 0) .x) (tip ⟨1159,9,[148351,2373628],0⟩))) (.n ⟨1397,28,[22888444,1464860668],12270321893⟩ (.n ⟨1273,25,[166854655],0⟩ (leaf 1241 3 0) (.n ⟨1333,20,[42654,10919934],59781⟩ (.n ⟨1279,15,[10228,163708,10477564,41910268],3⟩ .x (tip ⟨1291,16,[660988],715159197⟩)) (.n ⟨1343,5,[85951],0⟩ .x (tip ⟨1355,2,[21676],0⟩)))) (.n ⟨1591,15,[12724],11⟩ .x (tip ⟨1627,3,[13015],0⟩))))) (.n ⟨2143,36,[4494196734],573654418055⟩ (.n ⟨1663,37,[13623295,217972734,228560979623935],1499510139⟩ (tip ⟨1661,10,[425214],7⟩) (.n ⟨1951,34,[62431,998910,15982588,1022885884,16366174207,65464696828,1047435149310,4189740597247,67035849555967],17578326876322048687⟩ (.n ⟨1741,15,[222847,3565567,14262268,228196350],2151⟩ (tip ⟨1727,3,[27631],0⟩) (leaf 1751 5 3)) (.n ⟨2053,24,[1051135,269090814],3⟩ (.n ⟨1963,10,[1005055],0⟩ (tip ⟨1957,18,[4007935,1026031615],7⟩) (tip ⟨2041,24,[1070071807,68484595708],63623⟩)) (tip ⟨2077,23,[16614,265854,17423138814],96899⟩)))) (branch 2287 18 5241 (tip ⟨2159,5,[138173],0⟩) .x))) (by decide +kernel)

private def tab5 : GoodTree := GoodTree.join ⟨793,26,[25372,406015,103940095,1663041534],0⟩ tab6 tab7 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab10 : GoodTree := GoodTree.mk (.n ⟨3301,22,[105628],13162877468295⟩ (.n ⟨2623,28,[83934,1342974,5500829694],2640344015⟩ (.n ⟨2503,35,[80095,328073215],80908051642444235141⟩ (.n ⟨2435,28,[38956,155839,10213130239,653640335356],2643837395⟩ (tip ⟨2431,11,[19444,77788],0⟩) (branch 2449 3 59 .x (tip ⟨2479,3,[19830],0⟩))) (.n ⟨2557,26,[20454,83787775],3904587849⟩ (tip ⟨2539,7,[20308,1299964],241⟩) (tip ⟨2567,11,[41068,10514430],3⟩))) (.n ⟨2881,31,[23601148,1510473724,96670318588],449⟩ (.n ⟨2717,19,[43468],757⟩ (.n ⟨2683,14,[1373695],5⟩ (leaf 2669 3 0) (leaf 2705 2 0)) (leaf 2795 2 0)) (.n ⟨2981,30,[47694,763135],7767442377⟩ .x (.n ⟨3193,19,[1634815,26157055],4106887⟩ (tip ⟨3181,7,[25444,101788],329⟩) .x)))) (.n ⟨3937,26,[31492,129007615],74089⟩ (.n ⟨3397,34,[27172],429543173060708461⟩ (leaf 3343 38 0) (.n ⟨3523,20,[112734,1803775,7388266494],3⟩ (leaf 3443 5 0) (branch 3847 15 12501569 (branch 3553 3 0 .x (tip ⟨3811,2,[30484],0⟩)) .x))) (.n ⟨3967,35,[31735,507775,8124414,2079850495],18006753⟩ (leaf 3965 1 0) (.n ⟨4115,28,[263359,67420158,269680639,4314890239],2084695985228464365⟩ (.n ⟨4069,20,[133332988],15525245575⟩ .x (tip ⟨4087,26,[523134,8370175],3286355⟩)) (.n ⟨4153,16,[132894],0⟩ .x (leaf 4199 7 0)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab11 : GoodTree := GoodTree.mk (.n ⟨5113,41,[163614,41885695,11243605905637374],21890569658499⟩ (.n ⟨4831,38,[38644,618367],56094893395891312610403⟩ (.n ⟨4429,31,[2267647,9288286207],3161069272919714101123⟩ (leaf 4355 1 0) (.n ⟨4681,11,[149791,599167],49035⟩ (.n ⟨4567,25,[36535,149651454],20722287531247⟩ (leaf 4433 5 0) .x) (branch 4819 19 491969942795043053 (tip ⟨4699,2,[37588],0⟩) .x))) (branch 5023 30 643 (.n ⟨4867,13,[38935,9967615],341⟩ (.n ⟨4861,15,[38884],437330985443⟩ (tip ⟨4849,7,[38788,155167,620668,2482684],0⟩) .x) (tip ⟨4891,7,[39127,626047],1477⟩)) (leaf 5077 9 11))) (.n ⟨5461,35,[2796028,44736508,732963012604,750554124910588],429673923486594435⟩ (branch 5293 27 43653 (.n ⟨5149,8,[659068],0⟩ (tip ⟨5119,10,[10483711],0⟩) (.n ⟨5167,8,[41335,661375],0⟩ .x (leaf 5291 1 0))) (.n ⟨5357,22,[342847,1371391,1404305404],88348377461⟩ (tip ⟨5321,4,[85134],0⟩) .x)) .x)) (by decide +kernel)

private def tab9 : GoodTree := GoodTree.join ⟨4327,35,[141787134],5⟩ tab10 tab11 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab12 : GoodTree := GoodTree.mk (.n ⟨8191,40,[65524,1048444,4193788,4503049871556604],88419132197430492551⟩ (.n ⟨7033,27,[225055,14749270015],16459067633029⟩ (.n ⟨6751,21,[13826044,14157873150,56631492607],1949115957981⟩ (.n ⟨6331,17,[202588,810367,3241468,12965887],0⟩ (branch 5951 28 0 (tip ⟨5797,2,[46373],0⟩) (tip ⟨6283,21,[201054,51470334,823525375],0⟩)) (branch 6493 6 255 (branch 6343 33 140677 .x (tip ⟨6479,21,[6634494,106151935],5⟩)) (tip ⟨6677,30,[1709308,109395967,28677496635388],137422817167950004691⟩))) (.n ⟨6871,22,[879487,56287228,900595710],9879883⟩ (branch 6793 23 5 .x (leaf 6851 5 0)) (.n ⟨6901,28,[220830,3533310,14472445950],66182305780242457333688335224439⟩ .x (tip ⟨6967,21,[55734,14268415],495⟩)))) (.n ⟨7933,31,[253854,4061695],5617⟩ (.n ⟨7747,19,[61974,253853695],70664541⟩ (.n ⟨7519,17,[962431,3849724],3883497⟩ (tip ⟨7087,3,[56694],5⟩) (.n ⟨7657,4,[61255],0⟩ (tip ⟨7591,4,[242908],17⟩) .x)) (.n ⟨7891,31,[252508],35757344076873511665189981⟩ (tip ⟨7873,27,[251932,64495614],77189⟩) (leaf 7927 17 110349015))) (tip ⟨8137,15,[65094,16664574],0⟩))) (.n ⟨8401,25,[68820991],3935⟩ (branch 8279 8 365 (leaf 8203 1 0) .x) (tip ⟨8431,9,[269791,1079167],1271⟩))) (by decide +kernel)

private def tab8 : GoodTree := GoodTree.join ⟨5503,47,[11540627454],4939069343023493⟩ tab9 tab12 (by decide +kernel)

private def tab4 : GoodTree := GoodTree.join ⟨2413,29,[1295469510655],20032160646007⟩ tab5 tab8 (by decide +kernel)

private def tab2 : GoodTree := GoodTree.join ⟨127,50,[17045651454],3949195⟩ tab3 tab4 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab17 : GoodTree := GoodTree.mk (.n ⟨10111,32,[82829310],3954873661825775323538499067845928835⟩ (branch 9661 24 2599306965762379 (.n ⟨9133,17,[292254,4676095],2387⟩ (.n ⟨9053,23,[579390],43762051⟩ (tip ⟨8723,22,[2286682108],4377283741276541351063⟩) .x) (.n ⟨9271,18,[74167,296670,1215168508],39412924741763⟩ (.n ⟨9151,19,[73207],15558254543569⟩ .x (branch 9253 17 3752171 (tip ⟨9211,7,[1179007],0⟩) .x)) (.n ⟨9577,9,[1225854],235⟩ (.n ⟨9343,17,[1224605695],715⟩ .x (tip ⟨9503,5,[152047],3⟩)) (tip ⟨9581,17,[39243775],98181⟩)))) (.n ⟨10033,30,[321054,5136892,1315045374,21040726014],1629⟩ (.n ⟨9739,19,[77908,4986364,19945468,319127548],7403⟩ (.n ⟨9721,7,[77767],597⟩ (branch 9703 1 0 (leaf 9697 7 11) (branch 9707 2 0 .x (leaf 9713 1 0))) (tip ⟨9733,13,[311455,79732735],373⟩)) (.n ⟨10013,7,[640830],1021⟩ (.n ⟨9755,3,[156079],0⟩ .x (leaf 9781 6 0)) (leaf 10027 2 0))) .x)) (.n ⟨13081,26,[104644,6858211324],87785265181027640976916963⟩ (branch 10901 26 743 (branch 10319 2 0 (branch 10159 23 1227 (tip ⟨10117,10,[80935,20719615],3⟩) (.n ⟨10279,13,[328927,5262847,84205567],0⟩ (tip ⟨10267,9,[82134,1314174],731⟩) .x)) (branch 10519 8 61485760749 (.n ⟨10333,16,[84647935],231⟩ .x (tip ⟨10439,7,[668095],0⟩)) (.n ⟨10715,4,[171436,685756],0⟩ (.n ⟨10663,13,[341214],3⟩ (tip ⟨10621,5,[339868],0⟩) .x) (.n ⟨10849,9,[1388668],3785189⟩ (leaf 10727 3 235) (leaf 10867 7 231))))) (.n ⟨11923,30,[381535],0⟩ (.n ⟨11653,18,[5966335,95461374],5⟩ (branch 11407 11 2497 .x (tip ⟨11563,3,[370015],0⟩)) .x) (.n ⟨12883,25,[6596095,1688600575],14402899⟩ (branch 11957 7 0 .x (leaf 12749 2 5)) .x))) (leaf 13115 2 0))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab18 : GoodTree := GoodTree.mk (.n ⟨15583,32,[7978495,133856950747135],331⟩ (.n ⟨14003,19,[896188,3584764,14339070],472194400485⟩ (.n ⟨13343,25,[54652927],5849262467⟩ .x (.n ⟨13459,19,[430687,6891004,1764098047,28225568767],93571⟩ .x (.n ⟨13933,28,[7133695,29219618815],237⟩ (branch 13889 22 171432065411 (branch 13759 9 1889 (tip ⟨13481,4,[215694],3⟩) .x) .x) (tip ⟨13991,8,[3581694],383⟩)))) (.n ⟨15493,31,[7932415],638933⟩ (.n ⟨14143,26,[452575],9553125⟩ (tip ⟨14131,7,[1808767,7235068],0⟩) (.n ⟨14405,7,[921918,3687679],349⟩ .x (.n ⟨15391,14,[123124,492511,1970047],120996171⟩ (tip ⟨15067,1,[120534],0⟩) .x))) (leaf 15553 3 0))) (.n ⟨15607,37,[1997694],7146566658691⟩ .x (.n ⟨16171,17,[129367,2069884,8279551,529891327],4725⟩ (branch 15637 7 0 .x (tip ⟨15769,5,[504607,2018428],11⟩)) (tip ⟨16273,26,[520734,133308415],981732935119⟩)))) (by decide +kernel)

private def tab16 : GoodTree := GoodTree.join ⟨13183,34,[],1762804295⟩ tab17 tab18 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab21 : GoodTree := GoodTree.mk (.n ⟨19423,24,[621535,2545811455],128234079117812355⟩ (.n ⟨18293,25,[4683007,74928124,306905612284],20723211027431⟩ (.n ⟨18127,28,[152060297215],30341⟩ (.n ⟨16531,21,[528991,2115964],2151⟩ .x (branch 16549 16 3884141 .x (.n ⟨17329,5,[2218110],349⟩ (branch 16771 4 0 .x (.n ⟨16783,12,[537054],0⟩ .x (leaf 16847 1 0))) (tip ⟨17701,12,[141604,2265724,9062911],1749⟩)))) (tip ⟨18161,16,[290574,4649215],1779⟩)) (.n ⟨18829,22,[150629,38561788],13623103805677245350861⟩ (.n ⟨18301,23,[585631,599687167,614079660030],16696966300239⟩ .x (.n ⟨18541,18,[9492988,37971967,607551484,2430205950,9720823804],0⟩ .x (tip ⟨18817,2,[150535],0⟩))) (branch 19093 8 0 .x (.n ⟨19151,7,[306414,4902655],0⟩ .x (leaf 19177 3 0))))) (branch 20941 28 8235345560041 (.n ⟨19939,25,[159508,2552191,10208764],61533834351⟩ (.n ⟨19477,21,[155815,2493054],10438863⟩ (branch 19447 12 403 (leaf 19441 12 4815) .x) (leaf 19783 2 0)) (branch 20479 25 1121601990934893 (.n ⟨20023,11,[640734,10251774,164028414],0⟩ (leaf 20017 6 0) (branch 20233 6 0 .x (leaf 20435 1 0))) (.n ⟨20683,11,[661854],9847763⟩ (leaf 20533 7 0) .x))) (.n ⟨20983,19,[671455],0⟩ (tip ⟨20971,2,[167767],0⟩) (.n ⟨21461,24,[343374,1406468094,360055832574],5622091⟩ (tip ⟨21409,10,[685087],0⟩) (.n ⟨21593,6,[345484,1381951],231⟩ (tip ⟨21527,10,[88174590],343⟩) (branch 22661 6 483 (leaf 22145 2 603) (.n ⟨22847,3,[365548],0⟩ (leaf 22753 1 0) .x))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab22 : GoodTree := GoodTree.mk (.n ⟨26407,29,[211255,54081534,221517971455],190551⟩ (.n ⟨26161,27,[209284,53577727],1558894210629682629⟩ (.n ⟨23573,28,[377167,6034684,24138748,24718082047,98872328188],7205148475627⟩ .x (branch 25363 19 5817035 (branch 25327 5 0 (tip ⟨23749,1,[189988],0⟩) .x) (branch 25513 5 0 (tip ⟨25447,5,[203575],0⟩) .x))) .x) (.n ⟨27515,25,[440239,1760958,7043839,461625098236],30328228432419372882341663156039043⟩ (.n ⟨26543,21,[1698750,6795007,27180028,434880508],11790100251635⟩ .x (.n ⟨27133,31,[56902025214],355⟩ (tip ⟨27001,2,[216007],0⟩) (.n ⟨27487,14,[219894,3518335,56293375],0⟩ (tip ⟨27305,7,[6990078],0⟩) .x))) (.n ⟨27913,28,[893214,3658612734],0⟩ (.n ⟨27859,21,[222871,3565950,57055230],778084739⟩ (tip ⟨27533,6,[1762108],0⟩) .x) (.n ⟨28271,18,[452335],407758881151⟩ (.n ⟨28183,13,[14429694],0⟩ .x (tip ⟨28237,4,[225895],0⟩)) (.n ⟨30781,13,[246244,984988],2015506051⟩ (tip ⟨30367,12,[242935],1777⟩) .x))))) (by decide +kernel)

private def tab20 : GoodTree := GoodTree.join ⟨23263,28,[744415],13932808015⟩ tab21 tab22 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab23 : GoodTree := GoodTree.mk (branch 34417 26 16593341497673 (.n ⟨34303,35,[1097695,294660526309374],24554967752299633⟩ (.n ⟨32629,29,[261028,1044124,66824190,17517560987644],9807862869541013291730554471⟩ (branch 31597 21 3667 (tip ⟨31369,15,[1003807,64243708],26821⟩) (.n ⟨32539,25,[1091827662847],232547912389104927643279089831765688675⟩ (branch 32239 10 5718749 .x (leaf 32341 7 0)) .x)) (.n ⟨33001,20,[1056028,16896511,17302028287,69208113148],19881677342179⟩ .x (branch 33371 4 0 (.n ⟨33167,12,[530668],633⟩ (tip ⟨33079,6,[1058527],601⟩) (leaf 33223 13 27727)) (leaf 34099 13 0)))) .x) (.n ⟨35389,27,[1132444,4529790,296864448510,1187457794047,18999324704764],102850380007⟩ (.n ⟨34687,43,[71038974],19825979834733⟩ (leaf 34505 1 0) (branch 35123 10 0 (branch 34879 6 0 (tip ⟨34831,4,[278647],0⟩) .x) .x)) (.n ⟨37657,19,[19743113215],204931⟩ (.n ⟨37453,17,[1198494],0⟩ (branch 36607 25 11305341634527 (branch 36311 6 1003 (tip ⟨35401,8,[1132828,18125311],229⟩) .x) (.n ⟨37027,22,[75831295],763⟩ .x (branch 37087 5 0 (leaf 37069 1 0) (tip ⟨37447,9,[4793214,76691454],0⟩)))) (tip ⟨37603,24,[1203294,19252735],867⟩)) (branch 39493 25 0 (branch 38953 31 29223473353311867 (branch 38473 9 0 (.n ⟨38257,15,[1253605375],845⟩ .x (tip ⟨38419,17,[307351,19670527],16046408812157⟩)) (branch 38753 7 763 (leaf 38491 5 0) (leaf 38879 6 0))) (branch 38959 5 483 .x (leaf 39463 2 0))) (.n ⟨39751,23,[1272030,1302560764,83363889148,333455556607],326695829739⟩ .x (branch 39877 6 365 .x (leaf 40021 4 255))))))) (by decide +kernel)

private def tab19 : GoodTree := GoodTree.join ⟨31231,31,[],51954005⟩ tab20 tab23 (by decide +kernel)

private def tab15 : GoodTree := GoodTree.join ⟨16381,39,[134193148],93258110895371044749540205511178238366716354249077⟩ tab16 tab19 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab27 : GoodTree := GoodTree.mk (.n ⟨42943,7,[1374175],0⟩ (branch 40903 29 0 (.n ⟨40717,25,[21347434495],1094459574001⟩ (tip ⟨40639,24,[340904640511],132909025477⟩) .x) (.n ⟨40955,23,[655278,10484479,167751676,671006719,2684026876],164573561329⟩ (tip ⟨40927,28,[327415],7915⟩) (.n ⟨42545,20,[680718,10891516,43566076,174264319,178446663678],16550395691987⟩ (branch 41683 10 0 (tip ⟨41353,4,[1323295],0⟩) .x) (.n ⟨42739,10,[1367644,5470590],0⟩ (.n ⟨42547,5,[340374],3⟩ .x (leaf 42551 6 0)) .x)))) (.n ⟨47597,24,[761550,3194180599804],1918302198353641939⟩ (.n ⟨44161,19,[353284],203176311442515630720074207⟩ (.n ⟨43307,16,[2838167548],17381576854226485879⟩ .x (.n ⟨43637,10,[11171068,178737151],231⟩ (branch 43453 6 5 .x (tip ⟨43459,5,[1390687],329⟩)) .x)) (.n ⟨46741,5,[373927],0⟩ (.n ⟨45611,7,[729773],0⟩ .x (leaf 45683 3 743)) (tip ⟨47371,10,[1515871],0⟩))) (.n ⟨50203,21,[105283321855],479⟩ (.n ⟨50161,25,[1605148,6420604,410918910,6574702588,26298810367],3422000790126973829999⟩ (tip ⟨47743,17,[1527774,391110654],0⟩) .x) (branch 51553 22 2623524045 (.n ⟨50647,23,[405175],0⟩ (leaf 50263 18 32687723) (branch 51181 2 0 (leaf 50893 5 0) (leaf 51491 1 0))) (tip ⟨51571,8,[412564,1650268],225155⟩))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab28 : GoodTree := GoodTree.mk (branch 61849 28 88861983203 (.n ⟨55141,27,[441127,1764508,28232188,7227441148],4196847436944967269455⟩ (.n ⟨53141,20,[55722377215],867⟩ (.n ⟨52813,25,[432644095,6922305534],28426623⟩ (leaf 52399 1 0) (tip ⟨53131,3,[425044],0⟩)) (.n ⟨53503,23,[1712095,27393534,112203923455],0⟩ .x (branch 54973 14 0 (.n ⟨54739,6,[7006588],341⟩ (.n ⟨53971,3,[431767],0⟩ (leaf 53801 2 3) (leaf 53989 1 0)) .x) (leaf 54997 9 601)))) (.n ⟨56251,25,[450007,1843232767,7372931071],25804619891827⟩ (branch 55717 19 229 (.n ⟨55207,15,[113063934],3⟩ .x (.n ⟨55711,14,[114096127],733⟩ (leaf 55513 4 0) .x)) (tip ⟨55723,23,[116859600895,1869753614334],0⟩)) (.n ⟨56263,26,[1800412],45990639⟩ .x (branch 57553 5 633 (leaf 56639 4 0) (.n ⟨60733,12,[497524735],1377⟩ (.n ⟨60667,2,[485334],0⟩ (tip ⟨60079,1,[480628],0⟩) .x) (tip ⟨61561,15,[492484,1969950,2017230847],979⟩)))))) (branch 63463 27 96903 (branch 62983 16 5 (branch 62647 9 0 (tip ⟨62521,17,[2000668,8002687,8194752508],0⟩) (branch 62803 6 0 (leaf 62719 5 449) .x)) (leaf 63127 16 32621051)) .x)) (by decide +kernel)

private def tab26 : GoodTree := GoodTree.join ⟨52321,35,[6697087,26788351,107153404,27431272447,109725089790,438900359167,1755601436670],1007217371169357⟩ tab27 tab28 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab30 : GoodTree := GoodTree.mk (.n ⟨69247,29,[553974,8863615,36305371135,580885938174,9294175010814],0⟩ (.n ⟨68071,30,[8713087,34852351,557637631,2284083740671],524704183508793271065429197037⟩ (.n ⟨66433,21,[34013694,544219134],0⟩ (.n ⟨65257,19,[522054],6112235⟩ (.n ⟨65017,19,[8322174],0⟩ (.n ⟨64993,17,[2079772,532422654],0⟩ (leaf 63583 2 0) .x) .x) (.n ⟨66397,21,[2175696895,556978405374],881⟩ (.n ⟨65839,7,[8427391],0⟩ (leaf 65405 1 0) (leaf 66307 4 0)) .x)) (.n ⟨67439,9,[69057534],0⟩ (.n ⟨66463,15,[544464895],22135237⟩ .x (tip ⟨67171,4,[537367],0⟩)) (tip ⟨67447,16,[138131455],0⟩))) (.n ⟨68707,22,[549654,576356089854],0⟩ .x (tip ⟨68809,7,[2201887],1871⟩))) (branch 71551 27 12541050603207 (.n ⟨71509,18,[9153148,146450428,9372827647],255⟩ (.n ⟨70993,18,[2271775,36348415],3551⟩ (.n ⟨69641,12,[1114254],5718907⟩ .x (.n ⟨69773,14,[17861884,71447548],601⟩ .x (tip ⟨70897,3,[567174],0⟩))) .x) (tip ⟨71539,23,[2289244,9156988],279605929192211783⟩)) (.n ⟨73063,23,[598532094],97928137⟩ (.n ⟨72517,9,[9282175,148514814],0⟩ .x (tip ⟨72643,13,[2324575],386947⟩)) (tip ⟨74167,13,[2430304255],0⟩)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab32 : GoodTree := GoodTree.mk (.n ⟨82213,21,[2630815],5882871⟩ (.n ⟨80263,25,[168323710974],32227⟩ (.n ⟨77089,22,[631513084,10104209407],7550839243093⟩ (.n ⟨75373,12,[2411935],127877⟩ (tip ⟨74863,5,[2395614],0⟩) (.n ⟨76459,6,[2446687],0⟩ (leaf 75391 4 49475) (.n ⟨76637,5,[4904764],0⟩ (tip ⟨76603,5,[2451295],0⟩) (leaf 76837 10 0)))) (.n ⟨80137,20,[2625929214,42014867455],0⟩ (.n ⟨77915,6,[1246638,4986556],0⟩ (.n ⟨77363,8,[19804924],0⟩ .x (leaf 77863 7 627)) (tip ⟨78907,3,[631254],0⟩)) .x)) (branch 82127 12 815350101 (.n ⟨81905,6,[1310479],237⟩ (.n ⟨81853,17,[41908735],0⟩ (leaf 81691 1 0) .x) (tip ⟨81919,7,[2621407],255⟩)) .x)) (branch 84823 16 11977301 (.n ⟨83893,26,[42953215],11⟩ (.n ⟨82709,13,[1355104255],0⟩ (leaf 82231 11 973) (leaf 83501 1 0)) (.n ⟨84151,4,[2692828],3⟩ .x (leaf 84227 1 0))) (.n ⟨86801,24,[5688590335],1777⟩ (branch 85711 14 62031446347 (.n ⟨85303,11,[698802174],1347⟩ (branch 84937 4 0 .x (leaf 85093 4 0)) (leaf 85693 2 3)) (.n ⟨86221,6,[689764],0⟩ (tip ⟨85843,11,[43951615],0⟩) (.n ⟨86603,9,[5542591],1779⟩ (tip ⟨86371,4,[690964],0⟩) (leaf 86773 4 0)))) (leaf 87197 5 0)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab33 : GoodTree := GoodTree.mk (branch 92149 23 252101060966508437490787 (.n ⟨90101,23,[23065854,94477746175],2119353087⟩ (.n ⟨88309,10,[180856830],2281⟩ (.n ⟨88279,13,[706228,45198847],496878145⟩ (leaf 87763 16 161981776845) .x) (.n ⟨88321,14,[706564],0⟩ .x (branch 88477 4 0 .x (tip ⟨89311,1,[714484],0⟩)))) .x) (branch 94291 17 2261 (branch 93599 17 0 (.n ⟨92411,22,[23657215],513295093⟩ .x (tip ⟨93551,6,[1496815,23949054],0⟩)) .x) (.n ⟨100711,14,[3222748,51564030,206256127],0⟩ (tip ⟨95383,14,[48836095],0⟩) (.n ⟨101293,15,[3241375],158039⟩ .x (leaf 101321 3 0))))) (by decide +kernel)

private def tab31 : GoodTree := GoodTree.join ⟨87263,25,[1396204,5584830,89357308,5718867964,22875471871,366007549948],0⟩ tab32 tab33 (by decide +kernel)

private def tab29 : GoodTree := GoodTree.join ⟨74803,18,[612786174],355⟩ tab30 tab31 (by decide +kernel)

private def tab25 : GoodTree := GoodTree.join ⟨63487,32,[],1210330503⟩ tab26 tab29 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab36 : GoodTree := GoodTree.mk (.n ⟨104521,35,[856236030,3507142787068,56114284593151,224457138372607],7027801014643⟩ (.n ⟨102073,16,[13378912254],131278651841⟩ (branch 101503 23 18388806759497963 .x (tip ⟨101783,13,[416903167],633⟩)) (.n ⟨103129,7,[13200510],100135977455⟩ (.n ⟨102773,13,[6577471,420958207],731⟩ (.n ⟨102331,16,[838295550],5423335⟩ .x (leaf 102349 3 1145)) (leaf 103051 10 3657)) (.n ⟨103633,16,[3316254,848961535,13583384574],255⟩ (tip ⟨103141,9,[825124],29545⟩) (tip ⟨103759,9,[830068],0⟩)))) (.n ⟨106483,18,[3407454],62063⟩ (.n ⟨106271,19,[1700334],485⟩ (branch 104557 20 76901 .x (.n ⟨104705,3,[1675279],0⟩ .x (leaf 106201 3 0))) (leaf 106303 4 0)) (.n ⟨107671,24,[13781884,882040828],456212803⟩ (.n ⟨107629,20,[3444127,220424191],123391⟩ (leaf 107591 1 0) .x) (.n ⟨109951,11,[3518428],455⟩ (branch 109093 17 0 .x (leaf 109603 1 0)) (tip ⟨110059,16,[56350204,901603327,3606413310],0⟩))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab37 : GoodTree := GoodTree.mk (.n ⟨126943,25,[64994814,1039917055,16638672894],12203043537363⟩ (.n ⟨113143,34,[3620575],732821967⟩ (branch 111487 22 85869157 (.n ⟨110617,17,[884935,14158975,3624697855],46799⟩ .x (tip ⟨111421,17,[891364,3651043327],43270381⟩)) (.n ⟨112501,23,[3600030,921608191,943726788607,3774907154428],0⟩ .x (.n ⟨113069,9,[115782655],0⟩ (tip ⟨112937,3,[1806988],3⟩) (tip ⟨113083,8,[3618655,57898494],0⟩)))) (.n ⟨125857,20,[65985314814],0⟩ (.n ⟨124939,19,[255875068],648812347881⟩ (.n ⟨124273,6,[3976735],0⟩ (.n ⟨120289,11,[61587964,985407487],10338545⟩ (leaf 119743 3 0) (.n ⟨123127,6,[15760254],0⟩ (leaf 121459 1 869) .x)) .x) (.n ⟨125233,7,[64119294],0⟩ .x (tip ⟨125593,4,[4018974],0⟩))) .x)) (branch 130513 27 2301474933 (branch 130183 22 0 (.n ⟨129211,10,[1033687,4134750],999⟩ (leaf 127153 1 0) .x) (tip ⟨130429,13,[1043430,16694908,66779647],507298021⟩)) (.n ⟨130723,11,[1070882815],31244925⟩ (tip ⟨130717,12,[1045735],329⟩) (tip ⟨130783,12,[4185055],0⟩)))) (by decide +kernel)

private def tab35 : GoodTree := GoodTree.join ⟨110281,17,[3528991,14115967,225855484,3613687804],235⟩ tab36 tab37 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab38 : GoodTree := GoodTree.mk (.n ⟨137413,21,[1125687294],2895⟩ (.n ⟨131977,18,[1055814],0⟩ (.n ⟨131377,18,[16816254],10272999⟩ (tip ⟨131119,3,[1048950],0⟩) (.n ⟨131443,7,[4206174],0⟩ .x (leaf 131737 4 0))) (branch 134137 4 0 (.n ⟨132667,13,[1061335],715⟩ (branch 132247 14 16565465 .x (tip ⟨132373,4,[4235935],0⟩)) (branch 133627 8 0 (leaf 133471 2 0) .x)) (branch 134329 11 56049901 .x (branch 136747 4 0 (leaf 134861 2 577) (leaf 137299 4 3))))) (branch 137551 17 22136413 (tip ⟨137539,4,[4401244],0⟩) (leaf 138049 4 0))) (by decide +kernel)

private def tab34 : GoodTree := GoodTree.join ⟨131071,31,[16777087,268433407,274875809791,4398012956670],1323345389⟩ tab35 tab38 (by decide +kernel)

private def tab24 : GoodTree := GoodTree.join ⟨101443,11,[51938815],9781613⟩ tab25 tab34 (by decide +kernel)

private def tab14 : GoodTree := GoodTree.join ⟨40063,25,[20512254],229⟩ tab15 tab24 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab43 : GoodTree := GoodTree.mk (.n ⟨154051,21,[1232404,20191772670],3856219⟩ (branch 146407 26 8149601 (.n ⟨144847,23,[296646655,4746346495],56148311⟩ (.n ⟨141713,13,[2267407,9069628,2321825791],0⟩ (.n ⟨139247,6,[2227951],1897⟩ (leaf 138619 9 129666498795) (branch 141577 14 373 (leaf 139507 3 0) .x)) (branch 143891 12 0 (branch 141943 6 229 (tip ⟨141859,4,[4539484],0⟩) .x) .x)) (tip ⟨145013,24,[9280828],779808785251⟩)) (branch 150727 26 16648659995389412327 (branch 149503 18 1735 .x (.n ⟨149761,11,[1198084,76677631,1226842111],731⟩ (branch 149587 8 0 .x (tip ⟨149641,1,[1197124],0⟩)) (.n ⟨150613,9,[77113854],0⟩ (tip ⟨149791,9,[76692988],231⟩) .x))) (.n ⟨152683,17,[4885854,20012466174],2243⟩ (.n ⟨151489,13,[1211908,4847644,4963991548],27359⟩ .x (leaf 152431 9 0)) (.n ⟨153263,8,[9808830,39235327,156941308],0⟩ (tip ⟨153229,2,[1225830],0⟩) .x)))) (.n ⟨155383,26,[20366360575],0⟩ (.n ⟨154591,31,[4946908],3219575547173061345623⟩ (leaf 154129 17 8030605906635195335257) (branch 154999 15 5036474967605743 (tip ⟨154741,10,[1237927],9849301⟩) .x)) (.n ⟨155573,19,[2548908030,40782528508],25149547547931099377⟩ (.n ⟨155567,9,[159300604],733⟩ (leaf 155441 3 0) .x) .x))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab45 : GoodTree := GoodTree.mk (.n ⟨169291,4,[1354327],0⟩ (.n ⟨164237,10,[10511164,672714751],5588067⟩ (branch 162433 7 0 (.n ⟨160189,5,[1281508],341⟩ (.n ⟨160099,8,[5123167,81970684],0⟩ (.n ⟨155713,14,[1275600894],3⟩ .x (.n ⟨156439,5,[20024191],0⟩ .x (leaf 156587 1 0))) (.n ⟨160183,28,[5125855,20995506174],77023175⟩ (leaf 160177 3 0) .x)) (tip ⟨161671,18,[1293367,5173470,82775550,5297635327],5390707⟩)) (.n ⟨163145,21,[10691870719,42767482879],483⟩ .x (branch 163819 15 1619 .x (leaf 164137 4 0)))) (.n ⟨167863,21,[85945855],10155574735⟩ (branch 164497 17 43368931 .x (.n ⟨165421,10,[5293468],1003⟩ .x (leaf 166951 3 0))) .x)) (.n ⟨171001,12,[21888124,350210047],3⟩ (.n ⟨169333,10,[5418655],0⟩ (leaf 169297 17 34751587) (.n ⟨170581,17,[5589598204,89433571327],102834979047⟩ (tip ⟨170179,10,[5445724],0⟩) (leaf 170593 9 0))) (.n ⟨172007,2,[2752111],0⟩ (.n ⟨171413,15,[11233722364],407819830853⟩ (.n ⟨171319,14,[21928828,1403445244],0⟩ (tip ⟨171271,12,[87690750],1619⟩) .x) (.n ⟨171677,19,[703188990],73859⟩ (leaf 171515 4 597) .x)) (.n ⟨176557,14,[361588734],591⟩ (.n ⟨174967,8,[1399734],0⟩ (branch 173869 3 449 (tip ⟨172441,5,[22072447],737⟩) .x) (.n ⟨175741,5,[5623710],365⟩ (tip ⟨175369,4,[1402948],0⟩) .x)) (.n ⟨176641,13,[22610047,5788172284],3330098352276305⟩ .x (branch 176945 5 3153 .x (leaf 178579 1 0))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab46 : GoodTree := GoodTree.mk (branch 190387 28 622459 (.n ⟨186061,15,[1488484,23815804,95263231,1524211708],0⟩ (branch 182039 13 505439981 (branch 181651 1 0 (leaf 181271 3 0) .x) (tip ⟨182443,5,[5838175],3⟩)) (tip ⟨186103,22,[390286278654],241⟩)) (.n ⟨190783,24,[6105055],16046412679909⟩ .x (.n ⟨201409,19,[1611268,6599770108],99593307123⟩ (.n ⟨200953,16,[1646206974],5719249⟩ .x (tip ⟨201361,10,[6443551,25774204],0⟩)) .x))) (by decide +kernel)

private def tab44 : GoodTree := GoodTree.join ⟨180191,23,[2883054,11808997374],2139⟩ tab45 tab46 (by decide +kernel)

private def tab42 : GoodTree := GoodTree.join ⟨155629,23,[19920510,318728191],6838127486979369376299827937⟩ tab43 tab44 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab48 : GoodTree := GoodTree.mk (branch 210943 27 349 (.n ⟨207119,10,[13255614],0⟩ (branch 202591 19 48019202097749 .x (.n ⟨202891,5,[1623124,25970047],0⟩ (leaf 202597 3 1253) (.n ⟨203611,6,[1628887],0⟩ .x (tip ⟨206281,9,[1650247],5292397⟩)))) (.n ⟨207217,7,[1657735],0⟩ .x (branch 207733 1 0 (leaf 207517 9 373) (leaf 209281 1 0)))) (.n ⟨212953,21,[109031934],14042109⟩ (tip ⟨211201,23,[6758428,27033724,27682537471],12345380198007267⟩) (.n ⟨215989,24,[6911644,27646590],92089402075⟩ (tip ⟨213653,17,[3500490750,14001963007,56007852030],241⟩) (branch 219859 22 38816605553355 (tip ⟨218311,1,[1746487],0⟩) .x)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab49 : GoodTree := GoodTree.mk (.n ⟨250477,24,[2003815],374592979179⟩ (.n ⟨247777,27,[31715455,33256065990655],14820902029525271125⟩ (.n ⟨222841,11,[28523647,114094590],569355452647⟩ (.n ⟨220729,24,[7063327,452052991,7232847868],5817667⟩ (branch 220117 5 449 .x (tip ⟨220253,5,[14096190],0⟩)) (.n ⟨221167,5,[1769335],0⟩ (leaf 221107 3 237) (.n ⟨221233,11,[7079454,113271294],0⟩ .x (leaf 222181 2 879)))) (.n ⟨223303,23,[29268770815,468300333054],0⟩ (tip ⟨223033,14,[1827086334],0⟩) (branch 227599 6 371 (.n ⟨223981,5,[1791847,7167391],0⟩ .x (.n ⟨224047,9,[1792375],0⟩ .x (.n ⟨225863,3,[3613804],0⟩ .x (tip ⟨226537,3,[1812294],0⟩)))) (.n ⟨244777,10,[1958214],0⟩ (tip ⟨240607,11,[30797692],0⟩) (branch 246247 10 43435211 .x (tip ⟨246271,9,[31522684],0⟩)))))) (.n ⟨249727,30,[511440895,8183054334],0⟩ (.n ⟨248539,11,[31812988],0⟩ (leaf 248209 5 359) .x) .x)) (.n ⟨253951,26,[2031607,32505724,130022911,133143461887,34084726243327],133891400968193227⟩ (branch 253921 20 6629579278953 (.n ⟨252499,14,[129279484,517117950],0⟩ (branch 250951 10 0 .x (leaf 251113 5 0)) .x) .x) (.n ⟨261031,24,[2088247,2138365948,8553463807,136855420927,8758746939388],16937479323879⟩ (branch 260731 17 0 (.n ⟨257809,18,[2111971327],25581506209181189117⟩ .x (branch 258421 4 1525 .x (leaf 260221 2 1357))) (branch 260857 12 0 (tip ⟨260779,5,[2086228,33379708],0⟩) .x)) (leaf 261433 14 41183)))) (by decide +kernel)

private def tab47 : GoodTree := GoodTree.join ⟨219871,21,[112573950,7204732924,461102907390],507⟩ tab48 tab49 (by decide +kernel)

private def tab41 : GoodTree := GoodTree.join ⟨202579,16,[1620630,6482527,1659527167],0⟩ tab42 tab47 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab52 : GoodTree := GoodTree.mk (.n ⟨272287,32,[142756806655],397836071758795036738019⟩ (.n ⟨269791,5,[34533244],751⟩ (.n ⟨263947,22,[33785214],577⟩ (.n ⟨262783,16,[134544894],60881⟩ .x (.n ⟨263371,7,[2106967,134845948],0⟩ .x (branch 263467 6 881 .x (tip ⟨263779,2,[2110228],0⟩)))) (.n ⟨264007,17,[2112055,540686335],0⟩ (leaf 263953 13 3451) (.n ⟨265789,14,[34020988],12307413⟩ (.n ⟨265319,9,[16980414,271686654],0⟩ (leaf 264911 4 0) (.n ⟨265471,19,[8495070],33328360831438965463⟩ (tip ⟨265333,15,[2173607935],3327⟩) .x)) (.n ⟨268561,21,[34375807,2252852953087],869⟩ (tip ⟨266929,2,[2135428],0⟩) (leaf 268717 3 0))))) (.n ⟨272161,24,[2229542908,142690746367],9453809⟩ (tip ⟨270169,16,[34581628],355⟩) (leaf 272233 5 229))) (.n ⟨274423,34,[8781535],449⟩ (.n ⟨272779,14,[34915710,2234605567],2599444955939453⟩ (tip ⟨272749,5,[2181988],0⟩) .x) .x)) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab54 : GoodTree := GoodTree.mk (.n ⟨299491,15,[2395927,9583711],715⟩ (.n ⟨290047,14,[2320374,594016255],3799⟩ (.n ⟨283111,16,[36238207,2319245310],4359619713220937⟩ (.n ⟨278563,20,[142624254],731989067⟩ (.n ⟨278477,10,[17822527],373⟩ (leaf 278077 2 0) .x) (branch 278993 3 0 (leaf 278587 3 1271) (leaf 280643 1 0))) (.n ⟨287771,22,[4604335],9581186135⟩ (branch 283123 10 0 .x (tip ⟨283207,8,[2265654,36250495],0⟩)) .x)) (.n ⟨292351,19,[37420927,153276121087],8308195⟩ (.n ⟨290477,15,[18590524,4759175167,19036700670],349⟩ (leaf 290449 3 343) .x) (.n ⟨295609,14,[37837948,605407228],25315⟩ (.n ⟨294691,11,[9430111,37720444,2414108670],56510691⟩ (leaf 294601 8 0) .x) (.n ⟨296743,23,[151932415],1395⟩ (leaf 296077 5 341) .x)))) (.n ⟨307043,22,[78603007,5030592508,5151326732287],6113⟩ (.n ⟨302419,16,[2419351],91540669555⟩ (.n ⟨300823,15,[9626334],331⟩ (.n ⟨299581,12,[613541887],3752915⟩ (leaf 299521 13 158160437985) (leaf 299623 12 0)) .x) (.n ⟨306403,19,[9804894,2510053374],231⟩ (.n ⟨305989,13,[2447908],7422193⟩ (.n ⟨302977,11,[2423814],42831⟩ (tip ⟨302707,1,[2421655],0⟩) (leaf 303067 2 0)) (tip ⟨306307,4,[2450455],0⟩)) (leaf 306449 2 0))) (.n ⟨308101,29,[39436927,10095853564,40383414270],2476024998931909425928911337480241381⟩ (leaf 307297 3 0) (tip ⟨308911,5,[39540604],0⟩)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab55 : GoodTree := GoodTree.mk (.n ⟨318007,22,[651278334],5773410633⟩ (.n ⟨311239,22,[2489908,637417471,40794718207],38648019537363⟩ (.n ⟨310981,8,[159222271],9684091⟩ (branch 310013 9 2121 (leaf 309481 12 1295008099) .x) (tip ⟨311117,9,[19911484],0⟩)) (.n ⟨317881,20,[40688764],7123⟩ (leaf 311893 1 0) .x)) (.n ⟨328723,22,[689382096894],0⟩ (.n ⟨324739,11,[10391644],0⟩ (branch 323593 11 17 (branch 323341 9 721 (branch 322873 10 0 (leaf 320377 4 355) .x) .x) (tip ⟨323677,10,[41430655],0⟩)) (branch 328387 2 0 (leaf 326285 1 0) .x)) (.n ⟨333121,10,[10659870,42639484],737⟩ (tip ⟨330811,1,[2646487],0⟩) (leaf 334037 3 2037)))) (by decide +kernel)

private def tab53 : GoodTree := GoodTree.join ⟨309245,18,[4947916,316666876,81066721278],5593⟩ tab54 tab55 (by decide +kernel)

private def tab51 : GoodTree := GoodTree.join ⟨275705,22,[282321919,18068602879,4625562337279],169927297647⟩ tab52 tab53 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab57 : GoodTree := GoodTree.mk (.n ⟨352213,28,[180333054,11818307158015],241⟩ (.n ⟨341911,14,[2735287,10941151,700233727,2800934911],2021⟩ (.n ⟨336451,23,[2691607,2756206591,44099305468],21376948233552505⟩ (leaf 335743 25 25191) (.n ⟨336541,12,[172308991],0⟩ .x (.n ⟨341119,11,[2728951,174652924,698611710],0⟩ (branch 340355 2 489 (tip ⟨338539,2,[2708308],0⟩) (leaf 340391 3 0)) (tip ⟨341833,10,[10938654],0⟩)))) (.n ⟨347567,15,[355908607,1423634430],43840077251409⟩ (.n ⟨343541,8,[87946494],0⟩ (branch 342847 17 0 (tip ⟨342571,10,[2740567,10962271,43849084,175396348],0⟩) (branch 343423 11 29385 (leaf 342973 2 0) .x)) (.n ⟨344329,15,[2754631,45131890684],255⟩ .x (branch 345059 12 6981 (tip ⟨344413,6,[11021214],0⟩) (.n ⟨346597,9,[44364414],331⟩ (tip ⟨345337,2,[2762695],0⟩) .x)))) (.n ⟨349051,23,[178714111,2859425790],118247958898905138163⟩ (tip ⟨347719,8,[44508028],577⟩) (branch 349183 15 0 .x (.n ⟨349891,5,[44786047],1239⟩ .x (tip ⟨349933,11,[11197855,2866651135],0⟩)))))) (.n ⟨368701,23,[47193727,12371552632828],338379339633575531⟩ (.n ⟨365887,22,[46833535,749336574],26298221⟩ (branch 363869 2 0 (leaf 362533 4 0) (leaf 364837 3 0)) .x) (.n ⟨378587,15,[24229567,387673084],7728000418259⟩ (.n ⟨372121,19,[3048415228],18007535⟩ (.n ⟨369643,20,[189257215,3028115455],1395⟩ (leaf 369613 2 0) .x) (tip ⟨377333,20,[6037324],38853087317471⟩)) (.n ⟨381557,15,[6104910,25005719550],20433779⟩ (tip ⟨378967,10,[48507774],5⟩) (tip ⟨381943,16,[195554815],341⟩))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab59 : GoodTree := GoodTree.mk (branch 414227 11 7651669 (.n ⟨406003,22,[12992095],358628154995984511⟩ (.n ⟨402817,14,[3222535],32620773⟩ (tip ⟨401287,19,[3210295],1012285895⟩) (.n ⟨405157,24,[3398703251454],960350663⟩ (leaf 405133 5 0) (.n ⟨405511,10,[207621631],1605⟩ .x (tip ⟨405781,4,[3246245],255⟩)))) (.n ⟨408673,14,[209240574],7383⟩ (branch 408601 15 45371229 (.n ⟨407297,16,[104268028,6673154044],32686309⟩ (leaf 407221 6 1099) .x) .x) (.n ⟨413633,15,[6618127,26472508,423560190,27107852287],0⟩ (.n ⟨408703,14,[3348094974],0⟩ .x (branch 412561 11 1879 (tip ⟨411811,1,[3294484],0⟩) (leaf 412567 4 231))) .x))) (.n ⟨424561,18,[13585951,222592237564],359⟩ (branch 414373 13 8147 .x (branch 418303 20 480699013 (branch 414433 8 1233 .x (leaf 415423 6 0)) (branch 418777 9 0 (branch 418333 1 0 .x (leaf 418519 1 467)) (leaf 424177 1 0)))) (branch 428023 27 57885043 (branch 424981 2 7 (leaf 424687 17 507) (branch 425083 16 0 (tip ⟨424987,2,[3399894],0⟩) (.n ⟨427327,16,[14002651135],80823797⟩ .x (leaf 427759 1 0)))) (branch 429013 14 235 .x (.n ⟨431171,2,[6898734],0⟩ (leaf 430559 1 0) .x))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab60 : GoodTree := GoodTree.mk (branch 434773 25 765445349 (branch 434737 18 27261 (tip ⟨434423,19,[6950767,111212287,444849150],455034485⟩) .x) (branch 445939 16 0 (.n ⟨441127,27,[3529014],28789⟩ (branch 440239 14 51954797 (tip ⟨436837,13,[894642174],96639⟩) .x) (.n ⟨445681,10,[14261791,228188670],0⟩ (branch 445243 9 0 (.n ⟨444319,7,[3554548],179847⟩ (leaf 442333 4 743) .x) .x) .x)) (.n ⟨447887,16,[114659070,1834545150,7338180604,29352722428],577⟩ (leaf 447421 13 235) (branch 450103 15 3286661 (tip ⟨448093,7,[14338974],0⟩) (leaf 450673 1 0))))) (by decide +kernel)

private def tab58 : GoodTree := GoodTree.join ⟨431419,12,[],130007281⟩ tab59 tab60 (by decide +kernel)

private def tab56 : GoodTree := GoodTree.join ⟨400801,30,[13133447167,52533788670],1568210406143699⟩ tab57 tab58 (by decide +kernel)

private def tab50 : GoodTree := GoodTree.join ⟨335683,20,[171869695,43998642174],2665⟩ tab51 tab56 (by decide +kernel)

private def tab40 : GoodTree := GoodTree.join ⟨262111,37,[2096887,2198746431487,2251516345843710],3222732882204367239303371157689188893001⟩ tab41 tab50 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab62 : GoodTree := GoodTree.mk (.n ⟨524221,30,[1099371118591,281439006359551],7512750541671⟩ (.n ⟨499711,21,[255852028],16119939907788784616061⟩ (.n ⟨499423,22,[255704575],0⟩ (branch 460357 4 0 (.n ⟨450943,14,[14430174],365⟩ .x (.n ⟨452449,9,[57913471],3291⟩ (tip ⟨452317,2,[3618534],0⟩) (tip ⟨455131,9,[58256764,233027068,932108287],0⟩))) (.n ⟨489541,14,[15665311,62661247],1097⟩ (tip ⟨481351,16,[3943227390,15772909564],469254509⟩) (branch 496357 2 0 (leaf 489553 8 2245) (leaf 497059 3 229)))) (tip ⟨499651,19,[16372563964,261961023484],22296050085629823762805⟩)) (.n ⟨507901,24,[1065145597948],78319⟩ (branch 501733 21 62243145 (.n ⟨500953,19,[16030494,256487935],589⟩ (tip ⟨500167,10,[4001334],0⟩) (branch 501097 2 0 .x (leaf 501301 1 0))) (.n ⟨503809,11,[64487548],7661959104217⟩ .x (tip ⟨507811,15,[64999807],132040043⟩))) (.n ⟨520819,10,[66664830],751⟩ (.n ⟨517369,15,[16555807,264892927,67812589564],0⟩ (leaf 516763 12 15944413) (.n ⟨517471,16,[4139767,16559068],52770662597⟩ .x (branch 519943 26 59781 (branch 519049 2 0 .x (leaf 519313 2 0)) .x))) (branch 522061 22 6059031376454749 (tip ⟨521557,4,[4172454],0⟩) (.n ⟨522605,17,[33446718,34249441276],61484287605⟩ .x (leaf 522931 2 1247)))))) .x) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab66 : GoodTree := GoodTree.mk (.n ⟨548797,20,[1123936254],383⟩ (branch 528013 15 44787 (.n ⟨526639,14,[67409788],5968277701969645⟩ .x (branch 526741 6 857 .x (branch 527431 2 0 .x (leaf 527491 2 0)))) (.n ⟨528991,12,[4231924,4333494268],0⟩ (tip ⟨528721,14,[16919068],24703⟩) (.n ⟨531511,7,[68033407],0⟩ (.n ⟨530927,3,[8494828],0⟩ (leaf 529369 6 0) (leaf 531109 2 0)) (branch 537149 13 91841 .x (branch 543979 2 3 .x (leaf 545497 4 349)))))) (.n ⟨549529,20,[4396231,70339708,4501741567,288111460348],0⟩ .x (branch 557113 9 0 (branch 550471 4 0 (leaf 550393 8 0) (leaf 551405 12 0)) (branch 558211 2 0 (tip ⟨557117,6,[35655484],0⟩) (.n ⟨561937,5,[4495495],721⟩ (leaf 558259 2 1867) .x))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab67 : GoodTree := GoodTree.mk (.n ⟨566911,22,[1161033727],2243⟩ (.n ⟨566869,15,[18139807,1160947711],589⟩ (.n ⟨566809,23,[18137887,72551550,18573197310,297171156990],6854398100489958834661⟩ (.n ⟨566431,9,[4531444],0⟩ (tip ⟨566413,11,[290003454],1011⟩) .x) (tip ⟨566851,9,[18139231],63067⟩)) .x) (.n ⟨585727,18,[19193102335],0⟩ (.n ⟨572311,19,[4578484,73255804,1172092927,75013947390],310354272454195605213⟩ (.n ⟨567943,16,[18174175],1271⟩ (tip ⟨567083,9,[36293310],231⟩) .x) (.n ⟨580093,20,[1216543195135],18761687⟩ (branch 575531 14 467 .x (leaf 580009 1 603)) .x)) (.n ⟨602983,13,[308727295],29393⟩ (.n ⟨599017,14,[4792134,76674174],0⟩ (branch 597943 12 0 (.n ⟨590731,6,[4725847],0⟩ (tip ⟨589321,1,[4714567],0⟩) (leaf 593389 1 0)) (tip ⟨598981,12,[19167391],9847025⟩)) (tip ⟨601537,16,[19711164414],0⟩)) (.n ⟨605953,10,[310247934],0⟩ (leaf 604837 23 0) (.n ⟨611911,11,[78324604,5012774908],329⟩ (leaf 606097 8 0) (tip ⟨611977,6,[4895814],0⟩)))))) (by decide +kernel)

private def tab65 : GoodTree := GoodTree.join ⟨562483,16,[17999454],337430792263⟩ tab66 tab67 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab69 : GoodTree := GoodTree.mk (branch 637921 16 500194600081998147 (branch 622319 8 0 (.n ⟨616771,17,[78946684],887⟩ (.n ⟨612953,8,[9807244,39228990],0⟩ (branch 612821 2 0 .x (leaf 612887 1 0)) (branch 613117 1 1345 .x (leaf 613537 2 0))) (branch 618761 20 1605582076559951 (leaf 618109 6 0) .x)) (.n ⟨622819,12,[318883327],0⟩ (tip ⟨622477,19,[4979815],349⟩) (.n ⟨623263,15,[19944415],12403047⟩ (leaf 622873 3 0) (.n ⟨627103,9,[321076735],0⟩ (tip ⟨625981,1,[5007847],0⟩) .x)))) (.n ⟨647089,15,[5176708,20706847],1429386386025988445⟩ (tip ⟨638047,22,[81670014],5501⟩) (.n ⟨649351,16,[20779231],6117831⟩ (tip ⟨647287,15,[82852735,1325643774],0⟩) (tip ⟨650113,3,[20803614],0⟩)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab70 : GoodTree := GoodTree.mk (.n ⟨670069,16,[5489205247],30655611⟩ (.n ⟨657703,22,[21046494,5387902974],157427⟩ (branch 655355 19 123585143 (branch 652513 3 0 .x (leaf 653377 2 0)) .x) (.n ⟨666199,19,[21830008828,1397120565244],1123⟩ (branch 659053 4 0 .x (branch 661609 1 0 .x (leaf 661813 8 2369))) (tip ⟨668063,8,[171024124],6255⟩))) (.n ⟨682237,18,[87326334],1019810660675⟩ (.n ⟨672901,23,[5512404990,352793919487],34126619332215914737⟩ (branch 672211 18 22560999 (leaf 671101 3 0) .x) (branch 677437 15 0 .x (branch 679339 12 6078719 (tip ⟨678313,8,[21706014,347296254],0⟩) (branch 680653 3 0 (leaf 680339 1 0) .x)))) (branch 698093 16 14205259 (.n ⟨694397,10,[177765628],5981163⟩ (branch 688657 13 0 (.n ⟨683821,10,[21882271],0⟩ .x (branch 685897 1 1097 (tip ⟨685141,8,[350792188],383⟩) (leaf 687731 4 0))) (branch 689617 13 37274053 .x (.n ⟨690833,3,[11053327],0⟩ (leaf 689909 2 0) (leaf 692813 3 0)))) (branch 695533 10 686835045 (leaf 695353 7 0) (tip ⟨695539,8,[356115964],1015⟩))) (tip ⟨698357,9,[44694847],0⟩)))) (by decide +kernel)

private def tab68 : GoodTree := GoodTree.join ⟨651757,24,[83424895,341708374015],0⟩ tab69 tab70 (by decide +kernel)

private def tab64 : GoodTree := GoodTree.join ⟨612013,8,[19584414],0⟩ tab65 tab68 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab72 : GoodTree := GoodTree.mk (.n ⟨704383,21,[5770305535],0⟩ (.n ⟨699007,27,[89472894],5423469⟩ .x (.n ⟨699679,17,[5597428,89558908],3569⟩ .x (tip ⟨699739,9,[5597908],7422323⟩))) (.n ⟨805633,9,[412484094],0⟩ (.n ⟨730763,15,[11692204,187075327,47891283967],1043579879⟩ (.n ⟨720763,22,[1511549566974],0⟩ (branch 707713 11 0 (leaf 706957 2 857) (leaf 710833 2 0)) (.n ⟨730367,8,[46743484],0⟩ (tip ⟨730031,2,[11680495],0⟩) .x)) (branch 802573 19 2037 (branch 761717 16 3949301 (branch 748781 5 114051 (leaf 734011 2 0) .x) (tip ⟨797941,9,[1634183164],365⟩)) (.n ⟨804163,14,[25733214],0⟩ (leaf 804037 5 3569) (leaf 805561 15 1848198810673529563)))) (.n ⟨837511,10,[26800348],42731⟩ (.n ⟨810991,14,[103806847],1562232392860369⟩ (.n ⟨810367,21,[6482934,103726975,26554105854,6797851099134],0⟩ (.n ⟨810343,14,[414895614],0⟩ (leaf 805687 14 2033) .x) (leaf 810919 14 0)) (.n ⟨817099,12,[1673418748],591⟩ (branch 815593 3 0 .x (leaf 816481 1 0)) (branch 825019 9 2275 (.n ⟨822833,9,[13165324],633⟩ (leaf 820999 2 0) .x) (.n ⟨830953,9,[26590494],0⟩ (.n ⟨829103,6,[212250367],0⟩ (leaf 829063 7 0) .x) .x)))) (.n ⟨843673,21,[26997534],4045⟩ .x (.n ⟨847979,19,[868330494,13893287935],371⟩ .x (leaf 849913 1 0)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab73 : GoodTree := GoodTree.mk (.n ⟨994099,9,[7952791],0⟩ (.n ⟨882253,22,[7227416575],1147⟩ (.n ⟨863971,26,[6911767,7077650430,28310601727],16729823⟩ (.n ⟨862711,14,[110427007,441708030],453⟩ (.n ⟨861031,20,[1763391487],2306818893⟩ (leaf 857377 7 497076673) .x) (tip ⟨863161,12,[7071014908],3758031⟩)) (branch 876427 13 685064427 (.n ⟨872617,14,[111694974],355⟩ (leaf 865303 5 583) .x) (branch 880597 14 414861047 (.n ⟨879583,19,[1844619247615],35329701213193191⟩ .x (tip ⟨879607,12,[7036855],0⟩)) (tip ⟨882247,20,[28909469695],25811⟩)))) (.n ⟨900211,9,[28806748],241⟩ (branch 884923 14 961 (.n ⟨883327,18,[1809053694],433084901⟩ (leaf 883261 5 241) (tip ⟨884809,9,[28313887],0⟩)) (.n ⟨893191,14,[7145524,28582110,457313791,7317020668,29268082687],869⟩ (branch 891487 19 1643 (tip ⟨888637,7,[113745534],969⟩) .x) (.n ⟨900007,14,[1843214334,29491429375],497⟩ (.n ⟨896191,4,[7169527],0⟩ (tip ⟨894601,1,[7156807],0⟩) .x) .x))) (branch 905143 20 371 (.n ⟨904343,15,[57877951,59267022847],338345258685329909⟩ (.n ⟨901861,12,[28859548,461752830],0⟩ .x (tip ⟨903397,7,[115634814],467⟩)) (.n ⟨904663,13,[28949215],0⟩ (tip ⟨904541,7,[14472654],0⟩) .x)) (.n ⟨979507,12,[125376894],0⟩ (.n ⟨962329,5,[30794527],881⟩ (branch 920587 5 5861 (tip ⟨905953,3,[28990495],0⟩) (leaf 921853 1 0)) (tip ⟨962431,18,[7699447],637⟩)) (leaf 992653 3 0))))) (.n ⟨1015423,27,[32493534],16206774150701892185⟩ (.n ⟨1007491,19,[515835391],130200846679⟩ (.n ⟨999241,20,[127902847,2046445567],93791⟩ .x (.n ⟨1006729,9,[8053830,515445247,2061780988],0⟩ (.n ⟨1001983,6,[32063455],0⟩ (tip ⟨1000333,6,[32010654],0⟩) (branch 1002499 1 0 .x (leaf 1002571 1 0))) .x)) .x) (.n ⟨1034941,18,[529889788,2119559167],1210364739⟩ (tip ⟨1033399,8,[8267188,529100287],467⟩) .x))) (by decide +kernel)

private def tab71 : GoodTree := GoodTree.join ⟨851863,20,[6978461695],1455714481915769⟩ tab72 tab73 (by decide +kernel)

private def tab63 : GoodTree := GoodTree.join ⟨698881,37,[5591044,5725233148,1500835519397887,96053473241464830],824953693949150720303548489⟩ tab64 tab71 (by decide +kernel)

private def tab61 : GoodTree := GoodTree.join ⟨524287,36,[4194294,67108734,1125897759358974],90977⟩ tab62 tab63 (by decide +kernel)

private def tab39 : GoodTree := GoodTree.join ⟨450931,11,[3607447,14429791],5423593⟩ tab40 tab61 (by decide +kernel)

private def tab13 : GoodTree := GoodTree.join ⟨138493,23,[],7556810131305⟩ tab14 tab39 (by decide +kernel)

private def tab1 : GoodTree := GoodTree.join ⟨8509,27,[272284,1089148],479419689095⟩ tab2 tab13 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab79 : GoodTree := GoodTree.mk (.n ⟨1048447,32,[8387574,34355511294,549688180735],54680306005⟩ (branch 1041457 15 631 (leaf 1041433 16 0) (.n ⟨1043419,19,[33389404,34190753790,547052060668],469509357799⟩ .x (branch 1044061 4 0 (tip ⟨1043641,9,[133586044],0⟩) (branch 1046263 21 0 (tip ⟨1045669,2,[8365351],0⟩) .x)))) .x) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab82 : GoodTree := GoodTree.mk (branch 1099057 20 1991 (.n ⟨1090609,14,[8724871,34899487,2233567231],0⟩ (.n ⟨1066927,14,[136566654],0⟩ (branch 1063393 10 507 (.n ⟨1057981,11,[8463847,135421567],2503⟩ .x (leaf 1058509 1 0)) .x) (.n ⟨1075297,19,[2202208254,563765313535],26919141⟩ (branch 1069003 5 0 (tip ⟨1067651,2,[17082415],0⟩) .x) .x)) (.n ⟨1097527,17,[140483455],81145⟩ .x (leaf 1098289 2 601))) (.n ⟨1124923,19,[35997534],4460882669⟩ (.n ⟨1114111,17,[8912887,35651551],323⟩ (branch 1102699 5 97829101 (leaf 1100707 2 0) (leaf 1114021 3 0)) (branch 1114243 8 0 (tip ⟨1114223,11,[17827567,4563857407],1381⟩) (.n ⟨1116361,11,[571576828],784640723815⟩ (.n ⟨1115873,6,[71415868,285663487],0⟩ .x (leaf 1115959 1 0)) (.n ⟨1116533,13,[17864527,71458111],498909421⟩ .x (leaf 1122803 4 0))))) (.n ⟨1132447,16,[144953215],235⟩ .x (.n ⟨1132861,7,[9062884],4175⟩ .x (leaf 1133561 2 0))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab83 : GoodTree := GoodTree.mk (.n ⟨1184803,15,[155294498814],2769⟩ (.n ⟨1169023,20,[37408734,598539774],3581⟩ (branch 1149731 4 0 (leaf 1144621 15 7512725340881) (branch 1159891 9 96384205141 (tip ⟨1151083,14,[589354495],0⟩) (branch 1162303 20 7455261869379 (tip ⟨1162177,1,[9297415],0⟩) .x))) (.n ⟨1170751,22,[38363168767,613810700287],653399⟩ .x (.n ⟨1171313,12,[74964028,19190792191],999⟩ .x (tip ⟨1184257,12,[2425358334],0⟩)))) (.n ⟨1205797,18,[9646374],5423427⟩ (.n ⟨1197937,16,[9583494,2453374974],0⟩ (.n ⟨1195813,10,[612256254],1117⟩ .x (leaf 1196677 1 453)) (.n ⟨1202083,14,[615466495],24703⟩ (branch 1200259 4 0 (leaf 1198033 6 0) .x) .x)) (.n ⟨1221463,21,[39086814,625389054],49027⟩ (.n ⟨1216787,10,[19468590,77874367],331⟩ (.n ⟨1211911,16,[9695287],5723⟩ (leaf 1211869 3 0) (tip ⟨1215653,12,[77801788,311207167,1244828671,19917258751],0⟩)) .x) (leaf 1223653 11 229)))) (by decide +kernel)

private def tab81 : GoodTree := GoodTree.join ⟨1135501,20,[9084004,36336028,581376510,37208096764],108336776528103⟩ tab82 tab83 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab84 : GoodTree := GoodTree.mk (.n ⟨1284097,18,[2629830655,673236647935],63623054157⟩ (branch 1236979 24 110096833845149927 (.n ⟨1236061,13,[9888487,632863228],3059⟩ (.n ⟨1231081,16,[39394591,630313468,161360248830],28009⟩ (branch 1226947 9 0 (branch 1225631 3 0 .x (branch 1226167 6 0 .x (leaf 1226357 1 0))) (leaf 1231057 5 0)) (tip ⟨1232953,15,[631271935,10100350975],0⟩)) (.n ⟨1236727,22,[9893814],4181371⟩ (.n ⟨1236091,1,[9888724],0⟩ .x (tip ⟨1236187,1,[9889495],0⟩)) (.n ⟨1236853,10,[633268735],323⟩ (leaf 1236841 6 49525) .x))) (.n ⟨1245259,16,[159393151],751⟩ (.n ⟨1244953,23,[637415934],64704662481⟩ (.n ⟨1244573,20,[19913164,1274442750,5220117512188],44023⟩ (.n ⟨1237511,12,[316802814],0⟩ .x (.n ⟨1243913,5,[19902604,79610431],0⟩ (branch 1239979 7 3575 (leaf 1237657 1 2149) .x) .x)) .x) .x) (.n ⟨1262227,14,[10097814],371⟩ (.n ⟨1261543,13,[40369374,10334560255],0⟩ (branch 1246591 11 10373991 (tip ⟨1245481,6,[159421567],0⟩) .x) .x) (branch 1281493 10 2121 (.n ⟨1281463,18,[656109055],0⟩ (.n ⟨1281341,4,[20501454],0⟩ (tip ⟨1280791,7,[163941244],0⟩) .x) .x) .x)))) (.n ⟨1294177,19,[10353414,165654654,2650474495],423779⟩ (.n ⟨1293367,13,[42381049854],1257⟩ (.n ⟨1284223,19,[2693210832895],5⟩ .x (branch 1285987 13 99667321 .x (leaf 1293349 5 355))) (leaf 1294099 16 633)) (.n ⟨1310719,33,[41943004,10737410044],257970229459⟩ (.n ⟨1310555,15,[83875516],467⟩ (.n ⟨1305155,11,[83529919,1336478716,5345914876],0⟩ (leaf 1304959 1 231) .x) .x) (branch 1318531 12 93737896169 (.n ⟨1315693,10,[673634814],0⟩ .x (leaf 1315711 7 446022389)) (branch 1323179 8 0 .x (tip ⟨1323367,6,[10586935],0⟩)))))) (by decide +kernel)

private def tab80 : GoodTree := GoodTree.join ⟨1223947,14,[],229⟩ tab81 tab84 (by decide +kernel)

private def tab78 : GoodTree := GoodTree.join ⟨1048573,31,[8589910015,35184271425534],0⟩ tab79 tab80 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab87 : GoodTree := GoodTree.mk (.n ⟨1441781,19,[1511816953854],15877483⟩ (.n ⟨1397761,26,[11182084,178913404,45801832447,732829319167],4211⟩ (branch 1367003 1 0 (.n ⟨1354351,12,[10834807],0⟩ (.n ⟨1354123,19,[693310974],3168911331⟩ .x (tip ⟨1354201,2,[10833607],0⟩)) (.n ⟨1358671,12,[43477471,695639550,2782558207],6629⟩ (tip ⟨1354663,11,[43349214],0⟩) (.n ⟨1361435,11,[1394109436],0⟩ (.n ⟨1361431,7,[10891444],359⟩ (leaf 1361233 1 0) .x) .x))) (branch 1396207 23 235 (branch 1380217 3 0 (branch 1374329 9 483410269 (branch 1372093 3 359 (leaf 1367647 5 637) (tip ⟨1372115,2,[21953838],0⟩)) (leaf 1379083 8 0)) (.n ⟨1384427,14,[88603324,5670612988],0⟩ (leaf 1381523 1 0) (branch 1390663 1 0 (leaf 1385647 5 0) .x))) (tip ⟨1396373,17,[357471484,91512700924],92115258587⟩))) (branch 1399723 11 2275 (.n ⟨1399357,18,[11194855],0⟩ (leaf 1399177 10 0) (leaf 1399477 13 255)) (.n ⟨1403047,19,[11224374],7633⟩ .x (.n ⟨1419043,14,[45409375],0⟩ (.n ⟨1405861,10,[2879203327],5818075⟩ .x (leaf 1415555 2 231)) .x)))) (.n ⟨1491541,26,[11932324,195499261948],406137246714708989⟩ (branch 1475029 19 9891368480392415 (.n ⟨1451747,3,[23227950],0⟩ .x (branch 1469897 3 0 (branch 1455457 1 0 .x (leaf 1459337 1 0)) .x)) (.n ⟨1479931,7,[11839444,757724668],0⟩ .x (leaf 1491313 11 0))) (.n ⟨1508671,20,[12069367,48277468,49436131327],597⟩ (tip ⟨1491583,23,[47730654],16846449227⟩) .x))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab88 : GoodTree := GoodTree.mk (.n ⟨1674241,23,[13393927,53575711,3511137861631],5718501⟩ (.n ⟨1605673,10,[51381535,822104574],0⟩ (.n ⟨1526263,24,[12503146495,200050343934],331⟩ (.n ⟨1526227,19,[800182501374],373⟩ (.n ⟨1523423,10,[97499070],1499794671444853⟩ (leaf 1514221 1 0) .x) .x) (.n ⟨1605049,13,[51361567,821785084],24819⟩ (.n ⟨1595821,9,[3268241407],8035⟩ (.n ⟨1595779,9,[12766230,51064927,204259710],0⟩ (tip ⟨1531717,2,[12253735],0⟩) .x) .x) (tip ⟨1605151,29,[12841207,821837308,52597587964],5033599017206751⟩))) (.n ⟨1649023,20,[13508796414],14436431⟩ (.n ⟨1621951,14,[53148090364],0⟩ (.n ⟨1620631,28,[51860190,53104836604,3398709542911,54379352686588,217517410746367],43424850129875278059758436583⟩ (tip ⟨1610827,11,[206185855],0⟩) (tip ⟨1620733,24,[51863455,212432715774],5426027⟩)) (branch 1636141 13 90290351258394981875 (tip ⟨1628509,4,[13028068],0⟩) (.n ⟨1644533,12,[6736007164],0⟩ (leaf 1644367 5 0) (branch 1648033 4 343 (tip ⟨1645457,4,[105309244],0⟩) .x)))) (.n ⟨1657997,14,[106111804],589⟩ (branch 1657657 7 453 (.n ⟨1654339,4,[13234710],0⟩ (tip ⟨1650259,7,[844932604],1641⟩) (branch 1654531 11 371 .x (leaf 1656743 1 0))) .x) (leaf 1658623 18 0)))) (branch 1685503 33 229 (branch 1674271 26 62112487 .x (tip ⟨1674979,26,[214397311,878171389951,14050742239230],304242016889⟩)) .x)) (by decide +kernel)

private def tab86 : GoodTree := GoodTree.join ⟨1509331,12,[12074644],1753⟩ tab87 tab88 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab90 : GoodTree := GoodTree.mk (branch 1709213 18 2044748485 (.n ⟨1703923,22,[54525534,13958537214,223336595455],0⟩ (branch 1689607 24 3883515 .x (branch 1698751 19 0 (tip ⟨1694561,12,[6940921855],0⟩) (branch 1700501 18 359 (.n ⟨1699399,6,[54380764],627⟩ (leaf 1699321 6 0) .x) (leaf 1702693 1 0)))) .x) (branch 1758829 15 63086084575 (.n ⟨1722439,6,[13779510,55118047,220472191],0⟩ (.n ⟨1711919,19,[448769294335],0⟩ (tip ⟨1709293,12,[14002528254],1387⟩) (.n ⟨1715701,4,[13725607],0⟩ (leaf 1714711 1 3029) .x)) (.n ⟨1727911,13,[13823287],159813⟩ (branch 1722709 18 162691 .x (.n ⟨1722751,8,[13782007,55128030],0⟩ .x (leaf 1724531 5 0))) (.n ⟨1727941,19,[905938731004,3623754924031],37732583⟩ .x (.n ⟨1747477,14,[3578832895],1123⟩ (branch 1737691 6 0 .x (leaf 1747393 2 0)) (leaf 1752787 9 0))))) (branch 1769863 17 81107 (branch 1763689 8 26977 (.n ⟨1759861,14,[3604195327],1265964592066774397⟩ (.n ⟨1759231,17,[14073844,56295390,14411620350,57646481404],47436257⟩ (leaf 1759213 12 449) .x) (branch 1760959 25 91478117 .x (leaf 1762013 3 0))) (.n ⟨1765831,22,[14812864053244],129914465267302723⟩ .x (.n ⟨1769269,17,[905865724],2080647103231⟩ .x (leaf 1769491 9 26911071995771962095)))) (branch 1800409 4 2503 (.n ⟨1786369,13,[228655228],0⟩ (.n ⟨1778381,12,[7284248574],3885425⟩ .x (tip ⟨1783423,16,[14609801215],763⟩)) (.n ⟨1786381,21,[57164190],2001209155535079⟩ .x (tip ⟨1791529,13,[14332228,229315710],192655771520963⟩))) (.n ⟨1841629,3,[14733031],5441⟩ (.n ⟨1809467,13,[115805887,29646307324],0⟩ (tip ⟨1808563,7,[925984254],0⟩) (branch 1837777 3 0 .x (leaf 1840903 9 0))) (.n ⟨1843505,17,[29496078,117984319,120815943676],14206323⟩ .x (.n ⟨1924861,14,[246382207],110838119⟩ .x (tip ⟨1957969,1,[15663750],0⟩)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab91 : GoodTree := GoodTree.mk (.n ⟨2069731,21,[264925567,1059702270,4238809084,67820945407,1085135126524],1773⟩ (.n ⟨1994623,26,[1021246975,16339951614],241⟩ (branch 1983103 25 6481 (branch 1982089 18 29114599 (leaf 1981603 2 0) .x) (branch 1984879 11 485 .x (branch 1985359 2 1003 .x (leaf 1988197 5 26343)))) (.n ⟨2029567,23,[259784575],46315⟩ (branch 2009683 2 0 (.n ⟨2004005,17,[128256316,8208404479],1431832673771⟩ (.n ⟨2003677,10,[256470655],1011⟩ (tip ⟨2000671,8,[256085887],0⟩) .x) .x) (.n ⟨2019979,13,[16159830,64639327,258557311,1034229247],507⟩ (tip ⟨2013457,11,[4123559935],453⟩) (tip ⟨2023177,1,[16185414],0⟩))) (.n ⟨2031103,21,[64995294],637⟩ .x (branch 2066671 7 767 (branch 2053717 5 1387 .x (tip ⟨2059969,1,[16479748],0⟩)) (branch 2066719 5 0 .x (tip ⟨2066797,5,[16534375],3793⟩)))))) (.n ⟨2080387,32,[266289534,68170121214],64824656113⟩ (leaf 2069887 13 92497) (branch 2092477 17 3 (.n ⟨2080543,17,[1065238014,272700932094],0⟩ .x (branch 2086153 9 0 (leaf 2081287 4 0) .x)) (branch 2092483 7 0 .x (leaf 2092543 7 235))))) (by decide +kernel)

private def tab89 : GoodTree := GoodTree.join ⟨1979041,18,[],5392865⟩ tab90 tab91 (by decide +kernel)

private def tab85 : GoodTree := GoodTree.join ⟨1687243,23,[221150314495],279801889121583333⟩ tab86 tab89 (by decide +kernel)

private def tab77 : GoodTree := GoodTree.join ⟨1342933,20,[],1586807805⟩ tab78 tab85 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab96 : GoodTree := GoodTree.mk (.n ⟨2195383,25,[4604051849214],3742779483⟩ (.n ⟨2177821,18,[69690268],329⟩ (.n ⟨2156923,19,[1104344574],0⟩ (branch 2115907 13 2587804021 (branch 2101723 9 0 .x (tip ⟨2104411,2,[16835284],0⟩)) (branch 2123767 8 0 (branch 2116999 2 0 (tip ⟨2115961,8,[270843004],0⟩) (leaf 2123713 1 0)) (.n ⟨2146147,4,[17169174],0⟩ (branch 2138461 1 0 (leaf 2133583 1 0) .x) (branch 2148577 3 0 (tip ⟨2148217,1,[17185735],0⟩) .x)))) (.n ⟨2161249,12,[276639868],8110309⟩ (.n ⟨2158729,16,[17269830,1105269247],950035301⟩ (tip ⟨2158031,15,[34528495],7651557⟩) .x) (leaf 2161309 2 0))) (.n ⟨2178271,25,[17844396028],166781334949068841929654751⟩ .x (branch 2182219 8 343 (leaf 2181217 11 15943887) .x))) (.n ⟨2200861,13,[70427551,281710204,72117813244],93159⟩ .x (branch 2205635 16 5723 (branch 2201329 4 0 .x (tip ⟨2205127,2,[17641015],0⟩)) .x))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab97 : GoodTree := GoodTree.mk (.n ⟨2302129,7,[73668127],0⟩ (branch 2249803 18 93701983443 (.n ⟨2219761,20,[71032350],817955521227⟩ .x (.n ⟨2228221,12,[71303071],0⟩ (.n ⟨2228207,10,[570420990],90711⟩ (leaf 2224129 4 767) .x) (branch 2228501 8 0 (leaf 2228369 8 2021) (leaf 2231801 1 0)))) (.n ⟨2270959,9,[18167670,72670687,4650924031],0⟩ (branch 2265157 12 0 (leaf 2264953 12 1653) (branch 2267407 10 12307309 (.n ⟨2265721,10,[18125767,1160049148],741884253⟩ .x (leaf 2265727 5 0)) .x)) (.n ⟨2289247,13,[18313974],845⟩ (.n ⟨2271001,9,[18168007],371⟩ .x (leaf 2288287 11 4065)) .x))) (.n ⟨2323211,13,[9515872254],355⟩ (.n ⟨2320373,20,[37125967,148503871],28002555767472717⟩ (leaf 2320207 14 12009795) .x) (.n ⟨2395573,8,[76658334],0⟩ (branch 2371063 6 849 (.n ⟨2342483,15,[37479727,2398702590,38379241468,153516965887],0⟩ (leaf 2324227 6 674350283) (leaf 2357527 12 7123)) (.n ⟨2391283,8,[1224336895],237⟩ (.n ⟨2373247,12,[18985975],0⟩ (leaf 2371363 2 0) (leaf 2373901 3 20825445)) .x)) (branch 2406583 19 1487 (.n ⟨2395873,13,[19626991615],0⟩ (tip ⟨2395831,13,[306666364],16237171⟩) (.n ⟨2396089,7,[76674847,1226797564],0⟩ (tip ⟨2395927,13,[4906858495,78509735935],0⟩) .x)) (tip ⟨2411593,17,[316092317695],0⟩))))) (by decide +kernel)

private def tab95 : GoodTree := GoodTree.join ⟨2215903,21,[18152677374],436969⟩ tab96 tab97 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab98 : GoodTree := GoodTree.mk (.n ⟨2563783,11,[21002510335],5620207⟩ (.n ⟨2490031,32,[326373343230,20887893966847,21389203422052348],156508243799⟩ (.n ⟨2467249,11,[315807870,20211703804],1487⟩ (.n ⟨2446201,13,[19569607,78278428,5009819647],16728301⟩ (.n ⟨2443843,16,[78202974],3852495⟩ (branch 2418793 7 507 .x (branch 2424811 1 0 (.n ⟨2423821,17,[310249087,1240996348],7849281⟩ (leaf 2419339 4 3271) .x) (tip ⟨2433563,6,[622992127],2557⟩))) .x) (branch 2451251 3 0 (.n ⟨2451223,16,[1255026175],12173547⟩ (leaf 2446531 9 3951189) .x) (.n ⟨2456333,18,[628821247,2515284988,40244559870],7255⟩ (.n ⟨2452669,8,[19621350],867⟩ (tip ⟨2451811,9,[78457951,1255327231],359⟩) .x) .x))) (.n ⟨2473579,12,[20263559167],62018242285⟩ (branch 2473453 19 546807202123 (tip ⟨2472121,9,[1265725950],7165⟩) (tip ⟨2473531,11,[79152991,316611964],93259⟩)) (.n ⟨2475031,10,[79200988],879⟩ .x (branch 2475043 7 229 .x (branch 2480179 1 577 .x (leaf 2488919 5 2275)))))) (branch 2490349 19 2652248877944275 .x (.n ⟨2524453,13,[20680318974],0⟩ (leaf 2523019 8 1271) (branch 2552191 10 876459770229 (tip ⟨2542921,4,[20343367],0⟩) .x)))) (.n ⟨2588671,32,[331349887],3809⟩ (.n ⟨2588353,21,[82827294,21203787775],0⟩ (tip ⟨2571817,21,[84273299454],14912873937⟩) .x) (.n ⟨2626489,19,[21011910],29384698203583064254193058027⟩ (branch 2621119 13 6983 (.n ⟨2609851,11,[21379899388],4180979⟩ (.n ⟨2600833,13,[83226655],229⟩ (leaf 2597911 10 1995) (leaf 2607079 1 0)) (branch 2621105 10 0 (leaf 2610305 10 12402925) .x)) (tip ⟨2621435,16,[671087358],7899⟩)) (.n ⟨2659507,21,[340416894,5446670334],12010055⟩ (.n ⟨2646677,7,[42346828,169387327],0⟩ (.n ⟨2627791,11,[21526863868],745948487⟩ .x (leaf 2628047 1 0)) (branch 2646733 8 7848291 .x (tip ⟨2646943,3,[84702175],0⟩))) (.n ⟨2664841,12,[85274911,341099647],601⟩ .x (.n ⟨2664967,17,[5457852414],1755⟩ .x (leaf 2672311 1 751))))))) (by decide +kernel)

private def tab94 : GoodTree := GoodTree.join ⟨2411917,14,[],0⟩ tab95 tab98 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab101 : GoodTree := GoodTree.mk (branch 2793131 13 10371551 (branch 2740501 15 457000779 (branch 2740081 10 58573041 (branch 2717443 11 359 (branch 2708701 14 25935 (.n ⟨2692547,6,[689292028],0⟩ .x (leaf 2693821 3 0)) (leaf 2709937 11 9650753)) (branch 2723111 1 0 (.n ⟨2722861,7,[21782887,1394104828],0⟩ (leaf 2718943 3 0) (tip ⟨2722879,8,[21783031,348528510,1394114047],0⟩)) (branch 2733929 3 0 (branch 2729941 6 3787337 (tip ⟨2728909,4,[21831271],0⟩) (tip ⟨2729983,13,[87359455],64195⟩)) (branch 2735287 12 0 (leaf 2734663 5 0) .x)))) (tip ⟨2740273,15,[87688735],210271⟩)) (.n ⟨2755247,13,[44083951],1000326361⟩ (.n ⟨2743985,14,[2809840636,44957450239],15942221⟩ (branch 2740897 4 887 (leaf 2740567 11 0) .x) (.n ⟨2746997,7,[175807807],3067⟩ .x (leaf 2751289 1 0))) (branch 2777489 7 0 (branch 2758501 14 845 .x (tip ⟨2760461,4,[44167375],0⟩)) (tip ⟨2781733,4,[89015454],0⟩)))) (.n ⟨2795521,26,[22364167,357826684,1431306751,22900908028],1056167409⟩ (.n ⟨2793461,18,[2929156161535],751⟩ .x (leaf 2794699 12 672973521)) (.n ⟨2806051,12,[5746792444],27893⟩ (branch 2798713 14 1523958733 .x (leaf 2799463 12 0)) (branch 2806093 12 0 .x (.n ⟨2856619,9,[365647230,5850355710],359⟩ (leaf 2831077 1 0) .x))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab102 : GoodTree := GoodTree.mk (branch 2993771 8 229 (branch 2954401 13 471145824487 (.n ⟨2927053,16,[93665694],0⟩ (branch 2903417 14 2146489161 (.n ⟨2900221,9,[92807071],0⟩ (branch 2899877 3 0 (leaf 2898137 2 0) .x) .x) (.n ⟨2923051,14,[23384407],291397⟩ (.n ⟨2918509,1,[23348070],0⟩ (.n ⟨2912611,5,[23300887],2021⟩ (leaf 2903483 2 0) .x) (leaf 2920181 14 1117)) .x)) (branch 2954171 18 0 (leaf 2935591 5 0) .x)) (.n ⟨2977621,12,[23820967,95283868],60877⟩ (branch 2977123 18 0 (branch 2958787 2 449 (leaf 2956771 2 0) (tip ⟨2959861,8,[23678887],737⟩)) .x) (tip ⟨2983081,9,[381834367],127058263⟩))) (.n ⟨3210301,20,[102729631,410918527,1643674108,1683122290687],161893695725⟩ (.n ⟨3018653,9,[48298444,3091100670],0⟩ (.n ⟨3017341,18,[96554911,386219644],455⟩ (tip ⟨2995157,13,[3067040767],74924521⟩) .x) (.n ⟨3063247,5,[392095615],0⟩ (branch 3018661 16 229712775548560012559575 .x (leaf 3055243 2 0)) (.n ⟨3191581,15,[26145431550],2113556549⟩ (leaf 3191557 9 1033585763) .x))) (.n ⟨3221593,16,[103090975,26391289855,422260637695],0⟩ (branch 3216793 10 5619 .x (leaf 3221101 9 597)) (branch 3241471 17 8111339 (tip ⟨3241039,3,[103713244],0⟩) (branch 3241601 4 1133 .x (leaf 3244513 2 0)))))) (by decide +kernel)

private def tab100 : GoodTree := GoodTree.join ⟨2883221,23,[],991⟩ tab101 tab102 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab104 : GoodTree := GoodTree.mk (.n ⟨3405823,28,[114280456257534],4095603⟩ (.n ⟨3348481,19,[6857689084,1755568406527],162289⟩ (.n ⟨3313903,12,[1696718335],4464723957⟩ (.n ⟨3291331,19,[26330647,107850334207,1725605347324],3451437379⟩ (.n ⟨3248023,12,[1662987774],237⟩ .x (branch 3289087 6 0 (leaf 3251699 4 0) .x)) (.n ⟨3309053,7,[211779390],3449⟩ .x (leaf 3312913 1 0))) (tip ⟨3346177,12,[26769414,6852970494],0⟩)) (.n ⟨3389111,18,[867612414,222108778495,3553740455935],235⟩ (tip ⟨3360787,18,[1762020294654],1252030151⟩) (branch 3396487 12 235 .x (.n ⟨3398629,7,[27189028],744930953305⟩ .x (leaf 3399103 4 0))))) (branch 3423629 14 0 (leaf 3407443 12 0) (branch 3445471 19 401160263540655609168449 (.n ⟨3431311,12,[7027324924],29212901⟩ (tip ⟨3425071,2,[27400567],0⟩) (branch 3432043 15 30567 (tip ⟨3431389,8,[27451110,109804447,439217790],229⟩) (.n ⟨3432091,2,[27456724],0⟩ .x (leaf 3444877 8 0)))) (.n ⟨3445891,14,[1764296191],48709⟩ (leaf 3445501 8 0) (leaf 3449147 1 0))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab105 : GoodTree := GoodTree.mk (.n ⟨3563809,12,[456167548],0⟩ (.n ⟨3533209,13,[1809003004],0⟩ (.n ⟨3494405,14,[55910476],3866008250728689⟩ (.n ⟨3456511,23,[27652084,7078934527,453051809790],0⟩ (tip ⟨3455821,15,[1769380348],720781677⟩) (.n ⟨3490849,7,[27926791,111707167],0⟩ (leaf 3472393 1 0) .x)) (.n ⟨3528991,18,[112927708,462551908350],0⟩ (.n ⟨3518461,14,[28147687],3697692676447095⟩ (leaf 3505507 2 0) (branch 3519679 11 88856314363 .x (tip ⟨3522517,1,[28180135],0⟩))) .x)) (.n ⟨3544951,11,[113438428,29040238588],0⟩ (.n ⟨3538471,16,[28307767,115948617727],181862007081255243⟩ (leaf 3538093 5 0) (.n ⟨3539731,11,[28997476348],14242651⟩ .x (tip ⟨3539743,16,[113271774],5626363⟩))) (branch 3561121 12 1511 (leaf 3556751 4 0) .x))) (.n ⟨3615953,13,[57855244],22135019⟩ (.n ⟨3572761,15,[29268058110],1580189632649033⟩ (branch 3567499 12 1447496081165141 (.n ⟨3565447,17,[456377215],0⟩ .x (tip ⟨3567103,9,[1826356735],0⟩)) (leaf 3572593 11 331)) (branch 3607447 13 10436845 (.n ⟨3584767,18,[1879450320894],0⟩ (.n ⟨3583057,10,[28664455],0⟩ (leaf 3579241 1 0) (tip ⟨3584701,7,[1835366911],0⟩)) (leaf 3607423 8 329)) (tip ⟨3607543,21,[7565566017535],48022225⟩))) (branch 3647389 6 2269 (.n ⟨3617353,21,[1852084735,29633355775,474133692415],57888981221⟩ .x (branch 3620201 1 0 (leaf 3618163 7 0) .x)) (branch 3675013 12 1477 .x (.n ⟨3842917,7,[30743335],343⟩ (leaf 3683191 1 0) (leaf 3849229 4 2665)))))) (by decide +kernel)

private def tab103 : GoodTree := GoodTree.join ⟨3451309,13,[28273123324],4701⟩ tab104 tab105 (by decide +kernel)

private def tab99 : GoodTree := GoodTree.join ⟨3246451,24,[106379706367,27233204830207],18128708094213833087⟩ tab100 tab103 (by decide +kernel)

private def tab93 : GoodTree := GoodTree.join ⟨2679961,34,[],228803868708915824050531⟩ tab94 tab99 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab107 : GoodTree := GoodTree.mk (.n ⟨4012819,13,[513640828],102832817883⟩ (.n ⟨3989017,32,[2091393744895],1974846886048971⟩ (.n ⟨3966337,20,[8123058174],0⟩ (branch 3916327 18 1487 .x (leaf 3940351 5 3752539)) (leaf 3975913 2 0)) (branch 3995647 24 188522625303368919 .x (branch 4007623 18 3205937996251643 .x (leaf 4007917 12 975)))) (.n ⟨4133929,21,[8466286590,8669477470204],81414735291487⟩ (.n ⟨4063201,18,[32505604],365⟩ (branch 4039957 20 603 .x (leaf 4046107 8 0)) (.n ⟨4132453,7,[2115815935],0⟩ (branch 4067779 3 0 .x (branch 4107277 2 0 .x (tip ⟨4126489,1,[33011908],0⟩))) (leaf 4133359 9 3109208561))) (.n ⟨4143883,14,[2121668095],0⟩ (.n ⟨4138951,13,[2119142908,8476571647],331⟩ (tip ⟨4134091,18,[135465893887],3178980467307624286557⟩) (tip ⟨4139767,22,[33118134],633⟩)) (branch 4191127 7 30153 (.n ⟨4172227,9,[534045055],0⟩ (tip ⟨4166143,10,[133316575],0⟩) (branch 4180993 5 0 (leaf 4173727 5 455) .x)) .x)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab109 : GoodTree := GoodTree.mk (.n ⟨4405249,33,[144351199230],47935592120561⟩ (.n ⟨4356481,16,[139407388,557629567,8922073087,142753169404],241⟩ (branch 4224067 10 733 (.n ⟨4213009,13,[134816287],9454195⟩ (.n ⟨4204063,12,[134530015],0⟩ (branch 4203427 7 241 .x (leaf 4203433 4 0)) (.n ⟨4207999,2,[33663988],0⟩ .x (leaf 4212937 1 0))) (.n ⟨4222993,9,[135135775],0⟩ (.n ⟨4215481,13,[8633305087],0⟩ .x (leaf 4219321 5 231)) .x)) (branch 4252021 9 112373 (branch 4224127 20 8143739 .x (.n ⟨4229767,11,[33838134,541410175],0⟩ (tip ⟨4229497,3,[33835974],0⟩) (branch 4245359 2 0 (branch 4233979 2 0 .x (leaf 4245103 6 0)) .x))) (.n ⟨4253629,12,[136116124],973⟩ .x (.n ⟨4330573,6,[138578334],0⟩ (branch 4291753 3 0 .x (leaf 4317457 5 0)) (leaf 4355599 5 88001891))))) (branch 4364629 4 359 (.n ⟨4363879,4,[34911028,139644124],0⟩ (leaf 4362049 1 0) (tip ⟨4364611,6,[34916887,558670204],241⟩)) (branch 4401643 7 0 (.n ⟨4364659,7,[34917271],349⟩ .x (leaf 4401169 7 28641)) .x))) (.n ⟨4431871,24,[567279487,9076471807,2323576782847],12588249794011729577713⟩ (branch 4431331 16 204574935533433 (.n ⟨4411265,9,[70580236,282320956,4517135359],0⟩ (branch 4411235 9 0 (leaf 4409983 1 0) .x) .x) .x) (.n ⟨4439251,20,[145465376767,581861507070,9309784113150],91544439889⟩ (leaf 4434547 2 0) (branch 4494403 10 4555 (.n ⟨4457011,9,[570497407],506806627⟩ (branch 4456843 6 0 (branch 4455887 1 0 (tip ⟨4455631,8,[142580190],29795⟩) .x) .x) (.n ⟨4465471,7,[35723767,142895068],0⟩ (branch 4460621 2 6363 .x (leaf 4463591 1 0)) .x)) (.n ⟨4499863,14,[143995614],24683⟩ (.n ⟨4495403,9,[287705788,1150823164],0⟩ .x (tip ⟨4495733,6,[71931724],0⟩)) .x))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab111 : GoodTree := GoodTree.mk (branch 4793917 17 349 (branch 4579327 17 331 (.n ⟨4542001,10,[2325504511],455⟩ (.n ⟨4534951,23,[37150318590,148601274364],1653⟩ (.n ⟨4534471,10,[580412284,9286596604],0⟩ (branch 4529743 3 0 .x (leaf 4531441 9 449)) .x) (leaf 4541917 8 0)) (.n ⟨4578769,7,[586082428],1605⟩ (branch 4578493 14 0 (leaf 4543543 7 0) .x) .x)) (.n ⟨4775581,12,[611274364],1495⟩ (.n ⟨4649089,10,[9521334268],1519⟩ (tip ⟨4647631,10,[9518348284],1271⟩) (branch 4742083 11 1537237331 (leaf 4677061 8 9650531) (.n ⟨4746493,12,[2430204415],5587309⟩ .x (leaf 4756531 1 4195)))) (branch 4782439 10 241 .x (branch 4792321 16 15942265 (branch 4791103 1 0 .x (tip ⟨4791847,8,[613356414],0⟩)) .x)))) (branch 4837543 7 0 (.n ⟨4824499,12,[38595990,617535868,2470143487],0⟩ (.n ⟨4813183,23,[154021855],4855⟩ (tip ⟨4793941,7,[613624447],3427⟩) .x) (leaf 4825069 10 231)) (.n ⟨4895221,12,[39161767,156647070],763⟩ (.n ⟨4877479,8,[156079327],323⟩ (branch 4849309 3 0 (leaf 4837573 5 255) (branch 4862569 2 0 .x (leaf 4867147 6 0))) (.n ⟨4892401,16,[626227327,10019637247],1139⟩ (.n ⟨4886071,2,[39088567],0⟩ (leaf 4879213 2 0) .x) .x)) (.n ⟨4896043,11,[2506774014],237⟩ .x (branch 4905329 7 27223 (branch 4902491 3 0 (branch 4897673 1 0 (leaf 4896103 5 0) (tip ⟨4901041,7,[2509332988],737⟩)) (leaf 4903267 11 48069)) (leaf 4905337 6 3035)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab112 : GoodTree := GoodTree.mk (branch 5055031 9 17978569 (.n ⟨4980109,16,[39840870,637453950,2549815804,163188211710],0⟩ (branch 4959571 10 0 (.n ⟨4947031,12,[10131519487],193597587685⟩ (tip ⟨4917631,8,[157364190],0⟩) (leaf 4947433 8 0)) (.n ⟨4971937,16,[39775495,162920431615],0⟩ (branch 4960241 7 3752403 .x (leaf 4964329 9 3883645)) (branch 4978291 13 49833996277976411101841133 (tip ⟨4977871,6,[159291871],999⟩) .x))) (branch 4980127 18 0 .x (branch 4986103 12 0 .x (branch 5005873 2 0 (tip ⟨4986367,9,[39890934,638254974],0⟩) (tip ⟨5009747,3,[80155950],0⟩))))) (.n ⟨5128063,21,[10754327576575],31583⟩ (.n ⟨5088001,18,[162816028,2605056510,166723616767],0⟩ .x (.n ⟨5127253,10,[164072095],0⟩ (tip ⟨5126029,1,[41008231],0⟩) .x)) (.n ⟨5171059,18,[2647582207,2711124180990],3852649⟩ .x (.n ⟨5176711,17,[662619007],235⟩ (tip ⟨5173453,7,[165550495,2648807934],0⟩) (tip ⟨5179753,11,[42432536575],47965⟩))))) (by decide +kernel)

private def tab110 : GoodTree := GoodTree.join ⟨4912417,20,[160970080254],3453135⟩ tab111 tab112 (by decide +kernel)

private def tab108 : GoodTree := GoodTree.join ⟨4528969,29,[37101314047,593621024764,2374484099071,151966982340607],3244675278447273078375⟩ tab109 tab110 (by decide +kernel)

private def tab106 : GoodTree := GoodTree.join ⟨4194271,31,[134216670,549751488510],467874342014262395365⟩ tab107 tab108 (by decide +kernel)

private def tab92 : GoodTree := GoodTree.join ⟨3873109,7,[30984871,123939484],0⟩ tab93 tab106 (by decide +kernel)

private def tab76 : GoodTree := GoodTree.join ⟨2096893,33,[],91999⟩ tab77 tab92 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab119 : GoodTree := GoodTree.mk (.n ⟨5242865,20,[335543356],591418571358550031066644811⟩ (.n ⟨5214037,15,[667396734,10678347775],0⟩ (branch 5197729 13 545733136463 (leaf 5194807 11 0) (leaf 5201285 9 507)) (.n ⟨5242235,16,[5368048638],48577⟩ (tip ⟨5226601,3,[167251228],0⟩) .x)) (branch 5377609 16 52313525735373 (.n ⟨5263633,13,[168436254],28511⟩ (.n ⟨5261623,23,[168371935],77846980686665⟩ (leaf 5252977 7 0) .x) (branch 5293873 2 0 (branch 5292697 2 0 (tip ⟨5292031,11,[42336247,169344991,43352317950],28353⟩) (leaf 5293741 3 613)) (branch 5294861 12 64287810245367 .x (tip ⟨5345551,1,[42764407],0⟩)))) (tip ⟨5377621,11,[688335484],6133⟩))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab120 : GoodTree := GoodTree.mk (.n ⟨5496161,10,[22512275454],0⟩ (.n ⟨5470051,19,[700166527,11202664447],505461101⟩ (.n ⟨5458549,17,[698694268],139153003663463⟩ (.n ⟨5385571,8,[43084567,172338268,2757412350],0⟩ (branch 5385083 4 751 (leaf 5385019 1 0) .x) (.n ⟨5387581,4,[172402588],0⟩ .x (branch 5387629 3 1139 .x (tip ⟨5445757,9,[11152910335],0⟩)))) .x) (.n ⟨5470513,12,[2800902654],0⟩ .x (branch 5493653 11 682869221 (branch 5472031 6 89150059 (leaf 5470567 9 0) (.n ⟨5482207,9,[43857654,701722494],45915⟩ (leaf 5479651 1 731) .x)) .x))) (branch 5559409 8 11977199 (branch 5510893 5 849 (.n ⟨5510483,13,[88167724,352670911],1133⟩ (.n ⟨5496821,10,[22514978815],495⟩ .x (tip ⟨5501837,2,[88029391],0⟩)) (tip ⟨5510809,10,[44086468],0⟩)) (branch 5519063 9 3883853 (tip ⟨5516431,8,[176525788],0⟩) (branch 5543731 4 29269 (branch 5539771 9 50250087 (leaf 5520931 1 0) .x) (.n ⟨5555251,7,[44442007],0⟩ (branch 5554657 1 0 .x (leaf 5554669 1 0)) .x)))) (branch 5586911 12 24199635 (.n ⟨5564299,12,[11395684348],577⟩ .x (leaf 5585921 4 0)) (branch 5586943 10 869 .x (tip ⟨5590639,4,[44725111],7291⟩))))) (by decide +kernel)

private def tab118 : GoodTree := GoodTree.join ⟨5384951,7,[1378547454],483⟩ tab119 tab120 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab121 : GoodTree := GoodTree.mk (branch 5636053 20 7376343779709 (branch 5612059 10 881 (.n ⟨5597869,7,[179131804],0⟩ .x (tip ⟨5608447,8,[717881214],0⟩)) (.n ⟨5621089,5,[44968711],601⟩ (tip ⟨5620831,4,[44966647],0⟩) (leaf 5623669 1 1003))) (branch 5651581 2 0 (leaf 5649211 5 28353) (branch 5652049 2 0 .x (tip ⟨5652511,10,[723521404],0⟩)))) (by decide +kernel)

private def tab117 : GoodTree := GoodTree.join ⟨5591041,28,[45801807868,183207231487,11725262815231,750416820174844],52581937373⟩ tab118 tab121 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab123 : GoodTree := GoodTree.mk (.n ⟨5767157,19,[5905568764],869679744565589⟩ (.n ⟨5766431,17,[92262894,377908822014],0⟩ (.n ⟨5722111,15,[11718883324],985585089⟩ (.n ⟨5675011,2,[45400087],0⟩ (leaf 5654833 2 0) .x) .x) (leaf 5766463 16 992207120453323)) (.n ⟨5900287,20,[47202294,755236735],751⟩ (branch 5825209 3 7656439 (branch 5806501 7 1139 (tip ⟨5776147,3,[46209174],0⟩) (leaf 5820163 4 0)) (leaf 5846101 12 637)) (branch 5914273 11 33014091 (tip ⟨5908759,8,[47270068,3025284604],0⟩) (branch 5917507 5 2919 (branch 5914303 6 0 .x (branch 5916703 4 1405 (leaf 5914693 1 0) .x)) (tip ⟨5953951,9,[190526430],2125873407⟩))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab124 : GoodTree := GoodTree.mk (.n ⟨6567679,10,[210165727,840662908],1754416733⟩ (.n ⟨6420121,15,[51360964],11100240244571⟩ (branch 6044819 12 0 (branch 6034687 29 12406137 (tip ⟨5955241,16,[762270847,12196333567],721305959⟩) .x) (.n ⟨6370447,12,[815417215,13046675455],0⟩ (.n ⟨6057391,18,[3175817412604],5587267⟩ .x (leaf 6110113 8 47497471)) .x)) (.n ⟨6536689,12,[836696188,13387139071],22626687⟩ (branch 6496243 13 231 (branch 6433303 7 591 (leaf 6432169 15 1433317176012403) (branch 6495463 11 1015 (.n ⟨6487249,5,[51897991],0⟩ (tip ⟨6443551,6,[51548404,206193628],0⟩) .x) .x)) (branch 6528859 4 0 (leaf 6514093 2 0) .x)) (.n ⟨6547231,15,[52377847,209511390,838045564],13324769115⟩ (branch 6539233 11 0 (leaf 6539161 4 0) (tip ⟨6539263,9,[209256415,3348102655],0⟩)) (leaf 6565369 11 125127137)))) (.n ⟨6697087,22,[857227134],473939⟩ (.n ⟨6631969,15,[848892028],2255⟩ (.n ⟨6627547,9,[53020375,848326014],27721⟩ (.n ⟨6597121,3,[211107870],479⟩ (.n ⟨6577373,6,[1683807487],961⟩ .x (leaf 6582661 6 343)) (.n ⟨6616907,12,[423482044],1755361139⟩ .x (leaf 6618127 9 116834663))) .x) (branch 6692353 10 0 (branch 6634477 5 4821 (tip ⟨6632813,4,[106125004],0⟩) (branch 6647623 7 1387 .x (leaf 6692047 3 349))) (branch 6692863 10 0 .x (tip ⟨6695659,8,[3428177407],429796509177⟩)))) (.n ⟨6741193,18,[55223853054],0⟩ (.n ⟨6700087,18,[53600695,219548450815],0⟩ .x (leaf 6721471 6 5424467)) (tip ⟨6749383,17,[215980255],32199⟩)))) (by decide +kernel)

private def tab122 : GoodTree := GoodTree.join ⟨5955199,12,[12196247551,48784990207],19939569⟩ tab123 tab124 (by decide +kernel)

private def tab116 : GoodTree := GoodTree.join ⟨5652529,21,[2894094847],20103880203330287⟩ tab117 tab122 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab127 : GoodTree := GoodTree.mk (.n ⟨6815731,21,[3489654270,13958617084,14293623898110],1107998900077677⟩ (branch 6814873 22 591 (.n ⟨6795007,16,[222658789375],1653⟩ (tip ⟨6794881,14,[54359044,13915916284],453117⟩) (tip ⟨6797257,7,[870048895],365⟩)) .x) (.n ⟨7002907,13,[229471256575],32686429⟩ (.n ⟨6913021,11,[55304167],548962910445⟩ (.n ⟨6848383,16,[897631256574],744518891⟩ (tip ⟨6847247,9,[438223804],16237643⟩) (branch 6864169 2 0 (.n ⟨6862561,9,[219601950],7868820145127⟩ .x (leaf 6862777 14 91242725)) (branch 6911647 22 0 (leaf 6884257 2 0) .x))) (.n ⟨6988805,16,[1789134079],63105012056670295643⟩ (.n ⟨6981571,7,[3574564348],37044957⟩ (tip ⟨6922393,12,[3544265214],0⟩) (branch 6984619 2 0 (leaf 6981697 7 0) .x)) .x)) (branch 7058047 12 489964017 (.n ⟨7011289,7,[56090308,224361247],0⟩ .x (branch 7011313 10 0 .x (leaf 7036921 15 64849661096082187829591))) (.n ⟨7076821,14,[56614564],46421023681125⟩ (branch 7075297 6 329 (leaf 7074043 10 0) (tip ⟨7076059,7,[226433887],0⟩)) (branch 7111151 2 0 (.n ⟨7078471,7,[3624177148],961⟩ (tip ⟨7076941,7,[226462110],0⟩) (tip ⟨7089631,6,[226868188],887⟩)) (branch 7132003 5 26189 (leaf 7130911 7 7131) .x)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab128 : GoodTree := GoodTree.mk (.n ⟨7995331,16,[1023402364],10461201042948575⟩ (.n ⟨7237261,15,[14821910524],583⟩ (.n ⟨7169327,11,[114709230],94807⟩ (.n ⟨7145401,13,[228652828],497⟩ (.n ⟨7143877,7,[914416254],0⟩ (tip ⟨7134361,2,[57074887],0⟩) .x) (.n ⟨7164049,10,[229249564,916998268],0⟩ (leaf 7145527 10 1653) (leaf 7166113 14 241))) (branch 7234733 12 29450317154759 (.n ⟨7214887,15,[57719095,923505535],0⟩ (tip ⟨7201687,8,[57613494],0⟩) .x) .x)) (branch 7928863 18 241 (branch 7279771 12 0 .x (.n ⟨7374019,7,[3775497724],29693⟩ (branch 7364653 6 0 (tip ⟨7353043,7,[235297374,3764758014],0⟩) (leaf 7373953 6 343)) (branch 7746217 7 0 (.n ⟨7699423,6,[246381535],5⟩ (tip ⟨7685833,8,[3935146494],0⟩) .x) (leaf 7879261 4 0)))) (branch 7956169 2 0 (branch 7951003 14 22072179 (.n ⟨7940167,9,[1016341374],58087⟩ .x (leaf 7941163 2 0)) (tip ⟨7953247,6,[63625975,1018015615],0⟩)) (leaf 7977547 9 0)))) (.n ⟨7995391,23,[63963124,1023410044,65498243068,16767550226430,67070200905727],3753195⟩ .x (branch 8059801 17 16187853751600393896295 (branch 8033953 7 0 (.n ⟨8018737,4,[64149895],0⟩ (tip ⟨8015197,4,[64121575],0⟩) .x) .x) (branch 8092201 5 758628801 (tip ⟨8062849,5,[258011164],1605⟩) (leaf 8117281 3 0))))) (by decide +kernel)

private def tab126 : GoodTree := GoodTree.join ⟨7132441,11,[57059527,912952444,58428956671],0⟩ tab127 tab128 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab130 : GoodTree := GoodTree.mk (.n ⟨8382193,11,[4291682815],0⟩ (.n ⟨8126431,25,[65011447,260045790,1040183164,1065147564030,4260590256127,17042361024508,1090711105568764],42002659390497607759⟩ (.n ⟨8126401,17,[65011207],4226863792684367⟩ (leaf 8125441 7 633) .x) (branch 8287639 8 60651 (.n ⟨8257159,9,[1056916348,4227665404],1217⟩ (.n ⟨8214397,28,[16823085054],1264613751⟩ .x (tip ⟨8254111,10,[264131551],41183⟩)) (branch 8279533 18 712462305 (branch 8265391 11 0 .x (tip ⟨8267089,8,[264546847,1058187388,4232749567],0⟩)) .x)) (.n ⟨8353249,12,[4276863487],455⟩ (branch 8321353 8 1015 .x (tip ⟨8347351,19,[66778804,4273843710,4376415961087,17505663844350],252841804878004459⟩)) (branch 8381713 16 30025 (branch 8360857 6 0 .x (leaf 8361679 8 0)) .x)))) (.n ⟨8501281,15,[1088163964,278569975804,1114279903231],2397⟩ (branch 8436991 14 5423433 (.n ⟨8427515,14,[134840236,539360958,8629775356,138076405759],497051207⟩ (leaf 8412157 5 0) (leaf 8432419 4 0)) (branch 8448073 9 0 (leaf 8446303 12 72403931) (.n ⟨8463601,8,[67708807,1083340924],1003⟩ (tip ⟨8459533,12,[4331280894,69300494334],349⟩) (.n ⟨8495087,5,[135921388],0⟩ (branch 8467939 2 0 .x (leaf 8490191 3 2379)) .x)))) (branch 8710897 7 9552101 (.n ⟨8507113,10,[272227615],0⟩ (branch 8503423 22 0 .x (.n ⟨8505181,4,[68041447],2275⟩ .x (tip ⟨8505247,5,[68041974],0⟩))) (.n ⟨8660587,14,[69284694,1108555134,17736882174],0⟩ (.n ⟨8632123,7,[276227934],0⟩ (tip ⟨8593951,17,[281606586364],502248325475⟩) (.n ⟨8640979,10,[17696724988],591⟩ .x (tip ⟨8645407,4,[69163255],0⟩))) .x)) (branch 8713087 22 1684266877665621 (leaf 8711413 1 0) (tip ⟨8724871,19,[1116783487,285896572927,18297380667388],0⟩))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab131 : GoodTree := GoodTree.mk (.n ⟨8862121,11,[70896967,4537405951],0⟩ (branch 8781757 18 1499625703 (branch 8729317 8 0 (leaf 8729221 6 341) .x) (.n ⟨8794369,12,[1125679230],748333085931⟩ .x (branch 8803693 11 1995 (tip ⟨8802259,10,[18027026428],255⟩) (leaf 8807473 5 3917)))) (.n ⟨9070549,13,[290257567,1161030270],3790665⟩ (.n ⟨8930827,10,[1143145854],0⟩ (.n ⟨8914037,13,[9127973887],20432065⟩ (.n ⟨8912879,5,[570424254],0⟩ (.n ⟨8903617,9,[71228934],0⟩ (leaf 8869081 1 0) (branch 8912587 10 0 (leaf 8911757 1 0) .x)) (branch 8913773 4 0 (leaf 8912887 11 61555) .x)) (tip ⟨8920901,10,[2283750654,36540010494],0⟩)) (branch 8999383 11 0 (.n ⟨8991457,6,[1150906495],0⟩ (leaf 8930941 13 5203) .x) (.n ⟨9059551,15,[1159622524,1187453468670],5718347⟩ .x (leaf 9062881 4 2517)))) (.n ⟨9086977,20,[1163133054],1641⟩ (branch 9085453 3 0 (branch 9081643 11 26433 (leaf 9073327 5 0) (tip ⟨9084007,7,[72672054],0⟩)) .x) (.n ⟨9087091,19,[72696727,290786910,74441449468,297765797887],7549247112947⟩ .x (.n ⟨9151489,11,[18742249468],0⟩ (leaf 9087103 7 0) .x))))) (by decide +kernel)

private def tab129 : GoodTree := GoodTree.join ⟨8728927,17,[],7656431⟩ tab130 tab131 (by decide +kernel)

private def tab125 : GoodTree := GoodTree.join ⟨8123383,31,[],507078307537⟩ tab126 tab129 (by decide +kernel)

private def tab115 : GoodTree := GoodTree.join ⟨6758431,15,[],27119809⟩ tab116 tab125 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab135 : GoodTree := GoodTree.mk (branch 9775303 17 343 (branch 9478363 16 98006156007 (.n ⟨9355231,11,[1197469567],0⟩ (branch 9352183 16 75317981 (branch 9281491 17 1974551504145763 (leaf 9280403 2 0) .x) (leaf 9353551 17 29173760439911)) (branch 9458881 10 1007286133997899 (.n ⟨9370493,17,[2456418516991],577⟩ (branch 9369931 17 1025705723515 (leaf 9369919 7 2001) .x) (branch 9425281 1 1501 .x (tip ⟨9430111,8,[75440887],2007⟩))) (.n ⟨9459001,12,[75672007,302688031],237⟩ .x (tip ⟨9459487,10,[75675894],0⟩)))) (branch 9640447 16 4443324865 (branch 9551131 7 7422973 (.n ⟨9491347,14,[1214892415],0⟩ .x (.n ⟨9494771,4,[151916334],0⟩ (leaf 9492991 8 887) (tip ⟨9518333,2,[152293327],0⟩))) (branch 9568183 11 1558210299 .x (.n ⟨9602029,5,[307264927],229⟩ .x (leaf 9615451 2 0)))) (.n ⟨9650119,10,[19763443708],45813⟩ (leaf 9648997 16 29021) (branch 9771703 10 0 (tip ⟨9758299,3,[78066388],0⟩) .x)))) (.n ⟨9943267,16,[79546134,1272738174,20363810814,325820973054],0⟩ (branch 9920497 16 1432492873007335 (.n ⟨9859231,19,[1261981567,80766820348],77121⟩ (branch 9810943 15 0 (.n ⟨9790441,9,[313294108],28353⟩ (leaf 9787081 4 0) (leaf 9799873 1 0)) (leaf 9848647 11 66110579)) (branch 9920471 6 231 (.n ⟨9900077,4,[633604924],231⟩ (leaf 9888331 5 449) (leaf 9902321 5 0)) .x)) (tip ⟨9935683,19,[317941855,5087069694],5613⟩)) (.n ⟨9960199,19,[20398487551],64151219105863⟩ (.n ⟨9956573,16,[2548882687],0⟩ (branch 9951293 3 0 (leaf 9943873 6 241) .x) .x) (leaf 9960217 21 104644949)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab136 : GoodTree := GoodTree.mk (.n ⟨10357597,18,[21212358654],0⟩ (.n ⟨10354609,16,[82836870,1325389950],249281401413829⟩ (branch 10172191 12 7913815 (.n ⟨9967459,24,[79739671,81653424127],999⟩ (leaf 9963691 1 5215) (.n ⟨10092343,4,[322954974],0⟩ (branch 9972733 9 0 .x (leaf 10034317 1 0)) (leaf 10109989 8 0))) (branch 10250711 1 0 (leaf 10190413 10 1861666287) (branch 10327117 3 0 (tip ⟨10326643,4,[330452574],0⟩) (branch 10331857 4 0 .x (leaf 10352833 5 0))))) .x) (branch 10441051 12 3268151568517861 (.n ⟨10389361,24,[83114884,1329838207,348609107197950],99610896972657⟩ (leaf 10357663 5 0) (.n ⟨10403839,11,[332922847],782299647⟩ .x (branch 10429981 2 0 (leaf 10426183 1 0) .x))) (tip ⟨10471423,21,[335085534],0⟩))) (by decide +kernel)

private def tab134 : GoodTree := GoodTree.join ⟨9961453,20,[5100263934,81604222975],5493⟩ tab135 tab136 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab139 : GoodTree := GoodTree.mk (.n ⟨10738261,24,[21991958524,22519765532668],857⟩ (.n ⟨10485751,24,[343597088764,351843418898431],136198603219⟩ .x (.n ⟨10654411,19,[87280934910],7149213470164719312815183427⟩ (.n ⟨10586741,8,[2710205695],507⟩ (leaf 10585619 1 0) (branch 10586911 4 11714815 .x (leaf 10589653 2 0))) (branch 10736353 5 0 (tip ⟨10659871,5,[85278967],57887567⟩) .x))) (.n ⟨10774577,4,[689572927],0⟩ (branch 10764289 11 598081 (tip ⟨10738303,15,[1407490850815],0⟩) (.n ⟨10772521,5,[344720668,1378882687],0⟩ (.n ⟨10770169,5,[344645404],0⟩ (leaf 10769977 5 2243) (tip ⟨10770511,2,[86164084],0⟩)) .x)) (.n ⟨10940947,10,[1400441214,22407059455],0⟩ (.n ⟨10891519,8,[87132148],0⟩ (branch 10857073 6 0 (branch 10833481 4 0 .x (leaf 10857031 4 2127)) (leaf 10869367 8 0)) (branch 10919893 4 7619 .x (leaf 10935089 2 0))) (.n ⟨10991651,10,[175866415],343⟩ (.n ⟨10962271,5,[87698164],0⟩ (tip ⟨10957159,2,[87657268],0⟩) (branch 10964413 8 0 .x (leaf 10975873 2 0))) (branch 11020987 16 2303 (leaf 11003663 3 0) (.n ⟨11021767,5,[88174134],0⟩ (tip ⟨11021617,4,[88172934],0⟩) (leaf 11021813 1 0))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab140 : GoodTree := GoodTree.mk (.n ⟨11184127,21,[89473015],1839305111767⟩ (.n ⟨11169653,21,[178714447,714857790,2859431167,46848920256511],0⟩ (branch 11082401 15 22365017 .x (.n ⟨11085787,13,[22703691775],29127⟩ .x (.n ⟨11128813,6,[356122014],0⟩ (leaf 11110501 10 0) .x))) (leaf 11173711 5 0)) (branch 11224333 9 0 (.n ⟨11193403,11,[358188894],0⟩ .x (branch 11216767 4 0 (.n ⟨11215243,3,[358887774],0⟩ (leaf 11211433 1 0) .x) (tip ⟨11216851,5,[358939228],3821⟩))) (.n ⟨11246821,12,[89974564],3886167⟩ (branch 11241619 8 1217 (leaf 11233507 7 0) (leaf 11242177 4 0)) .x))) (by decide +kernel)

private def tab138 : GoodTree := GoodTree.join ⟨11035243,10,[353127775],57585⟩ tab139 tab140 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab141 : GoodTree := GoodTree.mk (.n ⟨11534303,19,[184548844],12010099⟩ (.n ⟨11532917,16,[184526668],73893577507045⟩ (.n ⟨11352301,10,[363273628],583⟩ (branch 11349721 9 3430237779 (.n ⟨11299669,7,[1446357630],8309339⟩ .x (.n ⟨11324197,10,[90593575],272985⟩ (leaf 11299711 9 0) .x)) (branch 11351803 6 0 (tip ⟨11349979,7,[363199327,1452797311],0⟩) (leaf 11352283 5 29947))) (.n ⟨11442827,8,[2929363708],0⟩ (leaf 11352343 9 0) .x)) .x) (.n ⟨11702923,16,[95870345215],3425⟩ (.n ⟨11613607,11,[23784667135],29151⟩ (tip ⟨11552281,3,[369672990],0⟩) (branch 11685871 4 1117 (leaf 11650483 1 0) .x)) (.n ⟨11708341,21,[93666724,24554170744828],31685⟩ .x (.n ⟨11708383,15,[95915073535],0⟩ .x (branch 11736197 7 1347 .x (leaf 11759033 1 0)))))) (by decide +kernel)

private def tab137 : GoodTree := GoodTree.join ⟨11270773,16,[360664734,92330172415],552035⟩ tab138 tab141 (by decide +kernel)

private def tab133 : GoodTree := GoodTree.join ⟨10484465,15,[10736092156],675661725933⟩ tab134 tab137 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab145 : GoodTree := GoodTree.mk (.n ⟨12069367,16,[96554934,395489017854],0⟩ (.n ⟨11800189,10,[94401508],62144961⟩ (leaf 11798431 15 517849317) (branch 11800573 16 359 .x (branch 11834947 6 449 (.n ⟨11828267,10,[3028036350],1575136601⟩ (tip ⟨11817517,10,[24202274814],4843⟩) (tip ⟨11829319,2,[94634551],0⟩)) (.n ⟨11932663,16,[6109523455],0⟩ .x (branch 11974957 1 0 .x (leaf 11976703 6 0)))))) (.n ⟨12840241,7,[102721927,6574203390],0⟩ (.n ⟨12089627,10,[12379778047],2001⟩ (branch 12072797 9 8045 .x (tip ⟨12074611,11,[96596884,6182200830],5590989⟩)) (.n ⟨12740407,9,[101923254],3421⟩ (branch 12252971 3 2627 (tip ⟨12126943,5,[388062174],0⟩) (leaf 12255221 5 1495)) (.n ⟨12824809,11,[410393887],0⟩ (leaf 12766231 7 0) .x))) (branch 12844561 13 21689757069197547 (tip ⟨12840391,16,[105188483068],0⟩) (branch 12864211 5 485 (leaf 12845383 8 0) .x)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab146 : GoodTree := GoodTree.mk (.n ⟨13385797,15,[107086375],235⟩ (.n ⟨13175329,13,[105402630,6745768447,431729180670],3545⟩ (.n ⟨13032833,4,[834101310],0⟩ (branch 12965047 9 89637237 (.n ⟨12890881,6,[412508188],2243⟩ (.n ⟨12867583,7,[6588202494],0⟩ .x (tip ⟨12887101,6,[103096804],28927⟩)) (.n ⟨12891007,14,[422412517374],0⟩ .x (tip ⟨12963271,8,[103706167,414824668],29⟩))) (branch 12990133 11 76401 (leaf 12965863 7 5841) .x)) (.n ⟨13092799,2,[104742391],0⟩ (branch 13075129 9 4523586139 .x (leaf 13087477 3 0)) (.n ⟨13094461,11,[419022748,6704364028,26817456124],0⟩ .x (tip ⟨13165297,6,[105322374,1685158015],0⟩)))) (branch 13261177 15 2529 (branch 13192579 10 0 .x (branch 13255093 9 5203 (leaf 13253143 3 0) .x)) (branch 13263767 8 3551 (leaf 13261681 9 7356899) (branch 13281133 8 41069 (tip ⟨13278739,9,[424919647],12325219779057⟩) (leaf 13383277 2 0))))) (branch 13394431 18 0 (tip ⟨13393927,21,[1714422655],92025⟩) .x)) (by decide +kernel)

private def tab144 : GoodTree := GoodTree.join ⟨12867523,9,[],0⟩ tab145 tab146 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab147 : GoodTree := GoodTree.mk (.n ⟨13520383,21,[432652254],0⟩ (.n ⟨13500313,14,[110594564094],0⟩ (branch 13481563 26 229 (branch 13442839 12 981674082559 (tip ⟨13400173,11,[428805534],591⟩) .x) .x) .x) (.n ⟨13621633,15,[435892255],0⟩ (branch 13589761 5 98993226933837 (tip ⟨13523341,8,[108186727],0⟩) (branch 13603997 17 232755872335 (.n ⟨13592617,6,[1739854975],0⟩ .x (tip ⟨13595191,3,[108761524],0⟩)) .x)) (.n ⟨13631383,15,[6979268095],1351⟩ (tip ⟨13629811,11,[436153948,27913852924,111655411708],9789287⟩) .x))) (by decide +kernel)

private def tab143 : GoodTree := GoodTree.join ⟨13399805,16,[214396879,857587519],73388380898137⟩ tab144 tab147 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab150 : GoodTree := GoodTree.mk (.n ⟨13697023,17,[438304735],0⟩ (branch 13674217 9 0 (branch 13663231 16 13574908889 .x (tip ⟨13668883,5,[437404254],0⟩)) (branch 13694483 10 20104549 (leaf 13674301 9 63666409681) (tip ⟨13694497,13,[109555974,28046329855],0⟩))) (.n ⟨13884497,10,[3554431231],0⟩ (.n ⟨13826041,19,[442433311,1769733244,28995309535231],3681217960502607⟩ (branch 13725337 10 331 (tip ⟨13725121,5,[439203868,1756815487],0⟩) (branch 13768477 3 0 (leaf 13765933 2 0) .x)) (tip ⟨13876973,4,[888126268],0⟩)) (.n ⟨13977605,15,[223641679,894566718,3578266879],8212551789917151⟩ (branch 13977493 9 3017 (tip ⟨13963777,3,[111710214],0⟩) .x) (branch 14005687 8 1239 (leaf 13977619 8 3533) (leaf 14022577 12 25935))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab151 : GoodTree := GoodTree.mk (.n ⟨14264881,8,[7303619068],329⟩ (.n ⟨14150467,10,[113203735],0⟩ (branch 14073847 16 891 (.n ⟨14071807,14,[112574454,461104971774],349⟩ (leaf 14071279 9 36847845) .x) (branch 14133181 12 96191333 (tip ⟨14087551,11,[112700404],0⟩) .x)) (.n ⟨14178991,15,[1814910844],0⟩ (branch 14153539 12 78636297830729 (leaf 14153101 2 0) (.n ⟨14158849,4,[113270788],0⟩ (leaf 14153641 6 509136065) .x)) (branch 14263807 16 3273 (leaf 14227037 9 438092005) (leaf 14264779 8 757)))) (branch 14467393 9 0 (branch 14291047 15 1227 (.n ⟨14267851,10,[456571228],0⟩ .x (branch 14287627 6 991 (leaf 14286187 1 589) (tip ⟨14287741,6,[1828830844],0⟩))) (.n ⟨14463811,12,[115710484,7405471228,118487539711],25583⟩ (branch 14429773 14 41187 (tip ⟨14403373,10,[7374526974],449⟩) .x) (leaf 14465161 7 331))) (.n ⟨15402439,7,[123219510,492878047],7543⟩ (.n ⟨15398809,5,[123190470,1971047551],0⟩ (.n ⟨14702137,8,[117617095],0⟩ (branch 14469487 11 0 .x (branch 14472623 7 0 .x (leaf 14472821 3 0))) (branch 14730553 4 0 (branch 14702173 2 0 .x (leaf 14724553 1 0)) (branch 15396973 2 0 (leaf 14731357 1 0) (tip ⟨15396991,4,[123175927],0⟩)))) (tip ⟨15398839,19,[123190708,1971051388,7884205564,32293706006524],99286496362825⟩)) (.n ⟨15867253,10,[8124033534],0⟩ (branch 15726349 10 79545419 (leaf 15665311 8 343) (tip ⟨15852511,9,[126820084,8116485630,32465942527],24915⟩)) (.n ⟨15911311,7,[127290487,8146591228],0⟩ (branch 15879019 9 2119 .x (leaf 15906493 7 48961)) .x))))) (by decide +kernel)

private def tab149 : GoodTree := GoodTree.join ⟨14071171,9,[],36783427⟩ tab150 tab151 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab152 : GoodTree := GoodTree.mk (.n ⟨16248703,22,[8319335934],121393535⟩ (branch 15990781 19 16461502235603 (branch 15988771 10 737 (leaf 15980641 7 2901) .x) (branch 16123903 10 76489 (branch 16029763 3 0 (branch 15990979 12 1381 .x (tip ⟨16029571,9,[128236564,2051785084],359⟩)) (branch 16121761 6 11977077 (tip ⟨16060927,8,[128487415],495⟩) (tip ⟨16121887,13,[128975095,33017624574,528281993214],2635⟩))) (branch 16233571 14 0 (.n ⟨16159831,15,[517114590,8273833468],5423463⟩ .x (tip ⟨16184389,8,[2071601788],0⟩)) .x))) (branch 16252861 18 433252809321 (.n ⟨16249951,9,[33279899647],241⟩ (leaf 16248823 21 276699) (branch 16250851 15 603 .x (leaf 16252801 15 61491822923))) (.n ⟨16252897,15,[130023175],323⟩ .x (branch 16575151 11 1239368009 (.n ⟨16530469,4,[528975007],0⟩ (branch 16478929 1 0 (tip ⟨16400059,4,[524801887],0⟩) (tip ⟨16507591,6,[132060727],241⟩)) (tip ⟨16533241,5,[529063708],0⟩)) (branch 16601059 4 0 .x (tip ⟨16601821,3,[132814564,531258270],0⟩)))))) (by decide +kernel)

private def tab148 : GoodTree := GoodTree.join ⟨15912277,4,[],479⟩ tab149 tab152 (by decide +kernel)

private def tab142 : GoodTree := GoodTree.join ⟨13631449,16,[1744825468,1786701283324],2775⟩ tab143 tab148 (by decide +kernel)

private def tab132 : GoodTree := GoodTree.join ⟨11792929,16,[94343428,386430697470],0⟩ tab133 tab142 (by decide +kernel)

private def tab114 : GoodTree := GoodTree.join ⟨9156979,4,[],0⟩ tab115 tab132 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab156 : GoodTree := GoodTree.mk (.n ⟨16706047,18,[2138374014],241⟩ (.n ⟨16705561,15,[133644487,547407822847],602641351631⟩ (branch 16684879 11 3753455 (branch 16664497 3 0 (.n ⟨16652431,3,[532877791],255⟩ (leaf 16650283 2 0) (leaf 16652521 1 0)) (tip ⟨16666207,6,[2133274495],0⟩)) (.n ⟨16694701,15,[534230428,8547686910],3949157⟩ .x (branch 16694899 4 0 .x (leaf 16694911 8 365)))) .x) (branch 16731709 14 295026443645 .x (branch 16739803 8 0 .x (tip ⟨16761079,2,[134088630],0⟩)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab158 : GoodTree := GoodTree.mk (branch 17468977 10 237 (.n ⟨16895971,15,[138411794430],6003398236754421⟩ (branch 16871839 12 16046687174911 (branch 16852447 15 7817198551275 (branch 16823287 3 0 (branch 16816123 11 737 (branch 16813717 4 0 .x (leaf 16813771 6 0)) .x) (tip ⟨16824301,11,[137824673788],28867⟩)) (.n ⟨16855039,16,[552305917948,2209223671807],1477⟩ (leaf 16854217 1 0) (leaf 16861057 1 8187))) (leaf 16892569 10 455)) (.n ⟨17255341,7,[138042724],2852110709⟩ (.n ⟨17107417,5,[136859335],0⟩ (.n ⟨17014717,7,[136117735,2177883774],0⟩ (branch 16987097 1 0 (leaf 16938721 11 0) (branch 17000419 5 0 (tip ⟨16987561,6,[543601951],869⟩) .x)) (branch 17075533 1 0 (tip ⟨17068393,7,[546188575],0⟩) (branch 17104009 4 0 .x (leaf 17104243 1 0)))) (.n ⟨17205247,14,[2202271614],237⟩ (branch 17204977 4 4461 (leaf 17165209 7 3797) .x) (leaf 17234443 3 0))) (.n ⟨17321173,8,[554277535],0⟩ (.n ⟨17289889,4,[138319111],0⟩ (tip ⟨17269771,9,[8842122751],341⟩) (tip ⟨17321131,7,[138569044],231⟩)) (.n ⟨17422567,14,[2230088575,570902675455],583⟩ (leaf 17421751 7 74367) (leaf 17458129 4 603))))) (branch 17553313 19 255 .x (branch 17561437 16 1227 .x (leaf 17569843 9 0)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab159 : GoodTree := GoodTree.mk (branch 17759743 23 172723046834360041713 (branch 17606461 4 0 (.n ⟨17588611,10,[9005368831],122799445⟩ .x (.n ⟨17603599,14,[140828790,9013042687,144208683007],235⟩ .x (leaf 17604439 3 0))) (.n ⟨17724241,16,[2323151716350],25411⟩ (branch 17606887 9 31082067 (leaf 17606563 7 43077) (.n ⟨17645059,17,[141160471,564641887,2258567551,144548323327,9251092692990],108609879⟩ (branch 17640913 2 0 (leaf 17610619 2 613) (leaf 17644955 5 0)) .x)) (leaf 17758087 17 3749743))) (.n ⟨18174181,17,[148882890748],212586349033341931⟩ (branch 18137887 10 0 (branch 17827609 14 1655 (branch 17825741 4 349 (.n ⟨17807233,8,[569831454],0⟩ (leaf 17806147 1 343) .x) (.n ⟨17825791,8,[570425311],1253⟩ (leaf 17825767 11 0) (leaf 17826941 5 2641))) (.n ⟨17997551,3,[287960814],0⟩ (branch 17861887 16 5984077 (.n ⟨17828063,3,[285249004],0⟩ .x (leaf 17841461 1 0)) (leaf 17982883 3 0)) (.n ⟨18117289,13,[2319012991,9276051964],979⟩ .x (branch 18136291 1 373 (leaf 18129049 6 0) .x)))) (branch 18168013 14 0 (.n ⟨18139253,12,[1160912191],1499219139051751⟩ .x (leaf 18167671 8 7915)) (leaf 18170893 4 30545))) (branch 18416651 15 122150437631 (.n ⟨18395569,15,[588658207,2354632830,9418531324,37674125310,602786004991],4815⟩ (leaf 18313951 19 52403847813499) .x) (branch 18416981 11 12402919 .x (branch 18540533 7 43762255 (leaf 18447559 3 349) .x))))) (by decide +kernel)

private def tab157 : GoodTree := GoodTree.join ⟨17584927,17,[],41009649⟩ tab158 tab159 (by decide +kernel)

private def tab155 : GoodTree := GoodTree.join ⟨16777183,31,[],141293⟩ tab156 tab157 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab163 : GoodTree := GoodTree.mk (.n ⟨19134103,18,[9796660735],0⟩ (.n ⟨18732031,17,[149856247,153452797950,613811191804],0⟩ (.n ⟨18585677,20,[297370828,4757933310,19488494845951,77953979383804],37493648537129462387561⟩ (tip ⟨18563071,18,[594018268,9504292351],0⟩) (leaf 18593689 5 119131743)) (.n ⟨18743153,15,[1199561791,76771954684],15996766825⟩ (leaf 18741007 11 465420643) (branch 18957217 6 90705 (.n ⟨18902179,8,[9677915644],0⟩ (leaf 18848611 13 61179048047660319091) (.n ⟨18918001,9,[38744066047],383⟩ .x (leaf 18918973 8 495))) (.n ⟨18968437,6,[2427959935],0⟩ (tip ⟨18957823,15,[2484839776255],4210475379⟩) (branch 18968461 5 1653 .x (.n ⟨18986881,5,[607580190],0⟩ (leaf 18969841 1 0) (leaf 19127851 2 0))))))) (branch 19293037 19 973 (.n ⟨19142329,9,[153138628,612554527],0⟩ .x (branch 19175377 10 0 (branch 19168543 19 96378372545 (.n ⟨19164577,1,[153316615],0⟩ (leaf 19164283 1 0) (branch 19164583 6 43633 .x (leaf 19168393 1 0))) (leaf 19168609 4 0)) (leaf 19239103 1 0))) (.n ⟨19569607,8,[156556854],631⟩ (.n ⟨19390741,6,[2482014844],343⟩ (.n ⟨19390549,7,[620497564],6641⟩ (branch 19390321 4 229 (tip ⟨19358737,2,[154869894],0⟩) .x) (leaf 19390579 6 0)) (.n ⟨19468591,10,[9967918591],4453⟩ (branch 19468493 9 5261796443 (branch 19398619 3 0 .x (leaf 19450447 5 3827)) .x) (branch 19515733 2 0 (leaf 19510681 6 1655) (leaf 19550743 9 1365)))) (branch 19621303 2 0 (branch 19587517 6 3852137 (branch 19574383 6 0 .x (leaf 19581151 7 466960879)) (.n ⟨19609861,7,[156878884],373⟩ .x (leaf 19614487 9 0))) (.n ⟨19650649,15,[2515283068],0⟩ .x (leaf 19650751 11 16732151)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab164 : GoodTree := GoodTree.mk (branch 19870153 16 2781 (.n ⟨19764883,16,[632476255],2673657557⟩ (.n ⟨19728433,18,[161615323134],46163⟩ .x (tip ⟨19736671,10,[157893367],235⟩)) (branch 19800073 6 0 (.n ⟨19791721,9,[2533340287,10133361148],111345⟩ (branch 19788247 14 0 (leaf 19779457 1 0) .x) .x) (.n ⟨19800247,8,[158401974],0⟩ .x (leaf 19840951 5 8110435)))) (.n ⟨19919761,14,[159358087,10198917628],2925569499⟩ (.n ⟨19886533,13,[10181904895],0⟩ .x (leaf 19902767 4 997413571)) (tip ⟨19920493,14,[637455775,10199292414],795263⟩))) (by decide +kernel)

private def tab162 : GoodTree := GoodTree.join ⟨19726561,7,[157812487,2524999807],0⟩ tab163 tab164 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab165 : GoodTree := GoodTree.mk (branch 20707327 20 4051 (.n ⟨20578147,21,[42144045055,172622008549375],497⟩ (.n ⟨19945085,13,[319121356,20423767039],2388779087⟩ (branch 19930051 5 237 (leaf 19926241 6 0) (branch 19934917 13 0 (branch 19931449 5 241 (tip ⟨19930657,1,[159445255],0⟩) .x) .x)) (branch 20417503 15 241 (tip ⟨20343241,16,[666607321084],12566851⟩) .x)) (branch 20706769 12 2064893405 (branch 20693887 14 0 (leaf 20653207 4 0) .x) (leaf 20706823 15 0))) (.n ⟨20882083,14,[668226655],129001⟩ (branch 20778721 16 14041429 (.n ⟨20709217,16,[2650779775],0⟩ .x (.n ⟨20719415,11,[331510638,5304170238,21216680958],59859⟩ (leaf 20713183 10 0) .x)) (.n ⟨20856223,17,[170854178815],10046575⟩ (branch 20853013 9 3525 (.n ⟨20806663,15,[665813215],4815⟩ (leaf 20805013 4 1351) (tip ⟨20852287,3,[166818295],0⟩)) .x) (branch 20857819 2 0 .x (leaf 20859931 1 0)))) (.n ⟨20971355,17,[85898670078,343594680316,5497514885118],29049069⟩ (branch 20946943 20 0 (branch 20891119 10 343 (leaf 20882479 15 237) (leaf 20944387 7 0)) (leaf 20968879 15 3019)) (.n ⟨21055009,6,[168440068,2695041151],25677⟩ .x (.n ⟨21173431,7,[169387447,677549788],0⟩ (leaf 21170617 1 0) (branch 21173471 10 66797927 .x (tip ⟨21175507,1,[169404055],0⟩))))))) (by decide +kernel)

private def tab161 : GoodTree := GoodTree.join ⟨19922887,16,[652833161214],867⟩ tab162 tab165 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab168 : GoodTree := GoodTree.mk (.n ⟨21674311,10,[11097247231],0⟩ (branch 21487573 9 0 (.n ⟨21486463,18,[687566814],45531⟩ (branch 21318727 13 7774126535 .x (branch 21484993 10 0 (leaf 21341623 5 0) .x)) .x) (.n ⟨21674083,8,[693570655],0⟩ (.n ⟨21510673,5,[688341535],0⟩ (branch 21500719 2 0 .x (tip ⟨21505291,3,[172042324],349⟩)) (branch 21663787 5 737 (leaf 21540979 3 4289) (leaf 21665311 1 0))) .x)) (branch 21887497 23 887 (.n ⟨21734521,10,[695504668],0⟩ .x (branch 21830401 6 75384567 (branch 21751417 4 0 (leaf 21751273 6 0) .x) (branch 21839743 8 26829 (branch 21835873 5 721 (tip ⟨21831583,6,[698610655],0⟩) .x) .x))) (branch 22219769 8 159169 (.n ⟨21922687,11,[2806103934],5583⟩ (tip ⟨21922183,13,[179586523135],0⟩) (branch 22041931 9 3788237 (branch 21940853 6 0 .x (tip ⟨21988051,7,[2814470524],0⟩)) (branch 22083763 14 0 (leaf 22083757 12 0) (tip ⟨22150831,4,[177206644],0⟩)))) (.n ⟨22220449,5,[2844217468],0⟩ .x (leaf 22220809 1 0))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab169 : GoodTree := GoodTree.mk (.n ⟨22368223,30,[11452530175,2931847725054],4435653582227316392177⟩ (branch 22325237 18 0 (tip ⟨22251253,11,[712040094],0⟩) (.n ⟨22339327,17,[178714614],0⟩ .x (branch 22343653 10 505364835 (leaf 22342133 1 0) (tip ⟨22357549,21,[187548714401788],2001173179450065⟩)))) (.n ⟨22368253,17,[2931851657215],1511⟩ .x (branch 22433407 6 0 (branch 22395463 5 4601 (.n ⟨22389727,7,[179117814,2865885055],0⟩ .x (branch 22391707 1 237 .x (tip ⟨22395217,3,[179161735],0⟩))) (.n ⟨22422739,7,[179381910,717527647],0⟩ (leaf 22395763 1 0) (leaf 22423693 4 0))) (.n ⟨22448623,16,[11493694975],0⟩ .x (.n ⟨22493641,15,[719796510,46066976767],48279978264147⟩ (tip ⟨22490761,14,[184244314108],0⟩) .x))))) (by decide +kernel)

private def tab167 : GoodTree := GoodTree.join ⟨22244269,9,[],91636479⟩ tab168 tab169 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab170 : GoodTree := GoodTree.mk (branch 22544341 22 201989315391964135 .x (branch 23065723 15 2665 (.n ⟨22699381,6,[181595047,726380191],1735⟩ (branch 22645477 6 837 (.n ⟨22644845,13,[5797080316],8281151226599⟩ (tip ⟨22621801,4,[723897628],0⟩) .x) (.n ⟨22646713,12,[185521872895],0⟩ .x (tip ⟨22648393,9,[724748574,11595977214],0⟩))) (branch 22884257 12 159134016589 (.n ⟨22704559,8,[2906183550],0⟩ .x (leaf 22735003 3 0)) .x)) (.n ⟨23118953,6,[369903244],721⟩ (.n ⟨23065823,9,[369053164,5904850684],0⟩ .x (leaf 23097407 8 3687)) (.n ⟨23585857,13,[188686854],44101⟩ (branch 23416423 16 631 (tip ⟨23201767,9,[2969826175],0⟩) (.n ⟨23416681,10,[2997335167],1233⟩ .x (leaf 23483491 3 241))) (tip ⟨23598271,9,[755144668],0⟩))))) (by decide +kernel)

private def tab166 : GoodTree := GoodTree.join ⟨22541503,23,[],126835⟩ tab167 tab170 (by decide +kernel)

private def tab160 : GoodTree := GoodTree.join ⟨21318601,10,[170548807],26231641⟩ tab161 tab166 (by decide +kernel)

private def tab154 : GoodTree := GoodTree.join ⟨18559673,17,[296954767],52746153710169370278936959⟩ tab155 tab160 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab175 : GoodTree := GoodTree.mk (branch 24229441 9 427254379319256000546805 (.n ⟨24138733,14,[197744500735],495⟩ (branch 23865343 10 0 (.n ⟨23820967,19,[190567734,780565446655],309721⟩ (branch 23666899 3 26449 (.n ⟨23635081,4,[189080644],0⟩ (tip ⟨23629747,5,[189037975],0⟩) .x) (.n ⟨23811481,7,[190491847,12191478270],0⟩ .x (tip ⟨23815807,5,[3048423295],0⟩))) .x) (leaf 24138727 15 331)) (branch 24179149 10 0 (.n ⟨24149213,9,[6182198524],1477⟩ .x (tip ⟨24149221,8,[193193764,3091100284],0⟩)) .x)) (.n ⟨25682407,14,[52597569535],24697⟩ (.n ⟨25480327,11,[203842614],0⟩ (.n ⟨24417371,9,[390677934],1365⟩ (branch 24374933 9 468864365 (leaf 24374767 8 0) .x) (leaf 24510431 3 0)) (.n ⟨25521031,9,[816672988],0⟩ (tip ⟨25480813,9,[13046176255],0⟩) (tip ⟨25680481,15,[13148406268,210374500348,841498001404],2281⟩))) (.n ⟨25780339,12,[3299883391],14954838995⟩ (branch 25727533 5 0 (branch 25703113 11 4973 .x (leaf 25721881 1 0)) (.n ⟨25772743,10,[13195644414],0⟩ (leaf 25729057 2 0) (tip ⟨25774201,6,[206193604],323⟩))) (.n ⟨25930099,16,[207440791,829763164],940260113924847⟩ (branch 25925551 10 359 .x (leaf 25926541 10 5587399)) (branch 25931743 9 30557 .x (leaf 25932797 1 0)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab176 : GoodTree := GoodTree.mk (.n ⟨26527933,13,[217316827134],3099149387⟩ (branch 26472413 10 583 (branch 26304113 3 0 (branch 25985023 11 106739 (leaf 25954441 5 0) (branch 26156953 9 6751 (.n ⟨26067007,14,[854163685375],1147⟩ (tip ⟨26062171,1,[208497364],0⟩) .x) (.n ⟨26174941,4,[209399527],3793⟩ .x (leaf 26186833 4 0)))) (.n ⟨26384371,15,[211074967,844299871,216140767230],187708849864939⟩ (branch 26327293 1 0 (leaf 26319439 1 229) (leaf 26350657 5 0)) .x)) (branch 26521153 10 1871 (.n ⟨26520019,14,[869007982588],7136383680843⟩ (tip ⟨26518957,5,[3394426494],0⟩) .x) (branch 26523697 8 0 .x (leaf 26527523 6 0)))) (.n ⟨26788351,19,[13715635708,54862542844],6781⟩ (branch 26537983 16 3157606631 (branch 26531087 8 343 (leaf 26527951 10 255) .x) (branch 26771593 9 79957 (branch 26766511 6 0 (leaf 26557459 4 2627) .x) (leaf 26781217 4 1619))) .x)) (by decide +kernel)

private def tab174 : GoodTree := GoodTree.join ⟨25951711,20,[],1882044252531⟩ tab175 tab176 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab177 : GoodTree := GoodTree.mk (branch 27382513 9 0 (branch 27045031 7 12561442882003 (branch 26853667 15 0 (leaf 26800309 10 3752177) (branch 26997433 9 329 (.n ⟨26886193,11,[860358174,220251693054],0⟩ .x (leaf 26886229 8 0)) (leaf 27038491 9 597))) (branch 27241603 14 633 (.n ⟨27192721,9,[870167070],0⟩ (.n ⟨27046681,9,[3461975167],0⟩ .x (leaf 27159823 2 0)) (tip ⟨27207983,8,[6965243647],20629327⟩)) (.n ⟨27259609,19,[55827679231],94758978385357752424286811⟩ (tip ⟨27257983,14,[223297396734],5063⟩) (tip ⟨27348991,16,[875167711],74503747⟩)))) (branch 27641569 11 14434541 (branch 27393839 10 0 (tip ⟨27388993,8,[876447775],229⟩) (.n ⟨27436021,15,[3511810684],845⟩ .x (branch 27456283 6 0 (branch 27450403 7 0 (leaf 27446161 1 0) (leaf 27451111 6 845)) (leaf 27606751 11 43077)))) (branch 27923617 7 0 (.n ⟨27922093,8,[14296111615],721⟩ (branch 27824827 8 0 (.n ⟨27768983,5,[444303727],0⟩ .x (leaf 27803071 4 241)) .x) .x) (.n ⟨28143487,17,[14755292512254],5583⟩ (branch 28032583 6 0 (branch 27955205 8 2935800523 (leaf 27923743 6 0) (leaf 28025551 1 323)) (leaf 28045561 9 5718783)) (leaf 28143613 21 3449))))) (by decide +kernel)

private def tab173 : GoodTree := GoodTree.join ⟨26789761,16,[],712086622729278877516667⟩ tab174 tab177 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab180 : GoodTree := GoodTree.mk (.n ⟨28547401,27,[3654067324,957891825631228],1749⟩ (.n ⟨28305661,11,[57969993724],1021⟩ (.n ⟨28231927,13,[925103783934],96466157805⟩ (.n ⟨28231369,10,[903403807,3613615230],17973743⟩ (tip ⟨28175101,6,[225400807],0⟩) .x) (.n ⟨28265569,8,[904498207],0⟩ (leaf 28251169 11 6079941) (.n ⟨28300807,3,[226406455],0⟩ (leaf 28265983 7 0) (leaf 28300933 9 975)))) (.n ⟨28317943,10,[906174174,14498786814],0⟩ (tip ⟨28317523,21,[14498571774,231977148414],191350424229185⟩) (branch 28359481 13 2784124785082959 (tip ⟨28325191,4,[906406110],0⟩) (.n ⟨28539979,9,[913279327,14612469247],0⟩ (.n ⟨28359607,5,[226876854],0⟩ .x (branch 28453969 2 0 .x (leaf 28519321 1 0))) .x)))) (.n ⟨28664749,11,[229317988],9880049⟩ (tip ⟨28571833,11,[914298655],4178155⟩) (.n ⟨28677289,7,[917673244],231⟩ (leaf 28664767 13 155995) (branch 28806739 4 0 (branch 28677307 14 2931 .x (leaf 28677541 3 27093)) (leaf 28856893 7 0))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab181 : GoodTree := GoodTree.mk (branch 31733293 16 43763 (branch 29496013 7 0 (.n ⟨28934743,15,[925911774,3792534634495],90983⟩ (tip ⟨28927621,14,[231420964],10339019⟩) (.n ⟨29178841,6,[233430727],0⟩ (.n ⟨29129791,10,[932153311],8110311⟩ (branch 29127379 6 0 (leaf 28951471 4 0) .x) (leaf 29167459 2 2379)) (branch 29404303 5 0 (tip ⟨29404273,7,[940936735],0⟩) (leaf 29461063 3 0)))) (branch 31715329 19 228339064983775 (branch 31331437 14 597 (.n ⟨30797677,9,[3942102655],7167⟩ (branch 29496079 5 0 .x (branch 30742729 1 0 .x (tip ⟨30793927,2,[246351414],0⟩))) (branch 30984769 8 1233 (leaf 30804877 6 0) (branch 31086679 2 0 (leaf 30984871 4 31485) .x))) (.n ⟨31344223,7,[16048242175],0⟩ .x (leaf 31705021 4 2511))) .x)) (.n ⟨31810579,16,[1042369052668],123622105⟩ (.n ⟨31734403,19,[66551866720255],0⟩ .x (leaf 31804903 6 737)) (.n ⟨31977481,14,[4093117564,261959524350],365275670013⟩ (.n ⟨31975711,16,[16371564030],687292671⟩ (.n ⟨31959331,14,[255674647,4090794367,261810839548,1047243358207],0⟩ (.n ⟨31822543,4,[1018321374],0⟩ (leaf 31811149 1 7897) (tip ⟨31822621,6,[4073295484],0⟩)) .x) .x) .x))) (by decide +kernel)

private def tab179 : GoodTree := GoodTree.join ⟨28891379,12,[],15823073737⟩ tab180 tab181 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab182 : GoodTree := GoodTree.mk (.n ⟨32251777,15,[1056826228734],751⟩ (branch 31981567 20 0 .x (.n ⟨32102533,15,[262983950334],44483⟩ (.n ⟨32059141,8,[1025892510],5335⟩ (.n ⟨32058319,18,[262621749244],9882577⟩ (leaf 32057617 4 0) .x) (tip ⟨32064079,10,[256512630,4104202108],145647⟩)) (.n ⟨32243773,19,[16508811774,4226255814654],736743⟩ (tip ⟨32121853,16,[263142219774],229⟩) (leaf 32247967 12 235)))) (branch 32505727 21 30327 (branch 32493697 7 341 (branch 32251903 16 950036813 .x (branch 32319871 11 8075576492869 .x (leaf 32374537 4 0))) (tip ⟨32501857,13,[260014854],26236017⟩)) (.n ⟨33118051,8,[264944404],0⟩ (branch 32505763 9 0 .x (leaf 32505793 17 3213289350938879)) (branch 33201499 13 86729343951 (branch 33150937 9 0 (tip ⟨33150577,13,[265204614,1086278107134],4211⟩) .x) (leaf 33201991 5 1312113253))))) (by decide +kernel)

private def tab178 : GoodTree := GoodTree.join ⟨31981507,14,[4093632895],25315⟩ tab179 tab182 (by decide +kernel)

private def tab172 : GoodTree := GoodTree.join ⟨28147711,12,[900726748,3602907007,57646512124],0⟩ tab173 tab178 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab184 : GoodTree := GoodTree.mk (branch 33548287 26 73856673646117734317212493 (branch 33292033 22 355 .x (branch 33394369 18 238575 (.n ⟨33329179,7,[266633428],1217⟩ (.n ⟨33327103,13,[17063476735],0⟩ (leaf 33304501 6 485) (leaf 33329143 9 0)) (.n ⟨33373441,8,[266987524,17087201788],25053505⟩ (tip ⟨33333247,8,[266665975],0⟩) (tip ⟨33376411,5,[1068045150],3955297⟩))) (.n ⟨33445801,6,[1070265630],1099⟩ (tip ⟨33411121,15,[68425975807,4379262451708],3395⟩) (.n ⟨33522031,6,[1072704988],0⟩ (branch 33445897 10 32239 .x (tip ⟨33476617,2,[267812935],0⟩)) (tip ⟨33528889,7,[1072924444],1241⟩))))) .x) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab185 : GoodTree := GoodTree.mk (.n ⟨34851721,13,[278813764,1115255071],13849181⟩ (branch 34029367 6 0 (.n ⟨33704071,20,[1078530270,69025937407,4417659994108],602112442817⟩ (.n ⟨33652723,18,[1076887134],2021⟩ (.n ⟨33636223,9,[17221746175],329⟩ (branch 33627397 8 479 .x (tip ⟨33632503,13,[1076240095],323⟩)) (leaf 33648589 13 3785585)) (tip ⟨33663169,6,[4308885631],0⟩)) (.n ⟨33710059,9,[269680471],5620167⟩ (.n ⟨33708931,10,[4314743167],837⟩ (leaf 33705965 5 9552969) .x) (.n ⟨33858469,10,[270867748,17335536127],241⟩ (.n ⟨33783943,8,[1081086174],0⟩ (leaf 33723289 3 0) (leaf 33855391 7 3466619621)) (branch 34029031 6 2102936699 (leaf 33994273 1 0) .x)))) (branch 34333483 7 0 (.n ⟨34326091,16,[1098434911],31146213⟩ (branch 34141663 6 0 (branch 34107247 9 43270877 (leaf 34029433 12 62459) .x) (.n ⟨34144357,14,[69927643134],1271⟩ .x (leaf 34300129 4 449))) .x) (.n ⟨34581571,2,[276652564],0⟩ (branch 34510639 8 2931 .x (.n ⟨34579009,7,[4426113150],16368205⟩ (branch 34532863 9 6387 (leaf 34510681 8 637) (tip ⟨34575349,8,[1106411164],969⟩)) (tip ⟨34581529,14,[4426435711,17705742844],239181807845⟩))) (.n ⟨34644571,13,[283808325630],6127738361⟩ (branch 34642933 6 41695 (branch 34642219 4 455 .x (tip ⟨34642261,5,[1108552350],5392357⟩)) (branch 34644541 9 0 (leaf 34644523 8 57823) .x)) (branch 34654453 6 0 .x (branch 34663723 5 0 .x (leaf 34845337 5 0))))))) (.n ⟨35104483,19,[17973495295],467⟩ (.n ⟨34851847,21,[278814774,71376582654],179689⟩ .x (.n ⟨34905529,16,[279244228,285946093567],0⟩ (leaf 34894729 2 0) (branch 35014535 11 85477365 (leaf 34910971 3 0) .x))) (leaf 35120863 14 0))) (by decide +kernel)

private def tab183 : GoodTree := GoodTree.join ⟨33554167,30,[4294933374],294515⟩ tab184 tab185 (by decide +kernel)

private def tab171 : GoodTree := GoodTree.join ⟨33288097,16,[],507⟩ tab172 tab183 (by decide +kernel)

private def tab153 : GoodTree := GoodTree.join ⟨23600377,14,[188803015],0⟩ tab154 tab171 (by decide +kernel)

private def tab113 : GoodTree := GoodTree.join ⟨16646017,24,[133168135,34091042815],0⟩ tab114 tab153 (by decide +kernel)

private def tab75 : GoodTree := GoodTree.join ⟨5194681,22,[41557444],479⟩ tab76 tab113 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab192 : GoodTree := GoodTree.mk (.n ⟨35446783,20,[18148752895],0⟩ (.n ⟨35127229,20,[4496285308,71940564988,287762259964,4604196159484],3618635⟩ .x (branch 35442457 15 845 (branch 35229181 5 0 (branch 35212813 8 0 (branch 35207197 8 0 .x (tip ⟨35208799,3,[1126681567],0⟩)) (tip ⟨35213113,8,[18029113855],637⟩)) (.n ⟨35290235,8,[36137200638],1239⟩ (leaf 35290117 5 0) .x)) .x)) .x) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab194 : GoodTree := GoodTree.mk (.n ⟨37464053,10,[9590797564],0⟩ (.n ⟨36293281,14,[290346247],577⟩ (branch 36238303 14 25445 (.n ⟨35729347,9,[285834775],29553⟩ (branch 35683573 5 355 (.n ⟨35656181,10,[570498894,146047717375],0⟩ (leaf 35656063 9 0) .x) (tip ⟨35705251,12,[18281088508],2043⟩)) (.n ⟨35955097,8,[4602252414],0⟩ .x (branch 35998903 8 0 (tip ⟨35965849,7,[287726788,18414514687],1345⟩) .x))) (.n ⟨36277939,10,[290223508,1160894047,4643576188],453⟩ (branch 36277537 4 0 (leaf 36239713 3 4813) .x) .x)) (branch 37125967 13 0 (branch 36833291 6 41845 (.n ⟨36612607,12,[292900854],404703587⟩ (leaf 36341773 4 1021) (tip ⟨36630109,9,[18754615807],1815432773975⟩)) (.n ⟨36835969,6,[1178751007],1217⟩ .x (leaf 36895057 5 5459))) (.n ⟨37412863,13,[19155385855],4701⟩ (.n ⟨37408297,6,[4788262014],28659⟩ (leaf 37128577 4 24825) .x) (leaf 37463347 4 7495)))) (branch 37929349 3 0 (.n ⟨37486591,18,[299892727,1199570911],5001396479⟩ (.n ⟨37481873,4,[2398839868],0⟩ (tip ⟨37464061,12,[306905587708],60671091⟩) .x) (branch 37744421 8 0 (tip ⟨37686361,8,[301490887,19295416830],2627⟩) .x)) (branch 38051689 8 2559 (branch 37983037 5 4184547 (branch 37936621 9 12503873 (.n ⟨37929391,1,[303435124],0⟩ .x (leaf 37933243 1 0)) (branch 37936879 7 1995 .x (branch 37976203 2 0 (tip ⟨37941097,1,[303528775],0⟩) .x))) (branch 37983103 17 0 (tip ⟨37983061,7,[1215457950],0⟩) (leaf 38046787 3 1519))) (branch 38268133 5 0 (.n ⟨38204521,8,[305636167,19560714750],0⟩ (tip ⟨38073229,7,[19493493247],1749⟩) (leaf 38255683 1 0)) (tip ⟨38272951,5,[4898937727],0⟩))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab195 : GoodTree := GoodTree.mk (.n ⟨39518491,4,[316147924,1264591711],0⟩ (.n ⟨38700301,8,[309602407],20334913⟩ (branch 38505463 15 27893 (.n ⟨38333941,8,[1226686108],323⟩ (.n ⟨38284657,13,[306277255],42227⟩ .x (branch 38325187 2 0 .x (tip ⟨38328463,6,[1226510814],0⟩))) (.n ⟨38407213,9,[1229030814],455⟩ (.n ⟨38338537,5,[4907332735],0⟩ .x (leaf 38346601 2 0)) (leaf 38478079 4 12010085))) (branch 38561773 8 3271 .x (tip ⟨38590957,8,[308727654,4939642495],0⟩))) (branch 39219043 1 0 (branch 39033601 3 414762479 (.n ⟨38937041,8,[622992654,9967882494],0⟩ (.n ⟨38702599,14,[309620788],987710941⟩ .x (leaf 38797201 1 0)) (branch 38994461 4 0 (leaf 38937173 5 0) (tip ⟨39019831,6,[1248634588],3277⟩))) (branch 39201899 3 0 (.n ⟨39161767,17,[20532044496894],601⟩ (leaf 39139213 13 3321) .x) .x)) (.n ⟨39454417,7,[315635334],0⟩ (branch 39242593 1 0 (.n ⟨39219721,8,[313757767,1255031068],891⟩ .x (leaf 39242489 3 0)) (.n ⟨39298523,6,[628776364],5099⟩ .x (tip ⟨39453121,10,[5049999487],0⟩))) (.n ⟨39477169,8,[5053077630],1511⟩ (branch 39472429 1 1879 .x (leaf 39473341 6 1345)) .x)))) (.n ⟨39839521,12,[326365356031],371⟩ (.n ⟨39527353,13,[323808075774],603⟩ .x (.n ⟨39600493,15,[1267215774],0⟩ (branch 39570721 4 0 .x (leaf 39578761 3 114315333)) (branch 39681917 7 1316603385 (leaf 39681653 4 0) .x))) (.n ⟨39840967,18,[5099643774,81594300414,1305508806655],25051367⟩ .x (leaf 39845731 6 6521)))) (by decide +kernel)

private def tab193 : GoodTree := GoodTree.join ⟨38273023,14,[],229⟩ tab194 tab195 (by decide +kernel)

private def tab191 : GoodTree := GoodTree.join ⟨35520241,15,[18186363388],123048560411339⟩ tab192 tab193 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab198 : GoodTree := GoodTree.mk (.n ⟨41418673,14,[1325397535,21206360574],5⟩ (branch 41143393 14 0 (.n ⟨40704007,7,[325632055],0⟩ (branch 39847459 8 7176547282141555 .x (branch 39870307 15 24888443 (leaf 39848287 8 0) (branch 40122133 1 0 (branch 40046497 1 1011 .x (leaf 40077959 1 0)) (leaf 40124347 2 0)))) (branch 41025223 7 0 (tip ⟨41002589,10,[2624165695],591⟩) .x)) (.n ⟨41413459,14,[21203691007,1357036224511],26061⟩ (branch 41151427 3 1511 .x (branch 41308801 1 0 .x (leaf 41387623 5 383))) (leaf 41413663 16 0))) (.n ⟨41747821,13,[1335930271,21374884351],1536672593⟩ (branch 41712277 8 0 .x (leaf 41713663 11 78533)) (branch 41880583 8 43609 (tip ⟨41803147,5,[334425174,5350802814],0⟩) (.n ⟨41937919,10,[85888858111],330996793693⟩ (leaf 41886217 3 455) .x)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab200 : GoodTree := GoodTree.mk (.n ⟨42729277,10,[341834215,87509559294],0⟩ (branch 42346861 6 0 (.n ⟨42108793,10,[1347481374],123095⟩ (.n ⟨42092983,16,[1346975454],969⟩ .x (leaf 42102157 4 0)) (.n ⟨42336247,12,[86704633855],0⟩ (.n ⟨42109063,15,[21559840254],323⟩ .x (branch 42335933 3 0 (leaf 42110017 6 70762861) .x)) (branch 42346789 3 0 (leaf 42341519 1 0) .x))) (.n ⟨42639361,14,[1364459548],0⟩ (.n ⟨42631741,4,[1364215710],1755⟩ .x (tip ⟨42637201,9,[5457561724],2103473907⟩)) (.n ⟨42639427,9,[5457846655,87325546495],0⟩ .x (tip ⟨42680419,6,[341443348],343⟩)))) (.n ⟨43325119,12,[1386403807],6111563⟩ (.n ⟨43079597,15,[44113507327,176454029310,2823264468991],1021⟩ (.n ⟨42967423,9,[21999320575],0⟩ (branch 42967363 6 0 (branch 42740707 2 373 .x (leaf 42764257 1 0)) .x) (branch 43077247 7 0 (leaf 43010269 1 0) (tip ⟨43078099,7,[344624790],144243⟩))) (branch 43084411 13 0 (branch 43080733 4 45525 .x (leaf 43080739 3 7460945)) (tip ⟨43084567,5,[5514824574],235⟩))) (.n ⟨43663189,11,[22355552764],1139⟩ (branch 43655299 7 973 (branch 43477453 3 991 (branch 43354963 1 0 (leaf 43348309 1 0) (tip ⟨43412791,3,[347302327,1389209308],0⟩)) (leaf 43566079 5 0)) .x) (leaf 43729783 8 0)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab201 : GoodTree := GoodTree.mk (.n ⟨44329477,15,[90786768895],115294591⟩ (.n ⟨44086369,4,[1410763807],0⟩ (branch 43952117 15 160266247875 (tip ⟨43908785,10,[702540556],91636207⟩) (.n ⟨44083853,8,[11285466367],31573⟩ (.n ⟨43966543,4,[1406929374],0⟩ .x (leaf 43966603 10 28925)) (leaf 44083933 5 0))) (.n ⟨44121787,6,[5647588734],0⟩ (branch 44087087 6 2285453549 .x (tip ⟨44121523,3,[1411888734],0⟩)) (branch 44141009 6 0 .x (leaf 44160313 1 0)))) (.n ⟨44678611,17,[91501795327,1464028725244],100436910599901⟩ (.n ⟨44678527,19,[91501623295],7869703498817⟩ (.n ⟨44439527,10,[711032431,2844129727],0⟩ (leaf 44346241 2 1015) (branch 44507177 5 14436349 (leaf 44441491 4 0) .x)) .x) (branch 44695211 5 235 (leaf 44678653 15 6629) .x))) (by decide +kernel)

private def tab199 : GoodTree := GoodTree.join ⟨43879187,4,[],0⟩ tab200 tab201 (by decide +kernel)

private def tab197 : GoodTree := GoodTree.join ⟨42075331,14,[],12582470489⟩ tab198 tab199 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab202 : GoodTree := GoodTree.mk (branch 45083263 20 995836135 (.n ⟨45075073,23,[23078437374],3551⟩ (branch 44731051 9 69190099 .x (branch 44782651 8 0 (.n ⟨44781619,5,[358252950,5732047228],0⟩ (leaf 44779453 12 22235627) .x) (branch 44867017 7 2943 (branch 44791123 15 11235672319 .x (tip ⟨44845477,6,[5740221054],0⟩)) (branch 44934643 6 0 (leaf 44867497 2 0) (leaf 44966569 3 0))))) (leaf 45083221 19 3874843535233241)) (leaf 45088639 21 22626545)) (by decide +kernel)

private def tab196 : GoodTree := GoodTree.join ⟨44728351,18,[],32335⟩ tab197 tab202 (by decide +kernel)

private def tab190 : GoodTree := GoodTree.join ⟨39845887,26,[20890720403454],526074097⟩ tab191 tab196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab206 : GoodTree := GoodTree.mk (.n ⟨46137211,21,[369097684,377956032510],85737727⟩ (leaf 46136981 14 172129) (.n ⟨46825027,11,[5993603455],0⟩ (branch 46768801 12 0 (.n ⟨46601971,5,[1491263068,5965052287],0⟩ (branch 46237697 2 0 .x (branch 46451521 1 0 .x (leaf 46452923 1 0))) .x) (tip ⟨46768831,9,[95782565887],0⟩)) (.n ⟨47171713,21,[24151917054],229⟩ (tip ⟨46833469,7,[1498671007],0⟩) (tip ⟨47193661,10,[1510197148,6040788607],0⟩)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab208 : GoodTree := GoodTree.mk (.n ⟨50901727,14,[407213815],349⟩ (.n ⟨48750581,11,[780009295,199682379775],0⟩ (branch 47641933 10 49103 (branch 47314153 7 507 (branch 47313037 2 0 .x (leaf 47313313 1 0)) (.n ⟨47314303,11,[24224923134],341⟩ .x (leaf 47631607 7 0))) (branch 47921291 8 231 .x (.n ⟨48298441,10,[386387527,24728801790,98915207164],30023⟩ (leaf 48291121 3 715) (leaf 48744641 7 0)))) (branch 48831761 15 0 .x (leaf 48889483 2 0))) (branch 51470233 9 0 (.n ⟨50963449,12,[6523321468],130643⟩ (leaf 50960653 9 7785) (.n ⟨51454939,12,[1646558044,6586232191,421518860287],371⟩ (leaf 51040111 2 44025) (leaf 51464053 2 0))) (.n ⟨51860197,8,[6638105214],0⟩ (.n ⟨51562381,5,[6599984767],355⟩ (leaf 51546463 13 0) (branch 51857221 3 0 (branch 51564031 5 29127 .x (leaf 51856873 4 81659)) .x)) (.n ⟨51901471,7,[1660847070],0⟩ (leaf 51892327 4 0) .x)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab209 : GoodTree := GoodTree.mk (branch 52377817 13 50753615773937 (branch 52304533 4 0 (branch 51963643 14 0 (.n ⟨51943411,9,[415547284,1662189148],309603⟩ (leaf 51937153 8 56054473) .x) (tip ⟨52230049,11,[427868561407],24694015⟩)) (.n ⟨52313803,16,[428554674175],737⟩ (leaf 52310143 15 837) (leaf 52314103 8 44001))) (branch 52606829 4 0 (branch 52522909 9 800243953 (.n ⟨52522891,8,[420183124],5345⟩ (.n ⟨52377847,8,[6704364415],0⟩ .x (tip ⟨52435777,1,[419486214],0⟩)) .x) (branch 52541119 7 4741756135 (leaf 52531391 6 175041) (leaf 52541431 8 5423427))) (.n ⟨52629721,8,[1684151070],75077⟩ (.n ⟨52625371,6,[6736047484],383⟩ .x (leaf 52625407 10 0)) (.n ⟨52661281,14,[26962575868],9650411⟩ (leaf 52632991 1 1003) .x)))) (by decide +kernel)

private def tab207 : GoodTree := GoodTree.join ⟨51902401,3,[415219204],0⟩ tab208 tab209 (by decide +kernel)

private def tab205 : GoodTree := GoodTree.join ⟨47200753,18,[6186697097215],0⟩ tab206 tab207 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab210 : GoodTree := GoodTree.mk (.n ⟨54001561,21,[432012487,28312370413564],757228126555029827⟩ (branch 53994763 21 3752319 (branch 53599219 9 31985 (.n ⟨53069489,8,[54343156734],0⟩ (branch 52945013 8 241 (tip ⟨52936483,10,[27103479295],6337⟩) .x) (branch 53184679 2 0 (branch 53075759 4 0 .x (branch 53114899 4 22135783 .x (leaf 53124481 9 2925))) (.n ⟨53598733,7,[1715159454],0⟩ (branch 53532979 3 3797 .x (branch 53560699 1 0 (leaf 53555683 1 0) (leaf 53593717 2 0))) .x))) (branch 53772283 9 0 (branch 53706847 7 0 (.n ⟨53599327,16,[1756342747135],5526060775⟩ .x (tip ⟨53603413,3,[1715309215],0⟩)) .x) (tip ⟨53772391,6,[6882866047],3525⟩))) (leaf 53995063 16 0)) (.n ⟨54001663,28,[113249695563775,28991922064326654],7418309⟩ .x (branch 54493183 19 7347352486259 (branch 54358921 11 8309755 (.n ⟨54073681,5,[1730357788],47319⟩ .x (leaf 54270529 9 70114735333346158315)) (branch 54385339 8 0 (tip ⟨54380707,7,[435045655],235⟩) (leaf 54484651 2 0))) .x))) (by decide +kernel)

private def tab204 : GoodTree := GoodTree.join ⟨52768741,18,[432281526270,27666017681407],102835470815⟩ tab205 tab210 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab213 : GoodTree := GoodTree.mk (.n ⟨55640833,15,[28488106494,7292955262974],507⟩ (branch 55104199 4 0 (.n ⟨54781397,14,[224384602111],135194590855653⟩ (branch 54781199 7 0 (branch 54761683 7 6783 (tip ⟨54691307,7,[14000974591],3785045⟩) .x) .x) (.n ⟨54913123,8,[28115518974],0⟩ (branch 54898909 4 10372063 .x (.n ⟨54900487,11,[7027262334],1003⟩ (leaf 54900427 2 0) .x)) (tip ⟨54913651,13,[1757236831],4523584975⟩))) (.n ⟨55216171,9,[441729364],715⟩ (.n ⟨55211599,11,[441692788],0⟩ (leaf 55106047 16 16239829) .x) (branch 55221589 5 1889 (leaf 55221553 5 6981) (branch 55537969 6 0 (tip ⟨55297441,4,[442379527],0⟩) (leaf 55605341 3 323))))) (branch 56280361 4 1345 (branch 55910353 7 0 (branch 55649611 12 64241710713683 (.n ⟨55641463,6,[1780526814],0⟩ .x (leaf 55646257 2 255)) (leaf 55904977 5 27367)) (.n ⟨56023129,20,[448185028],697471⟩ (leaf 55910419 6 0) (leaf 56063023 15 0))) (branch 56601487 3 0 (.n ⟨56590201,7,[7243545727],0⟩ (.n ⟨56463871,11,[451710967,28909501951],845⟩ (leaf 56350201 6 0) .x) .x) (branch 56881649 3 0 (branch 56634253 9 0 .x (tip ⟨56862499,4,[454899988],0⟩)) (tip ⟨56990281,11,[455922244,29179023868,116716095487,466864381948],0⟩))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab214 : GoodTree := GoodTree.mk (.n ⟨57614323,13,[1843658334],139597⟩ (.n ⟨57165553,13,[468300210174],25823⟩ (.n ⟨57045889,14,[29207495167],13304119537⟩ .x (.n ⟨57163807,7,[457310454,7316967295],0⟩ (.n ⟨57163081,1,[457304647],0⟩ .x (tip ⟨57163207,6,[457305655],0⟩)) .x)) (branch 57329479 14 343 (.n ⟨57269761,6,[458158084],0⟩ .x (branch 57312391 8 2769 .x (tip ⟨57328927,5,[7338102655],0⟩))) (branch 57329497 14 27515 .x (.n ⟨57354559,8,[458836470,1835345887],5423345⟩ (leaf 57354407 2 2663) .x)))) (branch 63463297 8 0 (.n ⟨58992155,7,[3775497916],2043⟩ (.n ⟨57877853,8,[926045647],3680531833⟩ (tip ⟨57855241,14,[462841924],1265746789⟩) (branch 58227289 2 0 (branch 57899963 2 0 (branch 57897481 1 0 .x (leaf 57898991 1 0)) (tip ⟨57912259,7,[463298070],241⟩)) (branch 58904641 3 0 (tip ⟨58250011,11,[29824005628],715⟩) .x))) (branch 63426721 7 1405 (branch 62171707 6 0 (branch 61958311 7 633 (branch 61484851 2 0 .x (leaf 61587949 5 0)) .x) .x) (leaf 63455677 3 2275))) (.n ⟨63465373,14,[2030891934],0⟩ (tip ⟨63463423,8,[2030829535],0⟩) (branch 63621031 9 0 (.n ⟨63528877,5,[508231014],0⟩ (.n ⟨63527413,7,[2032877215],155885⟩ (leaf 63521209 3 0) .x) (tip ⟨63609649,7,[8142035071],733298917⟩)) (branch 63621139 13 6495979439772107 .x (.n ⟨63645007,3,[509160054],0⟩ .x (tip ⟨63648559,1,[509188468],0⟩))))))) (by decide +kernel)

private def tab212 : GoodTree := GoodTree.join ⟨57042841,21,[116823738367,119627508088830],17630990062956495333⟩ tab213 tab214 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab215 : GoodTree := GoodTree.mk (branch 64639327 9 231 (.n ⟨63962953,14,[2046814495],0⟩ (branch 63955267 12 0 (.n ⟨63926143,13,[32730185214],0⟩ (leaf 63918661 7 241) .x) .x) (.n ⟨64121983,7,[2051903454],0⟩ (.n ⟨63963007,17,[511704054,8187264894],33598155797211⟩ .x (branch 63968767 11 5233 .x (branch 64117243 5 0 (leaf 64115131 1 979) (leaf 64117663 5 0)))) (.n ⟨64503427,12,[516027415],331⟩ (.n ⟨64134073,15,[8406181216255],61546940623⟩ (leaf 64128157 11 0) (branch 64487743 6 0 (leaf 64150357 4 1015) (leaf 64491997 3 329))) (leaf 64635181 3 0)))) (branch 64983427 12 28659 (.n ⟨64930057,3,[519440455],0⟩ (leaf 64710637 12 241) (branch 64946143 14 3757851091 .x (tip ⟨64979203,15,[8516954095614],589⟩))) (.n ⟨65011447,22,[8321465214,133143443455],0⟩ (.n ⟨65003683,13,[2080117854],229⟩ .x (tip ⟨65003713,13,[33281901055],423576543⟩)) (.n ⟨65718841,14,[525750727,2103002908,538368745468],435994853⟩ (.n ⟨65718817,7,[525750535],0⟩ (leaf 65705863 8 448774623) .x) (branch 66218209 3 0 (.n ⟨66032761,17,[8452193404],504513533⟩ (leaf 66025159 1 0) (branch 66032887 12 237 .x (branch 66144013 2 0 (leaf 66136711 5 455) .x))) (.n ⟨66223231,18,[8476573564,135625177084],10338793⟩ .x (tip ⟨66231391,11,[135641888764],0⟩))))))) (by decide +kernel)

private def tab211 : GoodTree := GoodTree.join ⟨63831577,15,[8170441855],7652061⟩ tab212 tab215 (by decide +kernel)

private def tab203 : GoodTree := GoodTree.join ⟨54525523,15,[1744816734],973⟩ tab204 tab211 (by decide +kernel)

private def tab189 : GoodTree := GoodTree.join ⟨46131667,19,[],13910357⟩ tab190 tab203 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab218 : GoodTree := GoodTree.mk (.n ⟨66584449,29,[2234203366227964],6111469⟩ (.n ⟨66576067,17,[8521736575],373⟩ (branch 66572383 17 165788089631103 (leaf 66301747 9 0) .x) .x) (branch 66893677 5 0 (.n ⟨66746881,6,[533975044],28426475⟩ (.n ⟨66658357,7,[533266855],4707⟩ (leaf 66596857 2 0) (branch 66664819 4 0 .x (leaf 66666493 7 6751))) (leaf 66883153 4 0)) (branch 66925153 6 0 .x (tip ⟨67057651,6,[2145844828],0⟩)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab221 : GoodTree := GoodTree.mk (branch 69021493 5 323 (.n ⟨67712371,4,[541698967],0⟩ (.n ⟨67674337,19,[8662315134,138597042174],1026939⟩ (.n ⟨67420117,11,[138076399615],0⟩ (.n ⟨67297177,7,[538377414],0⟩ (branch 67255117 4 0 (branch 67147567 3 0 .x (tip ⟨67254889,4,[538039111],453⟩)) (tip ⟨67272703,7,[34443623934],0⟩)) (leaf 67297243 4 483)) (leaf 67420159 6 0)) (tip ⟨67676017,5,[8662530175],0⟩)) (branch 68820721 14 3948903 (.n ⟨68618497,3,[548947974],0⟩ (branch 67960771 1 0 (.n ⟨67716937,10,[8667767935],4709⟩ .x (leaf 67925999 2 0)) (branch 68056873 2 0 (leaf 68033341 1 383) (tip ⟨68056903,7,[34845134335],0⟩))) (branch 68620303 4 0 .x (tip ⟨68812591,10,[550500727],0⟩))) (leaf 69017107 1 329))) (.n ⟨69703693,18,[35688290815],161267⟩ (branch 69697219 8 455 (branch 69308803 16 0 (branch 69264883 6 0 (branch 69079267 4 1759 .x (leaf 69159967 7 25823)) (leaf 69265561 1 43461)) (leaf 69687133 2 0)) (tip ⟨69703441,13,[557627527,2230510110,142752647167],627⟩)) (.n ⟨69908917,8,[8948341375],24819⟩ (branch 69811057 15 8012643 (leaf 69743893 4 0) (.n ⟨69821881,3,[558575044],0⟩ .x (leaf 69899911 1 0))) (branch 69909073 6 0 .x (leaf 70028435 3 0))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab222 : GoodTree := GoodTree.mk (.n ⟨70427473,6,[2253679135],0⟩ (tip ⟨70254391,16,[143880992767,9208383537148],258971208315503⟩) (.n ⟨70909411,10,[567275287,145222473727],162144014024933⟩ (branch 70880587 15 15978243695 (branch 70429003 3 0 (leaf 70427551 5 497) (branch 70580239 6 519487819 .x (leaf 70580479 5 869))) .x) (.n ⟨71310403,12,[2281932895,36510926334],2269⟩ (.n ⟨71032081,10,[568256644],5741⟩ .x (branch 71302607 10 52085327 (tip ⟨71167561,5,[569340487],485⟩) .x)) (.n ⟨71984743,12,[2303511775],123343⟩ (branch 71458693 12 993115 (.n ⟨71450093,6,[1143201487,4572805948],0⟩ .x (tip ⟨71458673,3,[1143338764],0⟩)) (.n ⟨71926447,6,[575411574],0⟩ (leaf 71926417 3 0) (tip ⟨71931697,7,[575453575],0⟩))) (leaf 71992363 3 0))))) (by decide +kernel)

private def tab220 : GoodTree := GoodTree.join ⟨70245949,17,[2247870367,575454814204],3395331057⟩ tab221 tab222 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab224 : GoodTree := GoodTree.mk (branch 73225213 9 0 (.n ⟨72484453,14,[2319502494],0⟩ (branch 71997721 9 3206588113 (leaf 71997697 12 583) (.n ⟨72476629,9,[579813031],0⟩ (.n ⟨72019541,2,[1152312655],0⟩ .x (leaf 72397291 3 31075)) .x)) (.n ⟨72551449,12,[580411591],1121597171286779⟩ (tip ⟨72546049,22,[9508755734527,152140091752447],11306369315029⟩) (.n ⟨72586561,21,[9291079807,9514065723391,152225051574271],61479738063⟩ (.n ⟨72564391,10,[9288242044,148611872764],0⟩ (leaf 72555877 7 2633) .x) (branch 72696727 13 33014387 (branch 72683497 3 0 .x (leaf 72683533 3 479)) (leaf 73074157 1 0))))) (.n ⟨73671811,12,[37719967228],425443795⟩ (.n ⟨73269247,13,[586153975,150055417854],0⟩ (leaf 73268689 9 0) (tip ⟨73667957,14,[1178687310],5713⟩)) (.n ⟨74342707,13,[594741655,2436061822975],449⟩ (branch 74161663 20 5365 (tip ⟨74153123,10,[4745799871],7456379⟩) (.n ⟨74238589,15,[593908708,152040630270],39273039⟩ .x (leaf 74238691 9 973))) (branch 74387329 3 0 (leaf 74342741 4 29763) (branch 74387443 6 0 .x (branch 74808403 4 30845 .x (leaf 74812027 6 2651))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab226 : GoodTree := GoodTree.mk (.n ⟨76395199,9,[2444646367],5888075⟩ (.n ⟨75397417,24,[9650869375],64338550909⟩ (.n ⟨74973041,7,[19193098494],0⟩ (branch 74964019 8 0 (tip ⟨74963603,3,[1199417644],0⟩) .x) (.n ⟨74973181,9,[9596567167,153545074684],0⟩ .x (branch 75372721 6 0 (tip ⟨75369841,2,[602958724],0⟩) .x))) (branch 75930733 9 29269 (.n ⟨75671521,3,[605372164],0⟩ (branch 75484513 3 1605 .x (tip ⟨75488171,6,[1207810735],0⟩)) (branch 75672007 11 1147 .x (leaf 75865627 1 0))) (leaf 76078567 12 118964461))) (.n ⟨76814299,12,[39328921087],24363463⟩ (.n ⟨76545829,16,[2449466527,10033014898684],1262371071⟩ (.n ⟨76409041,12,[39121428988],7848173⟩ (leaf 76398379 5 229) (leaf 76536631 6 0)) (branch 76640713 2 0 (.n ⟨76569313,12,[39203488254],0⟩ .x (leaf 76582747 3 0)) (branch 76677043 1 0 (.n ⟨76673299,3,[613386390,2453545567],0⟩ (leaf 76666591 6 30809) .x) (branch 76813867 4 0 (tip ⟨76703731,3,[613629847],881⟩) .x)))) (.n ⟨77200819,7,[2470426204],355⟩ (branch 76814383 8 1099 .x (.n ⟨77009731,2,[616077844],0⟩ (leaf 76956031 3 2119) .x)) (branch 77400601 16 11175185117 .x (.n ⟨77405197,6,[619241574],0⟩ (leaf 77401363 2 0) .x))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab227 : GoodTree := GoodTree.mk (.n ⟨79154401,7,[10131763324],0⟩ (.n ⟨79054579,11,[2529746524,161903777791],485⟩ (branch 78393961 6 455 (branch 78324541 3 229 (branch 77874301 11 689989977 (tip ⟨77801791,7,[9958629247],0⟩) (branch 78323527 14 495 (leaf 78171193 1 0) .x)) (branch 78329917 2 0 .x (leaf 78337603 5 0))) (branch 78602737 6 0 (.n ⟨78439441,11,[10040248447,160643975167],1233⟩ .x (leaf 78456851 1 0)) (branch 78944797 2 0 (tip ⟨78908833,5,[2525082654],0⟩) (leaf 78951967 6 255)))) (branch 79136611 11 118637677 (branch 79133251 11 0 (branch 79079503 4 229 .x (leaf 79098013 4 0)) .x) (tip ⟨79152991,7,[633223927,40526331391],94971⟩))) (.n ⟨79560097,14,[10183692414],0⟩ (branch 79485463 16 3067 (branch 79206187 4 0 (branch 79166719 6 495 .x (branch 79167337 4 0 .x (leaf 79200703 7 46317))) (branch 79363757 8 477464952551 (branch 79218557 2 0 .x (leaf 79227121 3 0)) .x)) .x) (tip ⟨79675879,16,[163176200188,652704800767,10443276812284],3143025639⟩))) (by decide +kernel)

private def tab225 : GoodTree := GoodTree.join ⟨77562271,6,[2481992671],0⟩ tab226 tab227 (by decide +kernel)

private def tab223 : GoodTree := GoodTree.join ⟨74841541,7,[2394929311],163523⟩ tab224 tab225 (by decide +kernel)

private def tab219 : GoodTree := GoodTree.join ⟨71993653,15,[],0⟩ tab220 tab223 (by decide +kernel)

private def tab217 : GoodTree := GoodTree.join ⟨67108351,21,[2147467230,8796025782268],1280689657⟩ tab218 tab219 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab230 : GoodTree := GoodTree.mk (branch 82827313 17 3793 (.n ⟨82018303,20,[2624585694],8158443564117⟩ (.n ⟨79691149,13,[40801868287],114099405054848495⟩ .x (.n ⟨79780339,7,[638242708],0⟩ (branch 79779853 6 0 (tip ⟨79740457,2,[637923655],0⟩) .x) (branch 81408013 10 0 (branch 80881123 6 0 (tip ⟨79781887,6,[10212081535],41065⟩) .x) (branch 81523033 3 0 .x (leaf 81971689 1 0))))) (branch 82654777 7 42091 (.n ⟨82313059,16,[2634017884,42144286204,168577144830],2100639317803597⟩ (branch 82281763 15 671695 (branch 82180303 6 0 (leaf 82040743 3 0) .x) (tip ⟨82302697,7,[658421575],341⟩)) (leaf 82601503 6 867)) (.n ⟨82706431,26,[10840497324031],161351673842755045952567474794671069265⟩ (tip ⟨82705801,8,[661646404],1004579967⟩) (.n ⟨82819201,11,[169613723647,678454894591],9640636621⟩ (leaf 82773139 10 715) .x)))) (.n ⟨83230711,18,[10653531007,43636863008764],597⟩ (.n ⟨82837267,19,[662698135],97907⟩ .x (.n ⟨82837471,15,[10603196287],24827⟩ .x (.n ⟨82877593,11,[678933241855],0⟩ (.n ⟨82860709,15,[10606170748],3209325⟩ .x (leaf 82877173 1 0)) (.n ⟨83230085,5,[5326725438],0⟩ (branch 82877659 3 0 .x (leaf 83212369 3 255)) .x)))) (.n ⟨83530235,12,[1336483756],7942336481⟩ (branch 83495371 16 7935 (branch 83432353 5 8033 (tip ⟨83408977,2,[667271814],0⟩) .x) (leaf 83528281 11 5620811)) (.n ⟨83771383,20,[175681323401215],15879279⟩ .x (tip ⟨83885839,13,[671086711,2748771172351],5292665⟩))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab233 : GoodTree := GoodTree.mk (branch 85458427 4 57563 (branch 85273429 13 53318690848074219749 (.n ⟨85098763,9,[43570566655],0⟩ (branch 84043321 8 61977158849 .x (branch 84062203 4 0 .x (leaf 84693653 3 0))) (branch 85104223 12 0 .x (branch 85263421 4 962284793 (tip ⟨85257979,4,[682063828],3271⟩) .x))) (branch 85379827 5 1597817435 (branch 85360777 4 373 (leaf 85349797 2 2033) (leaf 85360837 5 6869)) .x)) (.n ⟨85885321,15,[2748330270,11257160794108],6007⟩ (branch 85768789 8 48195 (branch 85753249 5 467 (branch 85528363 3 0 (leaf 85458553 6 1011) .x) .x) .x) (branch 86158111 5 589 (branch 86042941 3 0 .x (leaf 86156197 14 0)) (.n ⟨86179897,5,[689439174],0⟩ .x (tip ⟨86709859,2,[693678870],0⟩))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab234 : GoodTree := GoodTree.mk (branch 87948641 8 0 (branch 87706561 16 1859928393 (.n ⟨87337429,14,[2794797727,178867054590],3395⟩ (leaf 86825503 1 0) (branch 87459439 5 0 (leaf 87456223 3 0) (tip ⟨87461033,9,[22390024444],0⟩))) (branch 87818173 11 1991 (leaf 87807185 9 3948997) (tip ⟨87818239,11,[11240734591,44962938367],4195⟩))) (branch 88866853 2 0 (.n ⟨88332691,3,[706661527],0⟩ (branch 88271461 6 7654495 (branch 87949301 5 57409 .x (tip ⟨88233913,3,[2823485214],0⟩)) (branch 88281943 13 127058893 (leaf 88278601 8 1526415937) (tip ⟨88304989,4,[706439908,2825759644],0⟩))) (.n ⟨88657811,5,[1418524974],0⟩ (.n ⟨88335091,13,[45227566588,2894564261884],19090442941408977⟩ (leaf 88333453 1 0) (branch 88373483 3 0 .x (tip ⟨88407811,6,[707262484],0⟩))) (leaf 88859233 3 0))) (.n ⟨89357213,9,[5718861631],2931⟩ (branch 88977151 13 4741724355 (tip ⟨88975489,6,[11388862588],0⟩) (branch 89005027 8 0 (leaf 88989013 2 0) (leaf 89014211 1 0))) (.n ⟨89390411,6,[22883945214],329⟩ (tip ⟨89367871,14,[714942967,2859771871,45756349948],43243⟩) .x)))) (by decide +kernel)

private def tab232 : GoodTree := GoodTree.join ⟨86821561,10,[44452639231],6629⟩ tab233 tab234 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab235 : GoodTree := GoodTree.mk (.n ⟨90166183,15,[2885317854],0⟩ (branch 89547223 9 751 (.n ⟨89456641,7,[715653124,45801800190],0⟩ (leaf 89391103 15 62198858311) (tip ⟨89456671,18,[732829048831],56580057384169⟩)) (branch 90144643 27 48276386883913 (.n ⟨89976511,11,[2879248350,184271894527],5062443367⟩ (.n ⟨89869273,3,[2875816735],0⟩ (branch 89552119 3 0 .x (leaf 89563237 4 0)) (tip ⟨89879551,4,[719036407],453⟩)) .x) .x)) (branch 90166399 18 1063283791 .x (branch 90793441 4 3793 (branch 90580393 4 0 (leaf 90578557 3 0) .x) (branch 90818407 7 1147 (leaf 90813883 1 0) (leaf 90984001 7 1133))))) (by decide +kernel)

private def tab231 : GoodTree := GoodTree.join ⟨89390741,14,[22884029695],0⟩ tab232 tab235 (by decide +kernel)

private def tab229 : GoodTree := GoodTree.join ⟨83885915,12,[],2409⟩ tab230 tab231 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab238 : GoodTree := GoodTree.mk (.n ⟨95283829,12,[3049082527],64705⟩ (branch 93649987 9 229 (branch 92274421 19 22161542042236004385405 (tip ⟨92263291,14,[738106327,755820879871],237⟩) (.n ⟨93537571,12,[47891236348],235⟩ (branch 92806901 3 26443 (branch 92756609 1 0 (branch 92475793 2 0 .x (leaf 92475811 3 485)) (leaf 92795333 9 231)) (tip ⟨92909333,4,[5946197311],0⟩)) (leaf 93537653 13 2643289699861237))) (branch 94401469 8 12567011 (.n ⟨93665653,14,[767309029374],64337⟩ .x (branch 94084393 3 0 (tip ⟨93927787,1,[751422294],0⟩) .x)) (branch 94637023 8 0 (.n ⟨94628593,7,[3028114975],0⟩ (leaf 94533461 3 44767) .x) (.n ⟨94831801,2,[758654407],0⟩ .x (leaf 94831843 3 0))))) (branch 102729241 14 29792176947803 (.n ⟨97669483,11,[3125423455,50006775295],0⟩ (branch 96554911 14 13161326924895 (leaf 95812901 2 0) (.n ⟨97661293,17,[3125161374,12800660996094],64741⟩ (branch 96599327 2 24701 .x (leaf 96918271 4 383)) .x)) (.n ⟨101926771,8,[815414164],1271⟩ (branch 98041757 3 0 (tip ⟨97777663,10,[3128885214],0⟩) (leaf 101803453 8 1253)) (branch 102130531 3 2511 (leaf 102128701 1 4077) .x))) (.n ⟨102729727,19,[210390480895],0⟩ (leaf 102729631 11 601) (.n ⟨102815683,7,[52641629694],0⟩ .x (branch 103075219 3 1227 (branch 102913561 1 28099 .x (leaf 102921823 1 0)) (branch 103706167 5 46935 .x (tip ⟨103708111,3,[829664884],0⟩))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab239 : GoodTree := GoodTree.mk (branch 105580513 6 0 (.n ⟨104580739,15,[214181353471],837⟩ (.n ⟨103940083,12,[53217322494],0⟩ (.n ⟨103904683,12,[851187163135],0⟩ (.n ⟨103771573,3,[3320690335],0⟩ .x (.n ⟨103802911,2,[830423287],0⟩ (tip ⟨103780687,3,[830245495],0⟩) (leaf 103886821 4 1210082935))) (leaf 103939303 9 0)) (.n ⟨104261993,12,[1668191887,26691070204,106764280830],2255⟩ (.n ⟨104049011,7,[26636546815],0⟩ (tip ⟨104047691,6,[26636208894],0⟩) .x) .x)) (branch 104755687 6 231 (branch 104588569 8 4045 .x (leaf 104740729 3 597)) (branch 105186643 3 0 (branch 104756569 6 64144363 .x (.n ⟨105045781,12,[840366244,860535037948],59625⟩ .x (leaf 105085249 1 1377))) (.n ⟨105250013,4,[1684000204,6736000831],0⟩ (branch 105200833 4 0 .x (leaf 105243949 3 0)) (branch 105402571 3 255 .x (branch 105402589 2 0 .x (leaf 105538969 1 0))))))) (branch 107871433 15 3709065593 (branch 107071333 11 2397 (branch 106151917 3 0 (branch 106091707 3 0 (branch 105890047 9 0 .x (tip ⟨106044917,2,[1696718670],0⟩)) (branch 106151309 3 0 (tip ⟨106138967,2,[1698223470],0⟩) .x)) (.n ⟨107070793,8,[3426265374],0⟩ (branch 106363897 3 2157 (leaf 106229911 7 0) .x) .x)) (.n ⟨107146471,12,[13714748284],3752803⟩ (branch 107077177 4 0 .x (.n ⟨107085007,4,[856680055],0⟩ .x (leaf 107111209 11 601))) (branch 107545117 2 845 (leaf 107201383 7 0) .x))) .x)) (by decide +kernel)

private def tab237 : GoodTree := GoodTree.join ⟨103712431,9,[13275191164,212403058684],0⟩ tab238 tab239 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab240 : GoodTree := GoodTree.mk (.n ⟨109051903,19,[14293651030014],24932567827555⟩ (branch 108003019 15 7874241282639 (tip ⟨107990041,14,[55290900988],169489645909⟩) (branch 108163063 19 0 (.n ⟨108003121,26,[221190391804],1477⟩ .x (tip ⟨108161023,14,[886055100414],0⟩)) (.n ⟨108720127,9,[869761015],0⟩ (.n ⟨108720109,6,[13916173948],0⟩ (tip ⟨108451541,10,[444217511934],0⟩) .x) (.n ⟨108973063,13,[55794208254],1653⟩ (.n ⟨108969241,13,[871753927,55792251388],1533581411945⟩ (branch 108761413 8 32623 .x (leaf 108968509 4 106577)) .x) (leaf 109038487 17 6493))))) (.n ⟨109576183,17,[3506437855],7913707⟩ (.n ⟨109562189,12,[1795066904574],0⟩ (.n ⟨109350937,11,[13996919934],489⟩ (leaf 109292513 9 1271) (.n ⟨109375937,9,[28000239868,112000959487],129911⟩ .x (branch 109555951 6 591 (leaf 109382603 2 0) .x))) (.n ⟨109575983,7,[7012862911],0⟩ (.n ⟨109562797,6,[876502375,14024038014],0⟩ (leaf 109562387 6 591) .x) .x)) (branch 110484541 12 102847824201 (branch 110423119 8 8175 (branch 109744099 6 30655851 (.n ⟨109724317,10,[877794534,224715401214],0⟩ (leaf 109621447 1 235) .x) (branch 109797547 5 1848984189 (leaf 109744213 3 0) (leaf 109801939 5 1244974037))) (branch 110427007 7 3019 (tip ⟨110423197,13,[883385574,226146707454],1345⟩) (leaf 110478079 6 355))) (branch 111276133 3 0 (branch 110750383 6 0 (leaf 110608327 15 7383) (.n ⟨111075919,5,[3554429404],1241⟩ (.n ⟨110758513,6,[3544272415],0⟩ .x (leaf 111015773 1 0)) .x)) (tip ⟨111299179,14,[3561573727],1495⟩))))) (by decide +kernel)

private def tab236 : GoodTree := GoodTree.join ⟨107981953,8,[],2034221429⟩ tab237 tab240 (by decide +kernel)

private def tab228 : GoodTree := GoodTree.join ⟨91536901,13,[11716723324],7891⟩ tab229 tab236 (by decide +kernel)

private def tab216 : GoodTree := GoodTree.join ⟨79682047,19,[],2342544833⟩ tab217 tab228 (by decide +kernel)

private def tab188 : GoodTree := GoodTree.join ⟨66236101,7,[8478220927],887⟩ tab189 tab216 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab246 : GoodTree := GoodTree.mk (.n ⟨112928701,15,[3613718428,14801790697468],10437753⟩ (branch 112123903 18 484467557 (branch 112045369 7 3277 (.n ⟨111835819,7,[14314984831],0⟩ (branch 111710089 3 44787 (leaf 111707041 2 0) (leaf 111710173 1 0)) .x) (branch 112046131 12 0 .x (.n ⟨112094543,6,[7174050748],1867⟩ (leaf 112046257 8 867) .x))) (.n ⟨112553851,8,[14406892924],0⟩ (branch 112164361 4 0 .x (branch 112182529 7 2001 .x (leaf 112223593 3 235))) (branch 112589989 6 6133 .x (branch 112927741 8 3140600405 (leaf 112695937 5 453) .x)))) (.n ⟨113270131,16,[906161044,231977228284],569827⟩ (branch 113013247 14 1608592367 .x (branch 113218849 12 3948917 (.n ⟨113202871,6,[3622491871],0⟩ (branch 113202073 2 0 (leaf 113198647 3 0) .x) (leaf 113203669 1 0)) (leaf 113234203 5 1253))) (.n ⟨114120163,14,[3651845215],7854031⟩ (.n ⟨113979739,10,[14589406588],30327⟩ (branch 113816317 5 0 (tip ⟨113778671,6,[29127339774],75075⟩) .x) (branch 114041887 10 48843 .x (leaf 114094303 16 2874425797))) (leaf 114142807 5 58207)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab247 : GoodTree := GoodTree.mk (.n ⟨126903163,8,[4060901214],601⟩ (branch 115824517 7 0 (branch 114674929 9 1753 (branch 114659053 6 0 (.n ⟨114300889,7,[914407108,3657628447],74203⟩ .x (branch 114328447 7 0 (branch 114327613 8 0 (leaf 114326413 6 0) .x) (branch 114656929 4 371 (tip ⟨114539521,5,[916316164],80121⟩) .x))) .x) (.n ⟨115564909,1,[924519270],0⟩ (.n ⟨114851561,7,[1837624975,29401999614],0⟩ (tip ⟨114709117,8,[14682766975],0⟩) (branch 115207573 5 231 (leaf 114921673 2 0) (tip ⟨115438207,6,[14776090495],0⟩))) (.n ⟨115710481,13,[14810941564],12018598219⟩ .x (branch 115805617 7 241 (leaf 115805281 3 0) .x)))) (.n ⟨123218719,7,[985749748],0⟩ (branch 117844381 5 0 (branch 117841543 6 0 (leaf 116527291 4 1011) .x) (.n ⟨122965453,4,[3934894494],0⟩ (leaf 117984253 8 0) (.n ⟨122973331,5,[3935146591],365⟩ (branch 122967013 1 0 .x (leaf 122972737 1 0)) (leaf 123200089 5 14206025)))) (branch 125325811 1 0 (branch 124397389 5 0 (leaf 124197091 2 0) .x) (branch 126801343 5 60633 (tip ⟨125810689,6,[16103768190],1991⟩) .x)))) (branch 127648057 24 43452862315911805421 (branch 127640353 13 6167413603 (.n ⟨127228393,3,[4071308574],0⟩ (branch 126903607 2 0 .x (leaf 127032139 1 32755)) (branch 127244653 5 241 .x (leaf 127314283 2 0))) .x) (leaf 127836937 14 32784985))) (by decide +kernel)

private def tab245 : GoodTree := GoodTree.join ⟨114162841,2,[],0⟩ tab246 tab247 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab248 : GoodTree := GoodTree.mk (.n ⟨130022401,11,[16642867327,66571469308],235⟩ (.n ⟨128958721,11,[1031669764,16506716287],124422028881⟩ (.n ⟨127926013,15,[65498118655],0⟩ (tip ⟨127910473,11,[65490162175],4855⟩) (branch 128410189 8 495 (.n ⟨128042401,8,[4097356828],0⟩ .x (leaf 128230159 4 0)) (tip ⟨128410207,6,[1027281655],0⟩))) (branch 129852187 3 0 (branch 129006853 13 20627815 (tip ⟨128958847,13,[16506732414],3290433⟩) (branch 129262471 9 4065 .x (.n ⟨129278647,17,[4236202704894,67779243278334],175095⟩ (leaf 129270349 2 237) (leaf 129498889 1 0)))) (.n ⟨129950473,10,[4158415134],1897⟩ (leaf 129891361 11 2625726635339255) .x))) (.n ⟨133152769,18,[17043554428,1090787483647],7357131⟩ (branch 132472447 18 18792915 (branch 132238483 4 631 (.n ⟨131437681,18,[269184370687],0⟩ (branch 131437507 4 0 (branch 130150819 1 0 .x (tip ⟨131200459,1,[1049603671],0⟩)) (leaf 131437633 6 349)) .x) (branch 132261991 9 64999 (leaf 132247963 7 0) (.n ⟨132265039,3,[4232481247],0⟩ .x (leaf 132267409 2 2379)))) (.n ⟨132603769,11,[4243320604,16973282431],743⟩ (leaf 132542407 2 0) (.n ⟨132806521,6,[1062452167,16999234684],0⟩ .x (leaf 133105663 8 0)))) (leaf 133154737 11 1773))) (by decide +kernel)

private def tab244 : GoodTree := GoodTree.join ⟨127860223,31,[65464434175,268142322384895],24987349⟩ tab245 tab248 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab251 : GoodTree := GoodTree.mk (branch 136080001 10 15881559 (branch 135170083 6 0 (.n ⟨134268335,11,[34372693758],1779⟩ (.n ⟨133644001,23,[1069152007,17106432127,280271783985151],715192531⟩ (.n ⟨133557607,14,[17095373695],483⟩ (branch 133316713 10 737 (leaf 133219297 2 8033) .x) .x) (branch 133918363 5 0 (leaf 133761193 3 0) .x)) (.n ⟨134823037,1,[1078584294],0⟩ (.n ⟨134609917,8,[17230069375],2645⟩ (leaf 134594353 8 0) .x) (.n ⟨135136537,5,[17297476735],0⟩ (branch 134840239 8 879 .x (leaf 134972569 2 0)) .x))) (branch 135980989 15 2401266901 (.n ⟨135352543,18,[1108808032255],751⟩ (branch 135171583 11 0 .x (leaf 135343633 3 0)) (branch 135544921 12 1004568143 (.n ⟨135405421,8,[4332973468,17331893884],0⟩ .x (tip ⟨135421681,2,[1083373444],0⟩)) (leaf 135921481 2 0))) (branch 136052641 15 0 .x (leaf 136054783 13 1605)))) (.n ⟨139406881,16,[17844080767,4568084676604],831494502070907353⟩ (branch 137641171 13 714201813 (branch 137237983 7 188501 (.n ⟨136083901,8,[1088671207],0⟩ .x (branch 137236951 4 0 (branch 136604113 2 0 .x (leaf 136832053 1 0)) .x)) (branch 137625181 8 10439255 (leaf 137616781 2 0) .x)) (.n ⟨138042943,13,[1130847789055],371⟩ (leaf 137875057 3 4181) (branch 139385929 6 6337 (branch 138528499 1 0 (leaf 138507343 3 0) (branch 138569383 6 0 (leaf 138531061 1 0) (leaf 138578323 1 0))) .x))) (branch 139409407 20 715155831 (tip ⟨139407391,13,[1142025347071],11977287⟩) (branch 139597393 10 601 (leaf 139596001 3 0) (branch 139597939 7 365 .x (branch 139664989 3 7757 .x (tip ⟨139749763,3,[4471992415],0⟩))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab252 : GoodTree := GoodTree.mk (.n ⟨141802051,14,[18150662524],1499489115⟩ (.n ⟨140509183,33,[4496293854,1151051227134],1007729539138137⟩ .x (branch 140876563 12 79607 .x (.n ⟨141159635,3,[2258554159],0⟩ (leaf 141145159 3 28877) .x))) (branch 141819871 19 125001977807 (tip ⟨141818821,11,[18152809084,290444945407],12304713⟩) (tip ⟨142063891,19,[18620598321148],1632908820853⟩))) (by decide +kernel)

private def tab250 : GoodTree := GoodTree.join ⟨140491831,14,[17982954367,1150909079551],0⟩ tab251 tab252 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab255 : GoodTree := GoodTree.mk (branch 142081777 15 0 .x (.n ⟨145317721,9,[1162541767,74402673150],627⟩ (.n ⟨143963983,6,[4606847455],0⟩ (branch 143820769 6 29269 (branch 142891463 5 2641 (branch 142615517 3 0 .x (leaf 142819657 5 349)) .x) (leaf 143863393 7 495)) (branch 144513841 12 2148549489882737 (branch 143969383 2 0 .x (branch 143984683 2 0 .x (leaf 144039071 1 0))) (branch 145102897 7 0 (branch 144953257 5 0 .x (leaf 145006021 2 0)) (branch 145118369 2 0 (tip ⟨145103071,7,[18573193087],329⟩) .x)))) (branch 146520049 5 3809 (branch 145393651 3 0 (branch 145344127 8 4933 .x (leaf 145366867 7 59245)) (branch 146450389 4 0 (branch 146141047 1 0 .x (leaf 146148253 1 0)) .x)) (branch 146538493 14 44023 .x (leaf 147164551 11 20239926534243))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab256 : GoodTree := GoodTree.mk (.n ⟨149633023,15,[76612107775],235⟩ (.n ⟨148685377,12,[1189483015],0⟩ (branch 147338741 12 0 .x (branch 148503443 7 0 (leaf 148477177 11 349) (.n ⟨148504567,7,[1188036534],1643⟩ (leaf 148504063 5 0) .x))) (.n ⟨148724213,14,[609174376447],343⟩ (tip ⟨148685413,11,[4757933214],0⟩) (leaf 148756751 2 0))) (branch 151751851 5 0 (branch 149945213 7 1907 (branch 149927921 5 0 (.n ⟨149921791,14,[19189989244,307039827967],0⟩ (branch 149634943 6 0 .x (leaf 149837963 2 0)) .x) .x) (.n ⟨149945939,5,[9596540094],0⟩ .x (.n ⟨151351807,5,[1210814455],0⟩ (branch 150976891 3 60781 (branch 150779227 5 0 .x (leaf 150976331 1 0)) (leaf 150977623 1 0)) (leaf 151746613 5 0)))) (branch 153136219 6 479 (.n ⟨151927987,7,[1215423895,19446782334],0⟩ (branch 151868251 3 0 .x (leaf 151916269 2 43001)) (branch 153073189 3 61679 (tip ⟨152818591,11,[1222548724],0⟩) (leaf 153128203 6 0))) (.n ⟨153385429,3,[1227083430],0⟩ (.n ⟨153196543,9,[4902289375],0⟩ (leaf 153138631 7 0) (branch 153308077 7 589 .x (leaf 153333793 2 0))) (.n ⟨153407449,4,[1227259591],5451⟩ (leaf 153402457 5 0) (leaf 153627721 6 0)))))) (by decide +kernel)

private def tab254 : GoodTree := GoodTree.join ⟨147333197,12,[],16041177⟩ tab255 tab256 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab258 : GoodTree := GoodTree.mk (.n ⟨156661801,10,[1253294407],1063288441⟩ (branch 154402189 6 237 (branch 154383937 7 133585783 (tip ⟨154344277,10,[1234754215],341⟩) (.n ⟨154401619,6,[1235212951],0⟩ (tip ⟨154383967,14,[1235071735],25823⟩) .x)) (branch 156347263 10 467 (branch 155125801 11 7445604287681 (branch 155124349 8 733 (tip ⟨154810393,7,[4953932575],0⟩) (tip ⟨155124619,8,[79423804927],6111681⟩)) (branch 155968901 6 0 (tip ⟨155748163,6,[4983941215],0⟩) .x)) (branch 156585031 5 235 (.n ⟨156347287,9,[1250778295,320199243775],58201⟩ .x (tip ⟨156556831,6,[5009818588,20039274367],0⟩)) (branch 156649723 5 0 (leaf 156593113 3 92373) .x)))) (branch 157205203 12 3179 (branch 156873313 9 61651 (branch 156665137 7 45169 .x (branch 156695533 8 371 (leaf 156688501 3 0) .x)) (.n ⟨157205089,13,[1257640710,20122251388,321956022268],0⟩ (branch 156946361 3 75903 (leaf 156915427 2 0) (leaf 156969943 1 0)) .x)) (.n ⟨157878271,12,[20208418684],5390573⟩ (branch 157817983 20 2175029701690359 (.n ⟨157578367,11,[322720495615],2641⟩ (leaf 157205311 8 0) .x) .x) (.n ⟨158109031,7,[5059488990],59041145171⟩ (.n ⟨157908931,2,[1263271444],0⟩ (leaf 157889533 3 467) .x) (.n ⟨158215807,8,[1265726454,20251623294],0⟩ (branch 158119063 11 30035 .x (leaf 158147893 2 0)) (branch 158307697 3 3067 (tip ⟨158305981,8,[81052662270],74065⟩) (leaf 158315497 1 0))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab259 : GoodTree := GoodTree.mk (branch 159363487 13 331 (branch 158989123 12 0 (branch 158727503 7 1123 (branch 158398489 2 0 (leaf 158334523 2 0) (tip ⟨158437103,3,[2534993647],0⟩)) .x) (.n ⟨159354367,13,[20397358975],0⟩ (.n ⟨159093793,5,[5091001375],0⟩ .x (leaf 159353983 13 0)) .x)) (branch 162745801 7 231 (.n ⟨160215829,8,[5126906524],76369⟩ (.n ⟨159534559,3,[1276276468],355⟩ (.n ⟨159363943,15,[20888150736894],229⟩ .x (leaf 159421411 4 331)) (.n ⟨159536107,8,[1276288855],0⟩ .x (leaf 159560677 7 19943665))) (branch 161565037 6 507 (.n ⟨160302829,6,[1282422631],0⟩ (leaf 160219471 1 31951) .x) (tip ⟨161760919,5,[5176349407],64623⟩))) (.n ⟨164027263,16,[1343711338495],0⟩ (.n ⟨162819583,16,[83363626495],0⟩ .x (branch 163016527 7 42571 .x (leaf 164010337 2 2429))) .x))) (by decide +kernel)

private def tab257 : GoodTree := GoodTree.join ⟨158317057,2,[1266536454],0⟩ tab258 tab259 (by decide +kernel)

private def tab253 : GoodTree := GoodTree.join ⟨153628723,9,[],507⟩ tab254 tab257 (by decide +kernel)

private def tab249 : GoodTree := GoodTree.join ⟨142064161,10,[],2138554971⟩ tab250 tab253 (by decide +kernel)

private def tab243 : GoodTree := GoodTree.join ⟨133168771,17,[1090918572030],4198482243⟩ tab244 tab249 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab263 : GoodTree := GoodTree.mk (branch 165674533 13 521519599 (.n ⟨165628291,15,[1325026324,84801684990],1670329700307785⟩ (branch 164360479 7 507 (.n ⟨164101831,13,[1312814644,21005034367,84020137468],7412925427⟩ .x (branch 164102143 13 0 .x (leaf 164350573 9 31459))) (.n ⟨164625961,15,[21072123007,1348615872511],38380527438557⟩ (branch 164605393 7 4035 .x (leaf 164606179 1 235)) (leaf 165411601 8 10558817058926991816537))) (branch 165654547 16 2337685853 .x (tip ⟨165654751,11,[339260930044],406471501⟩))) (branch 171527731 8 0 (branch 166853383 4 0 (.n ⟨166460165,6,[42613802236],0⟩ (branch 166414579 7 58111 (branch 165721351 6 589 (leaf 165717793 3 32193) (.n ⟨165754685,4,[2652074956],1871⟩ .x (leaf 165764023 2 0))) (tip ⟨166440485,5,[10652191036],0⟩)) (branch 166461313 6 0 .x (tip ⟨166832077,1,[1334656614],0⟩))) (branch 167771839 14 45139 (.n ⟨167770835,7,[2684333358],0⟩ (branch 167751679 14 110401 (branch 166879129 1 0 .x (leaf 167056663 8 31473)) .x) .x) (branch 170552491 7 0 (branch 169387229 11 76481 (leaf 169386899 1 0) (leaf 170526781 5 446549853)) (leaf 170721493 1 0)))) (.n ⟨171864193,13,[5499654174],0⟩ (tip ⟨171812821,19,[87968164348,5629962518524,22519850074111],1025604049⟩) (branch 171871753 5 80211 .x (branch 171891703 14 63193 .x (leaf 171973621 1 0)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab265 : GoodTree := GoodTree.mk (branch 174539783 2 25025 (.n ⟨172303969,7,[1378431748,5513727007],867⟩ (branch 172041787 12 9552609 (leaf 172003609 7 0) (branch 172083409 6 0 (leaf 172042201 3 355) (tip ⟨172083871,11,[1376670964,1409711071231],0⟩))) (branch 173440957 7 591 (branch 173327743 12 0 (branch 172318421 3 0 (branch 172316209 4 4183847005 (leaf 172316143 4 24925) .x) (leaf 172327789 2 0)) (.n ⟨173419651,6,[1387357207,5549428828],0⟩ (tip ⟨173352601,1,[1386820804],0⟩) .x)) (branch 173876167 9 492879683 .x (branch 174232801 6 1867 (leaf 173909887 5 0) .x)))) (.n ⟨175391239,23,[5612519644,5747220119550,22988880478204,367822087651324],275466250498496705⟩ (branch 175041631 13 480273391 (branch 174717643 1 0 (leaf 174673567 11 12075367) (leaf 174909103 6 0)) (leaf 175056337 7 849)) (.n ⟨175636145,8,[44962853119],0⟩ (branch 175614973 4 0 (leaf 175410979 6 47977) (leaf 175635139 15 161878659023)) (.n ⟨175898591,11,[720480628734],767⟩ (leaf 175797247 6 0) .x)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab266 : GoodTree := GoodTree.mk (.n ⟨178061299,13,[364669540350],1608564421⟩ (branch 177390259 1 0 (.n ⟨177318289,7,[90786963964],0⟩ (.n ⟨176553859,5,[22598893948],3271⟩ (branch 175900769 8 1097 .x (leaf 176348329 6 96026989)) (branch 176805961 10 144591 (leaf 176670197 5 0) (branch 176848417 6 467 (tip ⟨176815621,6,[1414524964],2895⟩) .x))) (leaf 177385441 5 7458931)) (.n ⟨177758947,14,[364050323455],0⟩ (.n ⟨177733579,4,[5687474524],0⟩ (.n ⟨177718339,7,[1421746711],274933⟩ (branch 177695479 2 0 (leaf 177457057 2 6245) .x) .x) (branch 177758141 11 0 (leaf 177758107 5 0) .x)) (.n ⟨178009981,13,[5833031057407],5981689⟩ (.n ⟨177764821,3,[1422118564],28927⟩ .x (branch 177765913 3 1139 .x (leaf 177977923 1 0))) (.n ⟨178028689,8,[91150688767],323⟩ (.n ⟨178028279,5,[11393809854],0⟩ (leaf 178010023 5 0) (leaf 178028461 2 0)) .x)))) (.n ⟨178735733,13,[2859771727,11439086911,183025390591],355⟩ (branch 178714447 20 3417923 (.n ⟨178186969,8,[5701983004,91231728124],0⟩ .x (branch 178544347 3 0 .x (leaf 178569281 3 0))) .x) (.n ⟨178781471,13,[732288905215],343⟩ (branch 178760353 3 0 (leaf 178735741 12 0) (leaf 178780811 4 1867)) (.n ⟨178781867,5,[2860509868],3579⟩ .x (leaf 178913281 10 5424107))))) (by decide +kernel)

private def tab264 : GoodTree := GoodTree.join ⟨175898623,10,[],329⟩ tab265 tab266 (by decide +kernel)

private def tab262 : GoodTree := GoodTree.join ⟨172002577,5,[],0⟩ tab263 tab264 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab268 : GoodTree := GoodTree.mk (branch 180353653 13 597 (branch 179738533 5 0 .x (leaf 179949127 8 29269)) (branch 181637461 6 975 (.n ⟨181159387,7,[23188401535],0⟩ (.n ⟨180880351,6,[1447042804],0⟩ (.n ⟨180774673,4,[5784789534],0⟩ .x (leaf 180774709 1 0)) (leaf 180953833 2 0)) (branch 181636963 11 613 (branch 181265683 3 26975 (leaf 181187143 7 0) (branch 181604503 2 0 (leaf 181588699 3 0) (leaf 181634881 5 6889))) .x)) (branch 183106187 7 3949435 (.n ⟨181879981,1,[1455039844],0⟩ .x (leaf 182826169 1 0)) (tip ⟨184526581,24,[1511641751550,386980288397308],2040021967⟩)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab269 : GoodTree := GoodTree.mk (branch 190570453 11 7946723 (.n ⟨187328683,9,[95912285694],0⟩ (.n ⟨187299907,14,[23974388095,383590209534],0⟩ (.n ⟨186407917,6,[23860213374],0⟩ (branch 184951481 3 1011 (leaf 184779239 2 0) (leaf 185818259 1 0)) (leaf 187075297 4 979)) .x) (branch 189425707 16 4447 (.n ⟨188769409,7,[24162484351],0⟩ (branch 187334143 10 0 .x (branch 188181587 2 78821 (leaf 187854967 2 0) .x)) (branch 189254747 1 0 (.n ⟨188809183,15,[96670301695],87999091⟩ (leaf 188786167 7 975) (branch 189065953 1 0 .x (leaf 189250267 2 1659))) (branch 189273967 3 0 (branch 189257717 8 14532839 .x (leaf 189271903 1 0)) (leaf 189396751 4 12002030573)))) (branch 190547233 10 3273 (.n ⟨189430897,6,[1515447175],5375⟩ .x (leaf 189663289 1 0)) (tip ⟨190567711,13,[24392667007],7430359⟩)))) (branch 191601217 13 22069733 (.n ⟨190882561,31,[97731871231,390927484927],1684719074267741⟩ .x (leaf 190887793 1 0)) (branch 193835401 13 47825995 (branch 193086443 11 418660955 (tip ⟨191685037,3,[1533480295],0⟩) (tip ⟨193434197,10,[12379788604,198076617727],140016888102851⟩)) (.n ⟨195326773,12,[100007307774],128203⟩ (leaf 195002323 6 0) (tip ⟨195338957,10,[50006772988],120517080277⟩))))) (by decide +kernel)

private def tab267 : GoodTree := GoodTree.join ⟨184549013,15,[2952784207],1748904526183⟩ tab268 tab269 (by decide +kernel)

private def tab261 : GoodTree := GoodTree.join ⟨179557387,13,[367733528574],62604659⟩ tab262 tab267 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab273 : GoodTree := GoodTree.mk (branch 207880153 5 114659 (.n ⟨205430689,10,[105180512767],331⟩ (branch 204244219 14 6079479 (branch 203841223 4 359 .x (branch 203854303 11 28407 (leaf 203854177 1 0) (tip ⟨204168247,7,[1633345974],633⟩))) (.n ⟨204257341,2,[1634058724],0⟩ .x (leaf 204259609 1 1519))) (branch 205525321 6 0 (.n ⟨205446169,6,[26297109628],6889⟩ .x (.n ⟨205446271,15,[1643570167],3171⟩ .x (tip ⟨205459327,5,[26298793855],42187⟩))) (.n ⟨207557407,7,[26567348094],49127⟩ (branch 205820137 21 68910348944217 .x (.n ⟨207440791,9,[424838739967],80823015⟩ (leaf 205881343 7 0) .x)) (.n ⟨207609697,3,[1660877575],0⟩ .x (branch 207748333 1 0 .x (leaf 207755203 2 0)))))) (branch 209573887 6 0 (.n ⟨209203609,6,[6694515484],0⟩ (branch 209044513 11 0 (branch 208098011 4 0 .x (branch 208108249 4 1217 .x (tip ⟨208536053,11,[13346307388],29035855593951⟩))) (branch 209045401 2 0 .x (leaf 209174047 6 721))) (.n ⟨209425921,10,[107226071550],14824172857195521265⟩ .x (.n ⟨209511361,6,[6704363548],0⟩ .x (leaf 209511391 7 365)))) (branch 211036423 4 0 (branch 210475133 11 29109882165772777 (branch 210125437 4 0 (tip ⟨210091561,6,[1680732487,26891719804],0⟩) (.n ⟨210373243,4,[6731943774],0⟩ (tip ⟨210165727,5,[1681325814],0⟩) .x)) (branch 210645121 6 0 (branch 210552169 4 0 (leaf 210529849 5 20238678606061) (leaf 210565619 3 0)) (branch 210805081 2 0 (tip ⟨210645217,1,[1685161735],0⟩) .x))) (branch 212152183 1 0 (branch 211074967 12 3395 .x (leaf 211106209 4 0)) (branch 212156809 6 0 .x (leaf 212159113 3 597)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab274 : GoodTree := GoodTree.mk (branch 214059007 14 4815 (.n ⟨214058881,12,[109598147068],1139⟩ (branch 212223407 6 47351 .x (branch 212722333 5 0 (branch 212246401 3 255 (leaf 212240383 5 0) .x) .x)) .x) (.n ⟨214306783,14,[109725072894],373⟩ (.n ⟨214279861,12,[1714238884],507⟩ (leaf 214261057 7 29765) (leaf 214284751 7 0)) (.n ⟨214828849,16,[6874523167],1239⟩ (.n ⟨214402429,5,[6860877724],0⟩ (leaf 214396393 5 0) (branch 214828513 2 0 (tip ⟨214413781,1,[1715310244],0⟩) .x)) (.n ⟨215090167,11,[440504662015],0⟩ (leaf 215089543 5 93041) .x)))) (by decide +kernel)

private def tab272 : GoodTree := GoodTree.join ⟨212223007,17,[],29153859⟩ tab273 tab274 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab275 : GoodTree := GoodTree.mk (.n ⟨218103379,18,[6979308127],455⟩ (branch 216299737 12 1033628433858119 (branch 215950723 19 969 (leaf 215846731 10 7651701) (tip ⟨215979979,8,[27645437311],492873327⟩)) (.n ⟨217971073,13,[6975074335],0⟩ (branch 216903103 16 799685 (leaf 216398221 5 22234847) (branch 217512217 4 0 (.n ⟨217228381,5,[1737827047],2503⟩ (leaf 217082623 10 1501) (branch 217413713 1 0 .x (leaf 217511137 1 0))) (branch 217938481 10 255 (leaf 217938421 6 0) .x))) .x)) (branch 219151757 9 373 (branch 218791927 15 763 (branch 218784043 10 0 (.n ⟨218751863,7,[3500029807],0⟩ (leaf 218571683 2 28659) .x) (.n ⟨218789191,8,[28005016447],109945⟩ .x (leaf 218789377 1 999))) (branch 219125423 5 0 .x (leaf 219125593 5 0))) (branch 220466689 6 36749541 (.n ⟨219602953,6,[7027294494],0⟩ (branch 219448477 4 0 (leaf 219295333 5 0) (leaf 219448507 4 0)) (.n ⟨219647623,12,[7028723935],28133⟩ (leaf 219603397 1 0) .x)) (branch 220846159 2 0 (branch 220510207 12 1271 (leaf 220506709 2 0) (branch 220729801 12 7946871 .x (leaf 220741993 4 0))) (branch 222598573 5 0 (branch 221293273 2 0 (leaf 220846393 12 3917) (leaf 222085519 5 0)) .x))))) (by decide +kernel)

private def tab271 : GoodTree := GoodTree.join ⟨215717353,17,[],9847233⟩ tab272 tab275 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab278 : GoodTree := GoodTree.mk (branch 226392967 2 0 (.n ⟨224092201,15,[28683801727,29372212969471],0⟩ (branch 223641679 13 0 (branch 223422337 6 731 (branch 223376701 6 5423333 .x (leaf 223420051 4 887)) (tip ⟨223502347,7,[28608300415],1145⟩)) (branch 223641793 18 5562581 (leaf 223641755 6 0) (leaf 223988503 1 0))) (branch 225148927 15 0 (branch 224260537 8 0 (leaf 224175793 1 0) (branch 224361913 5 1395 .x (branch 225089209 3 231 .x (tip ⟨225146017,1,[1801168134],0⟩)))) (branch 225375365 4 371 (.n ⟨225181687,11,[1801453494],52049361875⟩ .x (tip ⟨225221281,2,[1801770244],0⟩)) (branch 226124449 5 1755 (leaf 225850129 7 843325665533) (leaf 226124551 5 507))))) (.n ⟨229317973,7,[117410802175],235⟩ (branch 228190141 9 26886599 (branch 226543543 10 0 (.n ⟨226540261,13,[7423271272447],16459010332895⟩ (tip ⟨226466431,5,[1811731447],0⟩) .x) (branch 227632757 4 2245 (branch 227557333 5 0 .x (leaf 227557357 2 28649)) .x)) (branch 228298681 4 371 (branch 228238009 4 31244523 (leaf 228193069 2 0) (tip ⟨228238111,7,[1825904887],175325⟩)) (branch 228604051 4 341 (.n ⟨228319831,8,[7306234590,29224938367],31051⟩ .x (tip ⟨228601777,7,[1828814215,29261027455],0⟩)) (tip ⟨229249567,6,[29343944575],329⟩)))) (branch 230402047 11 177535 (.n ⟨229418453,12,[58731123967],4937⟩ (tip ⟨229383143,5,[14680521148],583⟩) (branch 229702913 3 1247 .x (leaf 229802309 6 0))) (branch 231237187 6 1003 (.n ⟨230876383,5,[7388044254],0⟩ (.n ⟨230855131,13,[1846841044,7564660932607],205137⟩ (leaf 230415133 6 231) .x) (leaf 230876659 4 76623)) .x)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab279 : GoodTree := GoodTree.mk (.n ⟨235729357,11,[482773723135],31041⟩ (.n ⟨231507481,6,[1852059847],0⟩ (.n ⟨231419779,14,[29621731711],1608924111⟩ .x (.n ⟨231492721,10,[1851941767,29631068284],925781802067⟩ (leaf 231477943 6 0) .x)) (branch 235212193 13 438801852281 (branch 233794681 2 6219 (.n ⟨233020279,3,[1864162230],0⟩ (.n ⟨231511411,12,[118533842428],8623637950203⟩ .x (leaf 231605099 1 0)) (tip ⟨233038327,10,[29828905855],0⟩)) (leaf 234125135 8 11614866363465959)) (.n ⟨235695913,4,[7542269215],0⟩ (.n ⟨235232059,6,[1881856471],24827⟩ .x (leaf 235234381 3 0)) .x))) (.n ⟨253317121,11,[2075173855228],0⟩ (.n ⟨247878049,12,[507654244351],128600890089⟩ (branch 246437377 10 4577 (branch 245934013 1 0 .x (leaf 245946649 4 371)) (.n ⟨246437437,7,[1971499494,31543991934],0⟩ .x (tip ⟨246451699,5,[7886454367],0⟩))) (.n ⟨248794759,6,[31845729150],0⟩ (tip ⟨248394079,3,[1987152628,7948610527],0⟩) (.n ⟨250659001,4,[2005272004,8021088031],0⟩ .x (tip ⟨252169669,9,[516443482111],65097743449⟩)))) (branch 254484613 15 59812758465 (.n ⟨254085217,1,[2032681735],0⟩ (tip ⟨254062009,5,[2032496068],91001⟩) (branch 254439067 1 3957 .x (leaf 254466979 2 0))) (.n ⟨254508635,8,[65154210556],237⟩ (leaf 254505847 1 0) (leaf 254628463 2 0))))) (by decide +kernel)

private def tab277 : GoodTree := GoodTree.join ⟨231237703,5,[],0⟩ tab278 tab279 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab280 : GoodTree := GoodTree.mk (.n ⟨255327769,16,[32681954430],3488979⟩ (.n ⟨255295627,15,[2042365015],189447789163⟩ .x (tip ⟨255311743,19,[130719612414],5873753⟩)) (branch 255719521 11 583 (leaf 255658267 5 751) (.n ⟨255721471,12,[2045771767],62243271⟩ .x (tip ⟨255813121,5,[32744079487],0⟩)))) (by decide +kernel)

private def tab276 : GoodTree := GoodTree.join ⟨255265123,14,[130695742975],6007⟩ tab277 tab280 (by decide +kernel)

private def tab270 : GoodTree := GoodTree.join ⟨223371283,8,[],0⟩ tab271 tab276 (by decide +kernel)

private def tab260 : GoodTree := GoodTree.join ⟨195357173,13,[50011436284,3200731922430],502748211041⟩ tab261 tab270 (by decide +kernel)

private def tab242 : GoodTree := GoodTree.join ⟨164081173,13,[5250597535],0⟩ tab243 tab260 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab285 : GoodTree := GoodTree.mk (branch 258557311 11 235 (branch 256473193 5 80463 (.n ⟨255852511,17,[2046820084],204090262963250049537077215⟩ (tip ⟨255850591,16,[2046804724,32748875647],705211023591⟩) (branch 255873859 12 202139840310357 .x (leaf 256469629 6 237))) (branch 257755009 11 0 (branch 256887277 10 170998809061 (leaf 256820413 7 0) .x) (.n ⟨257917441,17,[528214919167,33805754826751,135223019307007],494912357⟩ .x (branch 257950081 13 3149 .x (tip ⟨258524929,6,[2068199428,8272797727,33091190910],0⟩))))) (.n ⟨260045791,15,[33285861244,532573779967,2130295119868],158686954203⟩ (.n ⟨259979263,13,[133109382654],3694485365⟩ (branch 258811027 4 0 .x (branch 258996277 2 0 .x (branch 259752001 6 26890077 (tip ⟨258997531,2,[2071980247],0⟩) .x))) .x) (branch 260046847 16 0 .x (.n ⟨262855837,11,[2102846695],0⟩ (leaf 262808383 11 1879) (.n ⟨264228961,5,[2113831687],0⟩ (leaf 262860547 3 0) .x))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab286 : GoodTree := GoodTree.mk (.n ⟨267264139,10,[2138113108],475481847⟩ (.n ⟨266305411,17,[2130443287,139620731322364],12030628315⟩ (branch 264897151 2 0 (.n ⟨264529999,5,[8464959967,33859839868],0⟩ .x (tip ⟨264623971,5,[33871868287],0⟩)) (branch 264925567 10 1139 .x (leaf 265613041 6 5245))) (branch 267001177 6 0 (.n ⟨266568013,7,[8530176414],0⟩ (leaf 266309503 10 0) (leaf 266633119 5 881)) .x)) (branch 271089169 2 2517 (branch 269632567 13 3400812633 (branch 269060017 11 6753 (.n ⟨267708349,6,[2141666791],1233⟩ (.n ⟨267288001,11,[2189623304188],349⟩ .x (branch 267517273 1 0 .x (leaf 267517951 7 0))) (.n ⟨269020531,3,[8608656988],331⟩ (leaf 268534235 3 1377) .x)) (.n ⟨269219821,11,[2153758567],469705533895⟩ (branch 269187997 4 373 (.n ⟨269060023,12,[137758731774,2204139708415],0⟩ .x (leaf 269088763 1 0)) (leaf 269188699 6 485)) (tip ⟨269221783,10,[8615097054,137841552895],0⟩))) (branch 270344131 9 16236867 (branch 270343651 5 845 (tip ⟨270311191,6,[34599832447],0⟩) .x) .x)) (.n ⟨272038849,11,[2176310790,139283890687,557135562751],0⟩ (leaf 271953193 1 0) (.n ⟨272125699,5,[2177005590],0⟩ (tip ⟨272040991,13,[2176327924,2228559798268],7850867⟩) (branch 273929221 6 483 (branch 273664087 2 0 (branch 272234467 4 0 (tip ⟨272167801,6,[34837478527],2157⟩) .x) (leaf 273715117 1 0)) (leaf 274478623 4 0)))))) (by decide +kernel)

private def tab284 : GoodTree := GoodTree.join ⟨264513871,10,[],8286831305593⟩ tab285 tab286 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab288 : GoodTree := GoodTree.mk (.n ⟨280885153,19,[589058860384255],2014075016803⟩ (.n ⟨278813641,11,[2230509124,142752584191],0⟩ (.n ⟨276583267,10,[2212666135],453⟩ (.n ⟨276085657,11,[35338964095],0⟩ (leaf 274608727 12 0) (branch 276227951 4 0 (leaf 276086143 8 0) (branch 276317311 6 0 (leaf 276316489 1 0) .x))) (.n ⟨277143451,5,[35474361724],0⟩ (branch 277062061 4 423510365 (.n ⟨276602791,4,[2212822327],0⟩ (leaf 276597289 5 11813207) (branch 277014559 1 0 (leaf 276618889 1 30061) (leaf 277056937 2 0))) (branch 277138783 12 0 .x (leaf 277141813 1 0))) (.n ⟨277235467,14,[2217883734],45127⟩ .x (branch 277304761 2 373 .x (leaf 277309717 1 2509))))) (branch 279156169 6 14439911 (leaf 278813767 13 1011) (branch 279338449 2 343 (branch 279324019 2 0 (tip ⟨279195871,7,[8934267868],0⟩) .x) (.n ⟨279539209,2,[2236313668],0⟩ (leaf 279338947 2 6739) (leaf 280115645 4 1901))))) (branch 280975873 10 360061 .x (leaf 280984063 11 65147))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab289 : GoodTree := GoodTree.mk (.n ⟨284121217,11,[581880252415],0⟩ (branch 282271603 6 355 (.n ⟨281421823,19,[36886521184254],0⟩ (branch 281419681 10 0 .x (leaf 281419807 7 0)) (.n ⟨281909647,13,[2255277175,36084434815,9237615312895],0⟩ (branch 281672221 4 323 (leaf 281670313 6 0) (branch 281702191 5 27739 .x (leaf 281801137 1 0))) .x)) (.n ⟨283639267,11,[2269114134],79837⟩ (.n ⟨283603561,12,[145205023228,580820092924],45466491⟩ (leaf 282319355 4 1011) .x) .x)) (branch 284163283 12 0 (leaf 284129137 7 0) (branch 287938663 6 0 (branch 285835253 6 9393204431 (branch 285468821 12 241 (branch 285249173 4 461062473 (leaf 285249049 1 0) .x) (tip ⟨285800371,3,[9145611868],0⟩)) (.n ⟨287922463,16,[2358660816894,37738573070335],255⟩ (branch 287726483 6 0 (leaf 287268973 1 0) .x) .x)) (.n ⟨287974741,12,[2303797927],5425755⟩ (leaf 287960689 1 359) (.n ⟨289905631,12,[148431683068],255⟩ (branch 289871299 11 0 (branch 289023253 1 0 .x (tip ⟨289027579,5,[36995530108],1133⟩)) .x) .x))))) (by decide +kernel)

private def tab287 : GoodTree := GoodTree.join ⟨281016157,18,[575521089535,9208337432575],323⟩ tab288 tab289 (by decide +kernel)

private def tab283 : GoodTree := GoodTree.join ⟨274604401,12,[],6467⟩ tab284 tab287 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab293 : GoodTree := GoodTree.mk (branch 293039539 13 12336968611679 (.n ⟨290257567,18,[37152968575],3437⟩ (branch 290228081 3 0 (branch 290228047 13 0 (leaf 290223511 7 0) .x) (leaf 290236927 11 627)) (branch 290635441 7 0 (.n ⟨290258431,14,[148612316671],492871785⟩ .x (.n ⟨290629939,10,[9300158047,595210115071],3752301⟩ (leaf 290612449 4 0) .x)) (branch 290786899 10 4453 (leaf 290783263 10 0) (.n ⟨290787289,5,[2326298311],0⟩ .x (leaf 292282051 2 0))))) (branch 297009133 12 27371 (.n ⟨293076433,11,[150055133695],52381769⟩ .x (branch 294671861 7 29173 (branch 294666289 5 0 .x (leaf 294671827 14 0)) (leaf 294687371 6 0))) (branch 299367877 7 869 (branch 297495341 2 331 (tip ⟨297370753,10,[152253825535],0⟩) (branch 299330191 3 0 (leaf 297513491 1 0) (tip ⟨299367391,11,[153276104188],237⟩))) (branch 299788681 4 343 (.n ⟨299657633,11,[1227397664764],10044353⟩ .x (leaf 299759377 1 0)) (branch 299837813 5 64993 .x (branch 299890447 13 3791 (leaf 299854399 1 0) .x)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab295 : GoodTree := GoodTree.mk (.n ⟨305636161,5,[9780357151],453⟩ (.n ⟨303440923,10,[9710109534],0⟩ (.n ⟨301607041,11,[2412856327],25971⟩ (leaf 301490821 2 0) (leaf 301954433 3 1779)) (.n ⟨304413499,10,[9741231967,38964927868],355⟩ (branch 303723103 5 0 (tip ⟨303503671,2,[2428029367],0⟩) (branch 303855973 7 0 .x (leaf 304374253 2 0))) (branch 305636041 4 0 (branch 304854133 1 0 .x (leaf 305328091 1 0)) .x))) (branch 306804901 7 0 (.n ⟨306272311,9,[9800713948,627245692927],7155⟩ (branch 306255583 10 0 (leaf 306181783 6 28791) .x) (branch 306698851 2 0 (branch 306616141 3 3579 .x (leaf 306671527 7 613)) (leaf 306705697 1 0))) (branch 308006173 10 5588421 (branch 307257163 5 0 (leaf 306814909 2 331) (.n ⟨307257703,6,[9832246495],0⟩ (leaf 307257343 1 0) .x)) .x))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab296 : GoodTree := GoodTree.mk (branch 309601177 6 0 (.n ⟨308725357,11,[632269531135],93761⟩ (branch 308448487 4 0 (leaf 308437849 8 10386889033) (leaf 308688553 6 7241)) (.n ⟨308804359,5,[39526957950],483⟩ (branch 308803219 7 111477 (branch 308767933 10 0 (tip ⟨308727637,5,[2469821094],0⟩) .x) (leaf 308803237 6 130685)) (leaf 308805043 6 0))) (.n ⟨311497373,6,[4983957964],2645⟩ (branch 310407121 10 32624881 (.n ⟨309615289,8,[9907689247],73855⟩ .x (branch 309620251 3 0 .x (leaf 310249459 2 0))) (leaf 311488963 1 0)) (branch 313155811 6 941650161 (branch 312811843 6 0 (branch 311955677 1 0 (tip ⟨311954291,10,[1277764775934],3183⟩) (leaf 312694573 11 14442357)) .x) (branch 313756543 10 0 (branch 313340623 3 0 (leaf 313289299 1 8039) (branch 313363087 1 733 .x (leaf 313750201 1 0))) (branch 313939769 1 0 .x (leaf 314410177 7 1239)))))) (by decide +kernel)

private def tab294 : GoodTree := GoodTree.join ⟨308042563,13,[157717792254],733790965⟩ tab295 tab296 (by decide +kernel)

private def tab292 : GoodTree := GoodTree.join ⟨299892727,13,[9826884878335],3395⟩ tab293 tab294 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab297 : GoodTree := GoodTree.mk (.n ⟨318766477,12,[2550131815],5607⟩ (branch 316274323 12 383 (.n ⟨315776641,15,[10104852511,2586842243071,10347368972284],1241⟩ (leaf 315656113 4 0) (leaf 316233937 5 589)) (branch 318168163 6 0 (.n ⟨317940643,13,[10174100575],9454181⟩ (branch 316805233 7 0 (tip ⟨316431613,10,[162012985855],0⟩) .x) .x) (.n ⟨318184543,13,[10181905374],231⟩ .x (tip ⟨318242209,10,[2545937671,10183750687,162940011004],0⟩)))) (.n ⟨320605531,6,[41037507967],92025⟩ (branch 319124257 9 5390577 (branch 318883171 14 1775234910408035453 (leaf 318774649 9 6989) (branch 319064023 18 5292397 .x (leaf 319072213 7 75769))) (branch 319157885 9 5871 .x (leaf 320423413 1 0))) (.n ⟨328070713,10,[167972205054],0⟩ (.n ⟨323526583,10,[165645610495],2255⟩ (branch 321082753 3 0 (.n ⟨320933647,4,[2567469174],0⟩ (leaf 320605657 5 231) .x) (leaf 321085507 5 0)) (.n ⟨325600441,4,[2604803524],41921⟩ .x (.n ⟨326620759,11,[10451864287,41807457150],3785719⟩ (leaf 325640191 5 941700465) .x))) (.n ⟨328163911,2,[2625311287],0⟩ (leaf 328156033 10 583) (branch 328203349 2 26975 .x (.n ⟨328203661,11,[2625629284,672161097724],45797⟩ .x (leaf 328720831 2 0))))))) (by decide +kernel)

private def tab291 : GoodTree := GoodTree.join ⟨315495391,13,[],158122722255⟩ tab292 tab297 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab300 : GoodTree := GoodTree.mk (.n ⟨331347487,14,[10857594454015],1629⟩ (.n ⟨331256581,18,[43418462584830],14459988212792661⟩ (.n ⟨330825097,8,[2646600774],0⟩ (.n ⟨328761343,11,[168325807614,2693212921855],0⟩ .x (tip ⟨329212201,5,[2633697604],0⟩)) .x) (.n ⟨331347409,10,[2650779268,42412468348],0⟩ (leaf 331288513 3 6751) .x)) (.n ⟨332459551,13,[10638705628,42554822524],0⟩ (branch 331410943 11 0 (.n ⟨331349383,8,[169650884095],0⟩ .x (leaf 331401283 1 0)) (branch 331451077 3 0 .x (leaf 331508735 3 0))) (.n ⟨333512947,12,[42689657215],191687⟩ (branch 332882113 2 0 (tip ⟨332880335,3,[5326085356],0⟩) (leaf 332922245 2 0)) (leaf 333673111 6 1889)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab301 : GoodTree := GoodTree.mk (branch 340355047 12 0 (branch 335036473 6 0 (branch 334113613 11 0 (branch 333982567 13 1511 .x (leaf 334076917 2 0)) (tip ⟨334120939,12,[684279683070],3949157⟩)) (branch 335541755 4 4178155 (.n ⟨335466499,11,[10734927967],627⟩ (tip ⟨335148547,8,[2681188375],449⟩) .x) (branch 336870343 12 0 (leaf 336743863 14 57809) (.n ⟨338774447,6,[5420391151],58311⟩ (branch 338690029 1 0 .x (leaf 338770183 2 0)) (tip ⟨338871091,5,[10843874911,43375499644],0⟩))))) (branch 343801813 11 32629 (.n ⟨341053501,9,[43654848124],14601480580518121⟩ (.n ⟨340416409,6,[10893325084],3657⟩ .x (tip ⟨340941109,11,[10910115487,698247391230],633⟩)) (branch 343272169 12 0 (branch 341920633 4 0 (leaf 341114887 6 45667) (leaf 342092533 4 467)) (.n ⟨343799233,11,[2816403316735],0⟩ (leaf 343722523 2 0) .x))) (.n ⟨344607937,16,[2756863495],237⟩ (branch 344005027 4 0 (branch 344004841 4 449 (leaf 343944739 2 0) .x) (.n ⟨344161999,3,[2753295991,11013183967],0⟩ .x (tip ⟨344167741,11,[2753341924,44053470844],0⟩))) (branch 344645807 7 0 (leaf 344622739 2 237) (branch 344675131 2 0 .x (tip ⟨346600951,10,[11091230428],721⟩)))))) (by decide +kernel)

private def tab299 : GoodTree := GoodTree.join ⟨333692959,3,[],0⟩ tab300 tab301 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab303 : GoodTree := GoodTree.mk (.n ⟨351271955,9,[22481405119,359702481919],24368117⟩ (.n ⟨349078433,11,[357456315388],1991⟩ (branch 348043627 4 0 (branch 348014671 8 1619 (branch 347298001 2 0 .x (tip ⟨347990287,3,[2783922295],0⟩)) .x) (.n ⟨349066223,9,[22340238271],0⟩ (tip ⟨348484177,2,[2787873414],0⟩) .x)) (.n ⟨349368961,17,[183169953824764],233274367829⟩ (tip ⟨349236889,12,[2793895110],52582021105⟩) (branch 351076351 7 3935846885 (branch 349916369 5 0 (branch 349838161 6 5396449 (leaf 349435243 1 0) (leaf 349843309 2 0)) (tip ⟨351011581,4,[11232370588],0⟩)) (leaf 351229745 7 95309)))) (.n ⟨351797237,11,[1440961482751],10449449968845681⟩ (.n ⟨351796577,4,[5628745230],0⟩ (branch 351732821 7 2078305907 (tip ⟨351552641,10,[5624842254],29007⟩) (leaf 351754243 2 0)) .x) (branch 353127863 11 0 (branch 352116451 6 0 .x (leaf 352967353 3 0)) (branch 353660227 4 0 (.n ⟨353340383,8,[90455138044],0⟩ (leaf 353219071 4 91587) (branch 353549617 1 29763 .x (leaf 353631241 6 49115))) (branch 354770933 9 6079077 (leaf 354727637 2 0) (tip ⟨354926773,4,[11357656734],0⟩)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab304 : GoodTree := GoodTree.mk (branch 357826687 13 597 (branch 357562997 11 17011516160371 (branch 356019919 12 11116792530673 (.n ⟨355908589,13,[2915603161084],112462854147703⟩ (branch 355531801 3 77120239 (branch 355436677 12 0 .x (leaf 355460323 3 0)) (.n ⟨355536883,5,[11377180254],0⟩ (leaf 355536289 2 0) .x)) (leaf 355908607 5 0)) (.n ⟨357520427,5,[22881307327],0⟩ (.n ⟨356373811,5,[11403961950],79839⟩ (branch 356056909 2 0 .x (tip ⟨356368477,1,[2850947815],0⟩)) .x) .x)) (branch 357563723 5 0 (tip ⟨357563393,5,[22884057148],0⟩) (branch 357788551 4 631 (tip ⟨357720841,4,[11447066910],229⟩) .x))) (branch 366169067 10 51229145041880140287 (branch 361766833 11 3185651279 (branch 358936093 5 26061 (branch 358261129 3 0 .x (tip ⟨358758709,3,[2870069668],0⟩)) (branch 359497591 6 3143 .x (.n ⟨359730409,3,[11511373087],2269⟩ .x (leaf 361760701 5 371)))) (branch 365555083 6 0 (branch 362316697 4 0 .x (.n ⟨363191029,6,[2905528228,46488451710],0⟩ .x (leaf 363759919 6 879))) (tip ⟨365647189,12,[187211360767],5292391⟩))) (branch 366215167 13 1441863235293253 (leaf 366212363 10 1601) .x))) (by decide +kernel)

private def tab302 : GoodTree := GoodTree.join ⟨355436551,4,[],2417⟩ tab303 tab304 (by decide +kernel)

private def tab298 : GoodTree := GoodTree.join ⟨346837633,6,[],0⟩ tab299 tab302 (by decide +kernel)

private def tab290 : GoodTree := GoodTree.join ⟨328761217,25,[42081435774],14239817⟩ tab291 tab298 (by decide +kernel)

private def tab282 : GoodTree := GoodTree.join ⟨290223469,12,[],8075064000843⟩ tab283 tab290 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab308 : GoodTree := GoodTree.mk (.n ⟨377618431,12,[3020947444],0⟩ (.n ⟨369095837,13,[377954137084],279924780103131875⟩ .x (.n ⟨374662741,13,[2997301924,191827323388,3069237174268,12276948697087],0⟩ (.n ⟨374150377,5,[47891248255],1139⟩ (branch 371227477 4 4087 (branch 369901367 2 4943 (leaf 369600877 2 1241) (branch 369903229 2 0 .x (leaf 371181289 1 0))) (branch 372443159 1 0 .x (leaf 374052397 3 0))) (branch 374599747 10 0 (leaf 374594713 4 323) .x)) (.n ⟨377549287,6,[3020394295],0⟩ (.n ⟨375587927,8,[24037627324],9847039⟩ (branch 375179717 5 0 .x (leaf 375558293 2 633)) .x) (branch 377587001 6 479 .x (tip ⟨377615551,1,[3020924404],0⟩))))) (.n ⟨389914613,16,[99818140924],8193197389⟩ (branch 378793231 7 51780549298161 (.n ⟨378162787,13,[12391638204415],93513⟩ (leaf 378157867 2 45649) (.n ⟨378719443,11,[3102469677055],1259⟩ (branch 378505513 6 0 .x (leaf 378526339 1 1133)) .x)) (branch 383370317 9 14205413 (branch 383202307 1 0 (branch 381066241 9 36946533 (branch 379324933 1 0 .x (tip ⟨381052927,5,[48774774654],383⟩)) .x) (branch 383369947 6 0 (leaf 383368931 2 0) .x)) (branch 389867027 5 355 (branch 386329493 6 1555907039 (leaf 383381437 2 0) .x) .x))) (.n ⟨407666863,10,[13045339615],0⟩ (.n ⟨390722651,10,[100024998655],0⟩ .x (leaf 391117729 8 231)) (.n ⟨407708227,7,[3261665815],175567⟩ .x (branch 410868751 5 1099 (branch 408522307 2 0 (leaf 408336493 7 341) .x) .x))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab310 : GoodTree := GoodTree.mk (.n ⟨415760371,13,[851477239807,13623635836924],13233350346654309⟩ (branch 414849577 5 0 (branch 411025129 11 637 .x (.n ⟨411551641,5,[13169652508],5321⟩ (leaf 411262153 2 0) (branch 412498921 1 0 (branch 411551743 5 0 .x (leaf 411718273 2 0)) .x))) (branch 415227361 10 1755 (branch 415211737 9 0 (branch 415062493 1 0 (leaf 414881791 6 0) .x) .x) (branch 415684243 9 329 (branch 415296001 2 0 .x (leaf 415547287 8 3136635115)) (branch 415759591 5 226283 (tip ⟨415746943,7,[212862434814],0⟩) .x)))) (.n ⟨422270623,9,[216202558974],0⟩ (branch 418509703 2 0 (branch 415760383 15 26526145 .x (leaf 417047971 9 18764359)) (branch 421003253 8 14401877 (branch 420183229 5 0 (leaf 418965529 1 93901) (leaf 420338029 5 489)) (branch 421131227 2 0 (leaf 421037767 5 0) (branch 422150143 7 7545 (leaf 421610467 5 8110311) .x)))) (.n ⟨423560161,8,[3388481284,13553925148],0⟩ (branch 423558979 3 2037 (branch 422320513 4 174811 .x (leaf 423491821 2 0)) (leaf 423560093 11 7059241807725543)) (branch 424179503 2 329 (leaf 424170793 9 7165) (branch 424179583 9 5069980231 .x (tip ⟨424370449,3,[3394963590],365⟩)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab311 : GoodTree := GoodTree.mk (branch 431433883 14 930567470105971 (branch 428605663 15 0 (branch 428543341 12 0 (branch 424607713 3 41065 (leaf 424447213 3 0) (branch 426819949 3 613 (leaf 424996237 4 0) .x)) (.n ⟨428561311,9,[3428490487],3029⟩ (leaf 428559721 6 48961) .x)) (branch 429657211 5 2243 (branch 429654289 3 25075 (leaf 428827519 2 32767) (leaf 429656203 4 355)) (leaf 430180249 4 0))) (branch 431488201 23 29754192595085633 .x (branch 431619487 7 1252093043 .x (leaf 431693401 1 0)))) (by decide +kernel)

private def tab309 : GoodTree := GoodTree.join ⟨424439299,9,[],0⟩ tab310 tab311 (by decide +kernel)

private def tab307 : GoodTree := GoodTree.join ⟨410918527,12,[3287348215,52597571455],64239⟩ tab308 tab309 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab313 : GoodTree := GoodTree.mk (branch 436204171 10 16630349 (.n ⟨434800883,7,[27827256510,111309026044],0⟩ (branch 432539521 10 12567527 .x (branch 432591283 3 0 (leaf 432573067 12 44993) (.n ⟨432796429,4,[3462371428],0⟩ (branch 432665371 4 0 .x (leaf 432745261 1 0)) (leaf 434456761 4 0)))) (branch 436127731 16 107413709053241614693 (branch 435890593 11 0 (branch 435141523 11 171696041567 (leaf 435137383 2 0) (branch 435786403 1 0 .x (tip ⟨435869461,1,[3486955687],0⟩))) .x) .x)) (.n ⟨438304757,15,[7181185138684],1605⟩ (branch 437574817 12 28239 (branch 436206367 10 349 (tip ⟨436204183,13,[13958533854],0⟩) (.n ⟨437503141,5,[3500025127],276699⟩ (leaf 437404213 2 0) .x)) (branch 438170353 10 7460071 (.n ⟨437957131,1,[3503657044],0⟩ (leaf 437578627 1 0) (leaf 437958163 2 0)) (.n ⟨438248737,7,[3505989895],0⟩ (leaf 438243073 2 0) (leaf 438250637 1 0)))) (branch 441024511 5 583 (.n ⟨440847871,9,[14107131868],27005⟩ (.n ⟨439191259,1,[3513530068],0⟩ (branch 438896797 2 92353 .x (tip ⟨439191001,12,[56216448124],979⟩)) (branch 439309207 9 0 (branch 439206307 3 0 (leaf 439203481 4 0) .x) (leaf 440833573 2 0))) .x) (.n ⟨441687289,8,[3533498310],434399⟩ (leaf 441074047 13 0) (.n ⟨442345087,12,[3538760695],0⟩ (leaf 441692239 6 601) .x))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab315 : GoodTree := GoodTree.mk (branch 450271189 10 0 (branch 446844547 6 0 (branch 446742523 19 26528093 (leaf 445248187 6 0) .x) (branch 448378141 5 0 (branch 447283519 13 32899388499545310671 (leaf 447283355 3 162021) (branch 448181857 2 0 .x (tip ⟨448377901,3,[14348092830],231⟩))) (branch 448717543 6 0 (leaf 448380847 2 0) .x))) (branch 452811769 6 7356747 (.n ⟨452050849,5,[14465627167,57862508668],0⟩ (branch 450363373 18 0 (leaf 450362533 3 3533) (leaf 451659931 3 229)) (branch 452250751 6 26690293 (tip ⟨452216449,10,[57883705470,926139287551],496944249⟩) (branch 452263423 6 0 .x (leaf 452603743 3 0)))) (.n ⟨453740647,6,[3629925174,58078802815],0⟩ (branch 453719311 4 131813481 (.n ⟨452814877,6,[57960304254],0⟩ .x (branch 453022081 1 0 .x (leaf 453074011 2 64581))) (.n ⟨453727711,9,[14519286748],27329⟩ (leaf 453727441 11 36755827) .x)) (.n ⟨455265409,11,[932383557628],1222623467⟩ .x (branch 456476221 9 969 (branch 455265469 6 0 .x (leaf 456365449 3 0)) .x))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab316 : GoodTree := GoodTree.mk (branch 459403831 4 869 (.n ⟨458157961,9,[3665263687],0⟩ (.n ⟨457242853,14,[14631771294],0⟩ (branch 456771313 6 42339 (.n ⟨456571219,10,[233764464127],743⟩ .x (branch 456596491 1 44383 .x (leaf 456653977 1 229))) (branch 457203553 9 589 (leaf 457165393 5 157903) .x)) (tip ⟨457278721,5,[14632919068],235⟩)) (branch 458635927 5 633 (tip ⟨458635813,9,[14676346014],6651⟩) (branch 458850293 6 1125192279547983 (branch 458636287 9 0 .x (branch 458836471 8 3396485463 (leaf 458835047 5 36782439) (leaf 458841661 2 757))) (.n ⟨459226031,2,[7347616495],0⟩ .x (tip ⟨459371659,6,[3674973271],0⟩))))) (branch 460808179 15 8941732961830351 (.n ⟨460751941,5,[14744062108],0⟩ (leaf 459406243 5 341) (leaf 460803583 5 3183)) (branch 462828641 5 0 (.n ⟨460808191,11,[14745862108,58983448444],43381⟩ .x (.n ⟨460914583,10,[14749266655],0⟩ .x (leaf 461763133 1 0))) (leaf 462864427 3 0)))) (by decide +kernel)

private def tab314 : GoodTree := GoodTree.join ⟨456482713,4,[],0⟩ tab315 tab316 (by decide +kernel)

private def tab312 : GoodTree := GoodTree.join ⟨442433311,12,[3539466487],1042342737⟩ tab313 tab314 (by decide +kernel)

private def tab306 : GoodTree := GoodTree.join ⟨432009913,12,[],74893047⟩ tab307 tab312 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab319 : GoodTree := GoodTree.mk (.n ⟨510591253,15,[66924216713215],0⟩ (.n ⟨501303049,1,[4010424388],0⟩ (.n ⟨470464039,3,[15054849244],77131⟩ (branch 466726651 5 383 (.n ⟨463022813,7,[29633460028],0⟩ (.n ⟨462985441,6,[14815534110],0⟩ .x (branch 463021183 11 495 (leaf 463014961 5 72401131) .x)) (.n ⟨463296859,6,[59301997948],43133⟩ (tip ⟨463196723,3,[7411147567],0⟩) (leaf 465892417 3 0))) (branch 468249935 7 3954415 (tip ⟨467715841,4,[14966906911],0⟩) (tip ⟨470394871,3,[15052635868],0⟩))) (.n ⟨495757849,12,[3966062790],472221107447⟩ (branch 492874873 9 0 (.n ⟨492762847,11,[3942102775],4933⟩ (tip ⟨491878201,5,[3935025607],37050987⟩) .x) (leaf 495720349 3 0)) (leaf 497373529 5 341))) (.n ⟨507447169,8,[16238309407],3047⟩ (branch 506605159 6 329 (leaf 504246151 2 0) .x) (branch 508222063 11 0 (.n ⟨507722983,12,[4159266676734],7973094107⟩ (tip ⟨507707383,7,[259946180094],0⟩) .x) (branch 509005459 2 0 (branch 508968121 3 143971 .x (tip ⟨508978669,1,[4071829350],0⟩)) .x)))) (leaf 510593689 14 0)) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab320 : GoodTree := GoodTree.mk (branch 519568417 9 0 (branch 511701181 10 1038132847 (branch 511595011 17 12297650655 (branch 511442941 16 1013019647 (tip ⟨511378561,4,[4091028484],0⟩) .x) (leaf 511611391 14 4547789035)) (branch 512945449 6 27763 (.n ⟨511705021,12,[4093640167,1047971883007],70770169⟩ (leaf 511703623 11 0) .x) (branch 517590457 6 0 (.n ⟨516026527,9,[4128212214],0⟩ (branch 513855589 1 767 .x (leaf 515893753 3 1357)) (tip ⟨517049857,5,[4136398854],0⟩)) (.n ⟨519503011,8,[265985541630],99399239156427⟩ (branch 517996531 2 0 (leaf 517901677 1 0) .x) .x)))) (.n ⟨520092673,11,[16642965534],42707⟩ (.n ⟨519962623,12,[16638803934,4259533807615],0⟩ (.n ⟨519958657,6,[4159669255],489⟩ (tip ⟨519825433,8,[266150621694],0⟩) .x) .x) (.n ⟨529017631,8,[16928564188,270857027071],231⟩ (.n ⟨525750409,13,[16824013084],7848433⟩ (.n ⟨525711673,17,[16822773534],0⟩ (tip ⟨525646777,1,[4205174215],0⟩) .x) (branch 525750727 11 16367871 .x (.n ⟨527992831,10,[1081329317887],1295466819⟩ .x (tip ⟨528150529,5,[16900816927],0⟩)))) (branch 530417023 12 15876445 (.n ⟨529785727,9,[4238285815],0⟩ (branch 529069873 3 1773 .x (tip ⟨529100161,3,[4232801284],0⟩)) (leaf 529889791 10 127083)) (branch 532554247 6 43603 (leaf 531231937 3 0) .x))))) (by decide +kernel)

private def tab318 : GoodTree := GoodTree.join ⟨510655051,14,[65363846527,1045821544447],449⟩ tab319 tab320 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab321 : GoodTree := GoodTree.mk (.n ⟨536866807,24,[281472824508415],4601⟩ (branch 532672417 15 323 .x (branch 534593503 16 11435629300327 (.n ⟨534528277,10,[1094713911295],2397⟩ (branch 534520087 4 2037 (.n ⟨533916001,2,[4271328004],0⟩ .x (leaf 533916049 5 60285)) .x) (branch 534543649 5 763 .x (tip ⟨534591487,10,[4276731894,68427710335],25073⟩))) (branch 535052143 5 7757 .x (.n ⟨536320111,2,[4290560884],0⟩ (branch 535366087 2 0 .x (leaf 535366921 4 3809)) (branch 536464129 4 28795 (leaf 536456509 1 0) .x))))) (branch 539357165 9 39371519 (.n ⟨538377619,4,[4307020948],0⟩ (.n ⟨538040917,3,[4304327335],0⟩ (branch 537180409 4 837 .x (leaf 538039099 1 0)) (leaf 538374967 5 0)) (.n ⟨538439641,12,[68920274047],1372036222843⟩ .x (leaf 538442749 5 231))) (branch 540007243 4 112987 (.n ⟨539381251,8,[4315050007],237⟩ .x (leaf 540006667 1 0)) (branch 540542833 4 0 (leaf 540527521 1 0) .x)))) (by decide +kernel)

private def tab317 : GoodTree := GoodTree.join ⟨532610821,15,[68174185087,17452591382524],0⟩ tab318 tab321 (by decide +kernel)

private def tab305 : GoodTree := GoodTree.join ⟨462982099,6,[59261708668],490684651⟩ tab306 tab317 (by decide +kernel)

private def tab281 : GoodTree := GoodTree.join ⟨369031157,16,[23617994047,96739303620607],189208120257847354357⟩ tab282 tab305 (by decide +kernel)

private def tab241 : GoodTree := GoodTree.join ⟨255850531,10,[130995471871],3059⟩ tab242 tab281 (by decide +kernel)

private def tab187 : GoodTree := GoodTree.join ⟨111312853,12,[],455⟩ tab188 tab241 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab329 : GoodTree := GoodTree.mk (branch 554115763 4 0 (branch 544216993 4 0 (.n ⟨544152703,7,[278606183934],64893⟩ (branch 544077697 11 0 (.n ⟨542277619,1,[4338220950],0⟩ .x (leaf 543924223 8 746849)) (tip ⟨544081981,10,[17410623391,278569974268],484565589⟩)) .x) (branch 550012657 10 199877485681 (branch 548947933 2 0 (branch 546593833 21 1351 (branch 544470877 4 365 (leaf 544468867 2 0) .x) (branch 547429627 2 255 .x (leaf 547837501 1 891))) (branch 549336451 9 879 (tip ⟨548962363,4,[17566795614],0⟩) (leaf 549401731 3 0))) (branch 550552033 5 0 (leaf 550500697 3 28015) (branch 551466787 6 0 (branch 550567903 9 44403 (leaf 550552063 4 26869) .x) (.n ⟨552458377,3,[4419667014],0⟩ (leaf 551501689 1 0) (leaf 554098081 3 57945)))))) (.n ⟨557627527,10,[1142021175295],0⟩ (.n ⟨557522143,11,[4567221395454],1021⟩ (.n ⟨557385727,12,[4459085814],879⟩ (tip ⟨554312551,3,[4434500407],0⟩) (leaf 557497021 1 0)) (branch 557627281 11 77317583 (leaf 557569561 9 20719454011647) .x)) (branch 561703873 13 306505 (branch 560097343 3 0 (branch 559005211 4 43981 (leaf 558391807 5 881) (leaf 559272517 5 343)) (branch 560231285 3 0 (leaf 560226845 2 0) (leaf 560232493 1 0))) .x))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab330 : GoodTree := GoodTree.mk (branch 567144217 18 189173703021 (branch 562847617 7 30319 (.n ⟨561967591,12,[4603638505470],0⟩ .x (leaf 562230547 4 0)) (branch 564641887 9 355 (branch 563784877 8 0 (tip ⟨563415253,7,[288468609535],3149⟩) (branch 563819293 5 0 .x (leaf 564638705 2 111181))) (leaf 564643505 7 633))) (.n ⟨567202177,15,[1161630058494],5321⟩ .x (leaf 567209827 10 232878340807))) (by decide +kernel)

private def tab328 : GoodTree := GoodTree.join ⟨561917443,9,[],129995⟩ tab329 tab330 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab331 : GoodTree := GoodTree.mk (.n ⟨575179063,22,[4711866884095,75389870145535],4813⟩ (branch 568328191 16 1797307501 (.n ⟨568207747,24,[4545661975],5303124453⟩ (tip ⟨567278533,10,[18152913054],0⟩) (tip ⟨568258003,3,[18184256095],0⟩)) (.n ⟨571565839,4,[4572526711],0⟩ (branch 570916181 2 0 (.n ⟨570483223,12,[18255463135],0⟩ (leaf 569899969 1 0) .x) (.n ⟨571325449,3,[18282414367],0⟩ (leaf 570937663 4 0) .x)) (.n ⟨571670527,6,[4573364215],0⟩ (leaf 571600073 8 485) (leaf 574530539 7 90695)))) (.n ⟨586149469,7,[18756783004],371⟩ (.n ⟨576155987,5,[9218495791],0⟩ (branch 575960533 6 0 (branch 575877943 15 349 (branch 575411573 3 0 (tip ⟨575282761,5,[18409048350],1907⟩) (branch 575877223 5 0 (leaf 575451833 2 0) (leaf 575877817 1 0))) (.n ⟨575949481,11,[1179544537084],3025⟩ (leaf 575938861 2 0) .x)) .x) (.n ⟨581376469,7,[297664752124],0⟩ (branch 580456151 4 0 (branch 579707209 3 1257 .x (leaf 579826771 1 0)) (tip ⟨580513459,5,[74305722750],0⟩)) (branch 586081873 5 329 (branch 581574529 6 227183 .x (branch 584482531 1 0 .x (leaf 584564473 1 0))) .x))) (.n ⟨594018293,11,[608274732030,2433098928124],10043757⟩ (.n ⟨588658207,5,[75348250495],0⟩ (leaf 586152307 7 0) (branch 594017171 12 2147562087203879761 (leaf 589377433 3 0) .x)) (.n ⟨599425013,16,[38363200831,39283917651964],113061671402024535⟩ (branch 598601257 3 0 (leaf 598459033 5 0) (leaf 598735183 4 2633)) .x)))) (by decide +kernel)

private def tab327 : GoodTree := GoodTree.join ⟨567277993,12,[],0⟩ tab328 tab331 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab334 : GoodTree := GoodTree.mk (.n ⟨613343701,8,[78507993724,314031974911],1759⟩ (.n ⟨608827459,8,[4870619671,19482478684],0⟩ (.n ⟨603905357,6,[38649942847],485⟩ (branch 599780753 3 0 (branch 599711671 5 5278556403 (leaf 599675647 10 0) .x) (branch 599783743 5 0 .x (tip ⟨602244541,3,[4817956324],188875⟩))) (branch 606989917 3 0 (branch 606539287 5 62201 .x (leaf 606876343 1 0)) (.n ⟨607726783,4,[19447257054],0⟩ .x (.n ⟨607729561,3,[4861836487,19447345951],0⟩ .x (leaf 608628469 1 0))))) (.n ⟨612783763,3,[19609080414],0⟩ (branch 611274241 10 3318636049637869 (leaf 611161591 6 0) (branch 612711373 5 0 (leaf 612366631 12 0) .x)) (branch 613116043 8 235 (leaf 612786157 3 0) (branch 613261633 5 0 (tip ⟨613232269,8,[78493730431,313974921727],24691555⟩) (leaf 613262497 4 0))))) (branch 622492211 4 1241 (branch 616083913 11 637 (branch 613609789 4 24363349 (leaf 613343743 12 0) (tip ⟨614515021,9,[4916120164],1259⟩)) (.n ⟨617608813,4,[19763482014],0⟩ (branch 617535871 5 0 (leaf 617535283 3 0) (tip ⟨617606551,4,[4940852404,19763409630],0⟩)) (branch 617610067 6 2139 .x (branch 620696059 3 0 (branch 620503651 1 229 (leaf 619239961 1 0) .x) .x)))) (branch 627504779 9 423501 (branch 626800477 4 0 (branch 624316999 9 497 (leaf 623911273 6 0) (leaf 626596261 4 0)) (branch 627471251 6 0 (tip ⟨626893091,6,[10030289454,160484631295],0⟩) .x)) (branch 629341639 2 237 (branch 628821083 10 47215 (branch 627785377 6 125799 .x (tip ⟨628820767,4,[5030566134],0⟩)) .x) (branch 632473843 6 0 (leaf 631635889 1 365) .x))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab335 : GoodTree := GoodTree.mk (.n ⟨635960131,10,[1302446348284],492856691⟩ (branch 633277537 6 743 (branch 632548627 9 5720049 .x (branch 633204001 4 495 .x (leaf 633235081 2 0))) (tip ⟨635880073,13,[20348162334],26319⟩)) (branch 635961343 17 449 .x (branch 636452863 12 7271 (leaf 636407329 2 0) .x))) (by decide +kernel)

private def tab333 : GoodTree := GoodTree.join ⟨632476129,11,[5059809031],431440509⟩ tab334 tab335 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab336 : GoodTree := GoodTree.mk (branch 652195729 6 3357393765 (branch 637529173 11 0 (.n ⟨637417453,10,[326357735935],0⟩ (branch 637227007 9 0 (leaf 636484417 5 0) (tip ⟨637391449,3,[5099131588,20396526367],0⟩)) (tip ⟨637453951,13,[326376422908],21750937104113⟩)) (branch 638240285 6 29527 (branch 637532953 18 231 .x (.n ⟨637765441,6,[5102123524],255⟩ (leaf 637634689 1 0) .x)) (.n ⟨638320153,24,[83665899094014],352739⟩ .x (branch 651264001 7 731 (leaf 638373121 4 3179) (branch 652183993 10 2139 (leaf 651264127 9 2175) .x))))) (branch 658500547 13 241 (.n ⟨656272003,9,[21000704095],371⟩ (branch 656146423 16 140085380238541 (branch 656124397 1 4479 (tip ⟨656041423,9,[335893208574],0⟩) .x) .x) (.n ⟨658369633,12,[337085252095],6854721773⟩ (.n ⟨656482303,10,[336118939135],0⟩ (tip ⟨656407321,6,[5251258567],857⟩) (branch 657457663 10 495 (leaf 657434233 1 0) .x)) (leaf 658424401 4 1524482403))) (branch 662618623 10 497 (branch 661650193 11 0 (branch 660811483 10 5117 (tip ⟨658504471,9,[5268035767],485⟩) .x) (.n ⟨662185093,9,[21189922974],108745⟩ (tip ⟨662182699,1,[5297461588],0⟩) .x)) (branch 662694943 16 5980649 (leaf 662694817 5 235) (.n ⟨665843855,6,[10653501678],3539⟩ (branch 665707459 6 3273 (tip ⟨663018845,2,[10608301516],0⟩) (tip ⟨665763845,3,[10652221518],0⟩)) .x))))) (by decide +kernel)

private def tab332 : GoodTree := GoodTree.join ⟨636483811,13,[],355⟩ tab333 tab336 (by decide +kernel)

private def tab326 : GoodTree := GoodTree.join ⟨599659267,4,[],0⟩ tab327 tab332 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab340 : GoodTree := GoodTree.mk (.n ⟨672342241,14,[21514951708,1376956909567],0⟩ (.n ⟨668995267,8,[85631394174],0⟩ (.n ⟨668226121,14,[85532943487],16040573⟩ (branch 667312969 6 241 (leaf 667296397 4 331) (branch 668119531 4 0 (leaf 667397767 2 3159) .x)) .x) (branch 670425187 12 329 (.n ⟨670166023,12,[21445312735],0⟩ (leaf 670032043 4 0) (leaf 670297093 13 0)) (.n ⟨671006719,9,[5368053751,21472215007],0⟩ (leaf 670457923 4 0) (tip ⟨671083339,5,[21474666847],235⟩)))) (.n ⟨680709607,9,[87130829695,1394093275135],0⟩ (branch 673488877 14 1363 .x (branch 673725601 4 16367845 .x (branch 677467439 1 0 (tip ⟨676233007,4,[5409864054],0⟩) (leaf 677548843 2 0)))) (branch 687603583 9 4585 (.n ⟨687082567,11,[1407145097215],329⟩ (branch 683038603 2 0 (.n ⟨682797817,3,[5462382535],0⟩ (leaf 682797583 2 0) (leaf 682931863 2 0)) (leaf 684186373 1 0)) (leaf 687517153 3 0)) (branch 688333873 9 0 .x (tip ⟨688335481,4,[5506683847],0⟩))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab341 : GoodTree := GoodTree.mk (branch 700156417 4 483 (branch 694696477 9 1257 (.n ⟨689215873,25,[1445390446493694],613⟩ .x (branch 689572339 4 0 (tip ⟨689264809,9,[5514118468],26969⟩) (branch 693241141 3 3019 .x (leaf 693758803 3 2369)))) (branch 698567329 1 0 (.n ⟨696087187,15,[1425586558975,22809384943615],533843⟩ (branch 695639533 1 0 (leaf 695637889 3 1818257753) (leaf 695650339 7 12255249233)) (branch 698119103 3 591 (leaf 697057213 3 577) (tip ⟨698473777,11,[89404643454],0⟩))) (.n ⟨698699389,11,[5723745394687],2139⟩ (leaf 698694229 10 718651721) (branch 698870443 2 0 (leaf 698747893 1 0) (leaf 699831341 5 3451))))) (.n ⟨703507937,6,[45024507967],8462034911⟩ (branch 702459155 7 0 (.n ⟨701699611,8,[89817550207],4809⟩ (tip ⟨701525983,12,[22448831455],0⟩) (leaf 702058801 1 0)) (.n ⟨702545317,13,[5620362535,1438812809215],26829⟩ (tip ⟨702460159,8,[359659601407],857⟩) (branch 703105271 3 189121 (leaf 702545915 5 1641) (leaf 703187573 4 0)))) (.n ⟨705393373,9,[361161406975],5109⟩ (branch 703652809 10 63096734829 (leaf 703592483 3 0) (.n ⟨705182449,9,[22565838364],7125977041⟩ .x (leaf 705341813 2 32507))) (branch 711032431 10 0 (branch 706665973 5 276339 (branch 706017097 1 0 .x (branch 706044943 1 0 .x (leaf 706171117 1 1387))) (.n ⟨711017761,8,[5688142087,22752568350],3285⟩ (tip ⟨709541761,3,[5676334087],125817⟩) .x)) (.n ⟨711032597,4,[45506086204],0⟩ .x (tip ⟨711802249,3,[22777671964],0⟩)))))) (by decide +kernel)

private def tab339 : GoodTree := GoodTree.join ⟨689051647,15,[],0⟩ tab340 tab341 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab342 : GoodTree := GoodTree.mk (branch 721329463 14 0 (branch 718339123 5 0 (branch 715040843 5 0 (branch 714856447 10 15980123 (branch 714407573 8 7120038233 (branch 712245229 1 0 (leaf 711911947 3 0) (branch 712731493 1 0 .x (leaf 714276133 1 0))) .x) (branch 714857791 12 540393 .x (.n ⟨714942931,8,[366050780668],323⟩ .x (leaf 714942967 11 0)))) (.n ⟨715778731,8,[5726229847],195303⟩ (leaf 715125917 5 0) (branch 717871183 14 235 (leaf 716378611 1 0) (branch 717872143 2 0 .x (leaf 717881173 3 0))))) (.n ⟨721283713,15,[369297261055,5908756176895],1641⟩ (branch 719463487 5 48721 (tip ⟨718360021,6,[5746880167],0⟩) (branch 719812087 11 0 (tip ⟨719779849,2,[5758238788],0⟩) .x)) .x)) (.n ⟨721418869,13,[1477465843708],20529493⟩ .x (branch 723523711 15 121399108905826891 (branch 723444943 5 0 (leaf 723437311 1 0) .x) (.n ⟨726382057,9,[1487630452734],5731⟩ (.n ⟨724655221,3,[23188967070],365⟩ .x (leaf 726343201 1 0)) (tip ⟨732296213,7,[11716739404,46866957630],0⟩))))) (by decide +kernel)

private def tab338 : GoodTree := GoodTree.join ⟨711817159,8,[],0⟩ tab339 tab342 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab344 : GoodTree := GoodTree.mk (branch 738197503 16 341 (branch 738191861 13 0 (branch 732428939 6 0 (tip ⟨732340801,5,[5858726404],803369577⟩) .x) (leaf 738196051 16 96099)) (branch 756315607 8 241 (.n ⟨749336509,6,[5994692070],0⟩ (branch 748300723 9 189673 (.n ⟨742454827,2,[5939638614],0⟩ (leaf 739806287 1 0) (leaf 748300537 4 0)) (branch 749325481 17 3483288421 .x (.n ⟨749336449,5,[95915065471],0⟩ (leaf 749333791 5 189821) .x))) (.n ⟨755141791,9,[6041134327],3948873⟩ (.n ⟨755098573,9,[24163154335],0⟩ (leaf 754792459 4 81917) .x) (.n ⟨755236861,11,[6041894887],0⟩ .x (leaf 756183739 3 4969)))) (branch 763668949 10 603 (.n ⟨757096141,4,[24227076508],0⟩ (branch 757027931 9 497 (tip ⟨756938501,3,[12111016015],0⟩) (tip ⟨757028863,9,[24224923614],0⟩)) (.n ⟨762126979,7,[6097015831],5427659⟩ (branch 757586191 2 0 (leaf 757117057 2 0) (branch 758654473 3 0 .x (tip ⟨762103807,6,[97549287295],867⟩))) (tip ⟨762270631,10,[97570640767],3667⟩))) (branch 772337581 4 0 (.n ⟨766740623,10,[12267849964,49071399868],6381⟩ (tip ⟨766405249,9,[392399487484],425706949⟩) (leaf 766760191 6 0)) (.n ⟨779686457,9,[798398931967],2397⟩ .x (branch 781355863 7 0 (leaf 781352891 1 0) (branch 782221303 13 0 .x (leaf 815318143 1 0)))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab346 : GoodTree := GoodTree.mk (branch 824717017 14 603 (.n ⟨820839961,24,[6724320960511],7120803193045229⟩ (branch 816672889 3 0 (leaf 815416453 6 881) (leaf 817060291 2 0)) (.n ⟨821837053,11,[26298785695],721⟩ .x (.n ⟨823519093,4,[26352610974],0⟩ (leaf 823358203 4 0) (tip ⟨823525273,6,[26352808735],0⟩)))) (.n ⟨836708449,11,[107098681470],118197235433727⟩ (.n ⟨831383353,11,[6810692427775],44911⟩ (branch 830438881 2 0 (branch 825024499 1 0 (branch 824970847 12 341 .x (leaf 825022861 1 0)) (branch 829648507 4 0 (leaf 829371587 3 0) (leaf 830159503 1 0))) (branch 830540449 5 7879 (.n ⟨830486401,2,[6643891207],0⟩ (leaf 830482591 4 1641) .x) .x)) (.n ⟨831518389,2,[6652147110],0⟩ (branch 831514363 5 0 (tip ⟨831418471,2,[6651347764],0⟩) .x) (.n ⟨831519091,7,[106434443647],0⟩ .x (branch 832392077 5 0 .x (leaf 834095233 1 0))))) (.n ⟨838193221,3,[26822183071],0⟩ (branch 837022393 12 3283 (leaf 836949121 1 0) .x) (branch 842004119 8 0 (.n ⟨841492657,1,[6731941254],0⟩ (leaf 840347189 5 0) (leaf 841698469 1 0)) (leaf 842260063 4 0))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab347 : GoodTree := GoodTree.mk (branch 862871881 13 27987 (.n ⟨848894407,9,[108658484094],1345⟩ (branch 848857903 3 294103 (branch 848322619 4 0 (branch 844639363 1 0 .x (tip ⟨847120321,8,[108431401084],60381⟩)) (branch 848325937 8 733 .x (leaf 848676853 5 254017))) (.n ⟨848893609,10,[1738534111231],0⟩ (leaf 848892013 10 0) .x)) (branch 857070301 15 168312979805 (branch 856549723 4 0 (.n ⟨856131511,5,[109584833407],111607⟩ (branch 850911049 1 0 (leaf 849928831 3 1533077731) .x) .x) (branch 856566343 8 2602705259 .x (leaf 856684141 1 0))) (branch 857171641 3 0 (tip ⟨857122621,11,[7021548511228],1483140200725824865⟩) (branch 857587033 14 3322063 .x (leaf 860283031 1 0))))) (branch 862975579 11 3822091591775093 .x (branch 865599487 5 0 (branch 865597837 4 31465 (branch 865440979 4 0 (.n ⟨863365879,3,[6906927028,27627708127],0⟩ (leaf 863236831 2 0) .x) (tip ⟨865488871,4,[6923910967,27695643871],0⟩)) .x) (.n ⟨871572679,7,[6972581428],4059⟩ (branch 870465761 6 172797 (branch 869600369 2 0 .x (branch 869744641 1 0 .x (tip ⟨870026989,1,[6960215911],0⟩))) (leaf 870502721 6 0)) (branch 871779523 10 189821 (leaf 871753867 3 0) .x))))) (by decide +kernel)

private def tab345 : GoodTree := GoodTree.join ⟨844299859,11,[108070381948],1139⟩ tab346 tab347 (by decide +kernel)

private def tab343 : GoodTree := GoodTree.join ⟨815369977,4,[],237⟩ tab344 tab345 (by decide +kernel)

private def tab337 : GoodTree := GoodTree.join ⟨732336737,7,[46869551167],2405564123⟩ tab338 tab343 (by decide +kernel)

private def tab325 : GoodTree := GoodTree.join ⟨665845759,9,[],6627⟩ tab326 tab337 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab351 : GoodTree := GoodTree.mk (.n ⟨876609463,11,[28051502815],0⟩ (branch 874285519 10 226939 (.n ⟨872408563,14,[446673184254],15296584177⟩ .x (tip ⟨872413567,13,[111668936575],495⟩)) (branch 876497473 9 2275 (branch 875161067 8 323 (.n ⟨874340093,12,[14325188083708],13913051⟩ .x (branch 875122687 5 0 (branch 875007451 6 979 (leaf 875006281 4 0) .x) .x)) (branch 876432643 8 2183909236931 (branch 875631943 3 2517 .x (leaf 876237073 1 0)) .x)) (branch 876602639 5 341 (.n ⟨876501673,9,[448768856574],857⟩ .x (tip ⟨876502517,6,[56096161087],535407⟩)) (leaf 876607009 6 2119)))) (branch 890393431 17 5718483 (branch 884690173 11 1260430031 (.n ⟨877952671,13,[7023621364],0⟩ (tip ⟨877952629,9,[7023621031,112377936511],0⟩) (branch 883374577 12 45407 (branch 881933161 2 0 (tip ⟨877953667,1,[7023629335],0⟩) .x) (leaf 883546033 2 0))) (branch 888498859 4 0 (.n ⟨884866621,17,[28995309436927],6783⟩ (leaf 884860321 2 0) (leaf 886066303 6 0)) (branch 890391067 6 29901 (.n ⟨888607777,5,[113741795454],887⟩ (tip ⟨888607219,4,[7108857748],0⟩) (branch 888607807 4 0 (tip ⟨888607789,3,[7108862310],58991⟩) (branch 889692353 2 597 .x (leaf 890365303 1 0)))) (tip ⟨890393389,5,[113970353791],737⟩)))) (.n ⟨890415061,10,[113973127807],485⟩ .x (branch 890496331 11 0 .x (tip ⟨893485003,9,[28591520095],3227239⟩))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab353 : GoodTree := GoodTree.mk (.n ⟨903429607,14,[7227436855],24913⟩ (branch 897426877 3 0 (.n ⟨894686509,4,[7157492070],0⟩ (leaf 894566719 10 416825579) (.n ⟨896371969,5,[7170975751,114735612031],0⟩ (tip ⟨894708223,5,[28630663134],0⟩) (branch 897379993 8 3953245 (leaf 896756251 1 0) .x))) (branch 900724207 9 7307626531785 (branch 897786935 8 365 (leaf 897447961 1 0) (tip ⟨900588841,5,[7204710727,28818842910],365⟩)) (branch 900726751 11 3153 .x (branch 901048831 6 0 .x (leaf 903311671 1 0))))) (branch 912750361 7 0 (branch 907446607 4 0 (branch 905839321 5 684803649 (branch 905780611 11 341 (leaf 904520971 1 0) (tip ⟨905820007,4,[7246560054],0⟩)) (branch 905865661 6 0 .x (leaf 906148009 2 0))) (branch 910504529 2 0 (branch 910104241 6 255 (leaf 907481293 5 0) .x) (leaf 911857123 3 0))) (.n ⟨913516831,21,[7483529879551],272844407311633451829445⟩ (branch 912883201 4 42965 (.n ⟨912760831,5,[29208346588],58873⟩ .x (leaf 912798463 2 0)) (leaf 912961303 10 235)) .x))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab354 : GoodTree := GoodTree.mk (branch 934584403 3 0 (branch 921447631 4 231 (branch 918449081 10 2119 (.n ⟨917700541,9,[1879450707964],349⟩ (leaf 917396089 2 25311) .x) (leaf 918811091 5 0)) (branch 926441641 4 6079827 (branch 921644203 9 0 (leaf 921495691 3 0) (.n ⟨926384111,6,[237154332415],0⟩ (leaf 921822343 2 0) (tip ⟨926419789,2,[7411358310],0⟩))) (branch 933446509 6 0 (branch 926754313 5 78043 .x (leaf 932076049 1 453)) (tip ⟨933722641,11,[29879124510,119516498044,7649055875070],1759⟩)))) (branch 991515697 15 11128476296291 (.n ⟨941162371,16,[1927500535804],390009⟩ (branch 936499535 4 0 (leaf 935304739 1 0) (leaf 936500473 1 0)) (branch 983732083 4 0 (branch 942768457 1 0 .x (branch 983708041 1 231 .x (leaf 983723017 1 0))) (.n ⟨985749691,4,[7885997527],0⟩ (.n ⟨983784931,8,[7870279447,125924471167],7891⟩ (leaf 983766493 1 0) .x) (leaf 985806847 5 226283)))) (.n ⟨1015414657,7,[129973076095],0⟩ (branch 995178523 4 0 .x (branch 1014410641 1 6517 (branch 1006485409 1 0 (leaf 995179093 4 0) (branch 1014408793 4 0 (leaf 1013148469 1 0) .x)) (tip ⟨1014720319,5,[32471050204],4443⟩))) (branch 1015500793 7 0 .x (leaf 1018033717 4 0))))) (by decide +kernel)

private def tab352 : GoodTree := GoodTree.join ⟨914653183,12,[],32507⟩ tab353 tab354 (by decide +kernel)

private def tab350 : GoodTree := GoodTree.join ⟨893688967,5,[],999⟩ tab351 tab352 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab356 : GoodTree := GoodTree.mk (.n ⟨1031669641,10,[8253357127,33013428511,528214856188],0⟩ (branch 1023408163 11 231 (branch 1022883937 10 627 (leaf 1022755171 7 0) (tip ⟨1023279391,10,[523919048188],113131879⟩)) (.n ⟨1023410041,14,[130996485247,523985940988,2095943763967],329⟩ (tip ⟨1023408223,9,[32749063135],0⟩) (.n ⟨1024339207,6,[8194713655],0⟩ .x (leaf 1025944393 1 0)))) (branch 1035370477 8 0 (.n ⟨1032056737,10,[8256453894],2139⟩ (.n ⟨1032052927,4,[8256423414],0⟩ (leaf 1031921983 4 0) (branch 1032053023 4 0 .x (leaf 1032053053 8 0))) (.n ⟨1034281261,9,[33097000351],0⟩ .x (leaf 1035179251 2 0))) (branch 1039587403 8 0 (leaf 1039135843 9 0) (leaf 1039603783 9 0)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab357 : GoodTree := GoodTree.mk (branch 1070263489 4 5713 (.n ⟨1059702271,11,[2170270251007],1192044373573⟩ (.n ⟨1039980547,11,[133117510014],0⟩ (branch 1039790113 12 2911 .x (leaf 1039794337 4 108279)) (branch 1040179177 8 1247 (leaf 1039996897 1 991) (branch 1058107129 4 0 (branch 1051442659 8 7388053739 .x (.n ⟨1051500691,11,[8613893660670],130555⟩ .x (tip ⟨1057943641,1,[8463549127],0⟩))) (.n ⟨1058120233,3,[33859847454],0⟩ .x (leaf 1059566689 3 597))))) (.n ⟨1068460927,12,[2188207978495],0⟩ (.n ⟨1066237939,12,[34119614044,8734621196284],0⟩ (.n ⟨1060830151,8,[8486641207],235⟩ (leaf 1060750393 4 123993) (leaf 1065107671 8 51149591462117)) (leaf 1068110257 4 0)) (.n ⟨1069182973,10,[547421682174],0⟩ (.n ⟨1069151521,5,[136851394687],0⟩ (tip ⟨1069031983,5,[34209023455],0⟩) .x) (branch 1070104183 15 0 (branch 1070063383 7 0 (leaf 1069215871 6 597) (leaf 1070069767 3 0)) .x)))) (.n ⟨1073602561,14,[8588820487],16076456740075⟩ (.n ⟨1072843771,15,[8582750167],24887679⟩ (branch 1070880673 2 0 (tip ⟨1070294405,2,[17124710479],0⟩) (tip ⟨1071316993,5,[34282143775],0⟩)) (leaf 1072858723 1 0)) .x)) (by decide +kernel)

private def tab355 : GoodTree := GoodTree.join ⟨1039786243,9,[],978927989⟩ tab356 tab357 (by decide +kernel)

private def tab349 : GoodTree := GoodTree.join ⟨1021186891,22,[32677980511],3954025⟩ tab350 tab355 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab360 : GoodTree := GoodTree.mk (.n ⟨1114771453,19,[2337845182201855],2071445983⟩ (branch 1082820337 1 0 (.n ⟨1078556569,11,[552220963327],7509998205⟩ (.n ⟨1076879257,4,[8615034054],0⟩ (branch 1075213819 2 0 (branch 1074144245 7 633 (leaf 1073819539 2 43715) .x) (branch 1076755069 3 627 (leaf 1076082109 2 0) .x)) (branch 1076887123 8 0 (tip ⟨1076884471,3,[8615075767,34460303071],0⟩) (leaf 1078551559 2 0))) (.n ⟨1078722559,12,[8836895203324],3169238247⟩ (.n ⟨1078685791,7,[552287124988],0⟩ (leaf 1078586765 5 0) (tip ⟨1078721737,2,[8629773894],0⟩)) (.n ⟨1078762501,10,[34520400031,552326400508],1619⟩ .x (.n ⟨1079934721,3,[34557911071],0⟩ .x (leaf 1082820223 6 0))))) (branch 1091431777 4 0 (branch 1083813979 8 45807 (branch 1083243367 5 110175 (leaf 1083235177 1 1529) .x) (branch 1088238973 4 1011 (.n ⟨1083871891,5,[34683900508],0⟩ .x (tip ⟨1087649257,7,[8701194055],0⟩)) (branch 1088636041 1 1755 (leaf 1088431843 5 0) (branch 1088807017 4 0 (leaf 1088671141 2 0) (leaf 1088944099 4 3019))))) (branch 1108554577 7 0 (branch 1104343501 9 355 (.n ⟨1097404333,3,[35116938654],0⟩ (leaf 1095674959 2 0) .x) (.n ⟨1106608927,10,[141645942655],0⟩ (tip ⟨1106045209,1,[8848361670],0⟩) .x)) (.n ⟨1108625041,6,[8869000327],255⟩ (tip ⟨1108573729,3,[35474359324],0⟩) (leaf 1108940353 5 161519))))) (branch 1123547041 14 180544413242311253 (branch 1123405603 11 100581731 (.n ⟨1115283139,4,[35689060447],0⟩ (.n ⟨1114994257,2,[8919954054],0⟩ (leaf 1114979233 1 0) .x) (tip ⟨1117886893,3,[35772380575],0⟩)) .x) .x)) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab361 : GoodTree := GoodTree.mk (branch 1124073463 24 0 (.n ⟨1124071261,14,[2302097942527],663897⟩ .x (leaf 1124071327 23 12501227)) (.n ⟨1136647441,11,[2327853959167],108970871⟩ (branch 1134154297 9 493189723 (.n ⟨1126680241,4,[9013441927],0⟩ (.n ⟨1125435391,9,[2304891680767],444191817431⟩ .x (branch 1125549883 8 41329 (leaf 1125489367 3 97277) .x)) (.n ⟨1129160959,11,[9033287670],3581947⟩ (leaf 1126840753 4 2149) (leaf 1129287613 9 0))) (branch 1134419113 9 359 (branch 1134335107 4 0 .x (tip ⟨1134396163,9,[580810835455],507⟩)) (leaf 1136415493 11 237))) (branch 1150357303 9 0 (branch 1143332333 5 483 (branch 1143201427 4 0 (branch 1140841967 2 2119 .x (leaf 1141692841 1 4601)) .x) (leaf 1143341053 7 0)) .x))) (by decide +kernel)

private def tab359 : GoodTree := GoodTree.join ⟨1123549183,21,[575257181695],3404867⟩ tab360 tab361 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab365 : GoodTree := GoodTree.mk (branch 1151965081 6 975 (branch 1151899093 9 0 (branch 1151842273 7 27719 (leaf 1150562977 2 0) .x) (leaf 1151959723 5 0)) (.n ⟨1172163187,9,[9377305494,150036887935],485⟩ (branch 1160819329 3 0 (.n ⟨1159759813,5,[37112314014],0⟩ (branch 1159756417 5 1011 (leaf 1156106299 3 331) .x) (leaf 1159798753 3 0)) (branch 1172160379 3 0 (branch 1160894047 5 2350367959 (leaf 1160889619 2 0) (branch 1169287003 1 0 .x (leaf 1171880359 2 3451))) .x)) (.n ⟨1178749357,9,[9429994855],0⟩ .x (.n ⟨1186586623,13,[37970771935],597⟩ (leaf 1186449967 5 0) .x)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab366 : GoodTree := GoodTree.mk (.n ⟨1199570933,9,[76772539708],0⟩ (branch 1189483327 9 4223 (branch 1188036607 10 349 (leaf 1188034331 9 0) (branch 1189483303 15 231 (leaf 1188114337 3 0) .x)) (.n ⟨1189981237,10,[152317598334,2437081573375],0⟩ (leaf 1189793693 5 0) (.n ⟨1199423357,2,[19190773710],0⟩ (.n ⟨1197473791,6,[38319161308],27881⟩ .x (tip ⟨1198628869,3,[38356123807],0⟩)) (leaf 1199567473 2 0)))) (branch 1217143423 3 27887 (branch 1213972861 2 0 (branch 1207815067 2 0 (branch 1205963449 3 0 (branch 1205959123 4 0 (leaf 1205401069 1 0) .x) (leaf 1206431137 3 146935)) (branch 1213078513 5 0 .x (leaf 1213948867 4 0))) (branch 1215329951 6 4289 (branch 1214890273 4 25033 (leaf 1214014777 4 0) .x) (leaf 1215459019 3 38813937))) (branch 1217653489 7 124741 (leaf 1217256871 1 0) (.n ⟨1224579073,4,[39186530334],0⟩ (branch 1217654917 8 0 .x (tip ⟨1224336769,2,[9794694151],0⟩)) (branch 1225021297 3 0 (leaf 1224734359 1 235) .x))))) (by decide +kernel)

private def tab364 : GoodTree := GoodTree.join ⟨1187801483,1,[],0⟩ tab365 tab366 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab367 : GoodTree := GoodTree.mk (branch 1264945273 10 76281 (.n ⟨1245989761,7,[9967918084],961⟩ (.n ⟨1235069977,3,[9880559815],0⟩ (branch 1233976717 5 504173 (.n ⟨1231947169,12,[10092111208444],231⟩ (.n ⟨1229030041,11,[10068214095868],534203469⟩ (leaf 1225572343 9 41927039) .x) .x) (tip ⟨1234604857,10,[9876838855],113011⟩)) (.n ⟨1235222497,8,[158108479615],44271⟩ (branch 1235217493 8 31146833 (leaf 1235070547 8 1133) .x) (leaf 1241463481 8 231))) (.n ⟨1255321793,10,[20085148687,1285449516031],857⟩ (branch 1253289841 1 1253 (branch 1250776633 3 0 (branch 1249004623 3 63427 .x (leaf 1250738329 2 3545)) (branch 1250778169 4 0 .x (leaf 1251207553 1 0))) (branch 1253563693 10 0 .x (leaf 1254378721 1 6889))) (branch 1263146947 4 0 (branch 1262499871 7 0 (branch 1257648127 11 114665 .x (leaf 1261831741 1 0)) (leaf 1263116203 8 453)) (leaf 1264875277 13 229)))) (.n ⟨1271767423,15,[10418318729215],160832842482917⟩ (.n ⟨1266276931,3,[10130215447],0⟩ (branch 1265104531 10 18942995422169159 (tip ⟨1264947559,8,[10119580468],2037⟩) (branch 1265182657 1 0 .x (leaf 1266258241 1 0))) (tip ⟨1271766211,9,[40696518751],61397⟩)) (leaf 1271919049 12 2040954185))) (by decide +kernel)

private def tab363 : GoodTree := GoodTree.join ⟨1225422619,8,[627416380927],0⟩ tab364 tab367 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab368 : GoodTree := GoodTree.mk (branch 1324370167 8 147289 (branch 1275065983 11 4288721731 (.n ⟨1275058669,13,[10200469348,2611320154111],153279832573285⟩ (branch 1272971263 14 25849 .x (leaf 1274910943 6 583)) .x) (branch 1312290361 10 98154955237 (branch 1281726697 3 27107 (.n ⟨1276638845,6,[20426221519,326819544316],0⟩ (branch 1276484953 4 0 (.n ⟨1275530881,5,[40816988190],731⟩ (leaf 1275515299 3 68244085) .x) .x) (tip ⟨1281726631,5,[41015252188,164061008767],6599⟩)) (.n ⟨1304335261,9,[166954913404],25276700246245⟩ (.n ⟨1282490401,7,[41039692830],0⟩ .x (branch 1283968603 1 0 (leaf 1283908627 2 7793) (branch 1291748071 1 0 .x (tip ⟨1294182451,3,[10353459604],174575⟩)))) (leaf 1304372593 3 0))) (branch 1315035343 7 0 (branch 1312806823 10 2775 (leaf 1312649383 13 483) (branch 1314788203 4 0 (leaf 1312814641 8 5620715) .x)) (.n ⟨1316583553,8,[674090779134],751⟩ .x (branch 1321805011 3 48237 (leaf 1317008941 7 3927884755) .x))))) (branch 1329870721 8 0 (.n ⟨1325397457,9,[2714413991934],0⟩ (.n ⟨1325258881,15,[2714130188287],16596699432307⟩ (tip ⟨1324408831,5,[169524330367],0⟩) .x) (branch 1325881567 6 61125 (leaf 1325805781 3 879) (leaf 1326042559 5 0))) (branch 1334909977 1 0 (.n ⟨1331690377,16,[43636830273534],123028323⟩ (branch 1331527055 6 28760177 .x (tip ⟨1331550289,6,[10652402310],0⟩)) (leaf 1334623987 4 0)) (branch 1340601859 2 60515 (branch 1340173543 23 2131879768671181 (branch 1336320695 5 11473645911 .x (leaf 1337980873 3 229)) (leaf 1340433097 7 0)) (branch 1342012159 11 4872039834614511 .x (.n ⟨1342013437,10,[2748443518975],0⟩ .x (.n ⟨1344984481,3,[10759875844],0⟩ .x (leaf 1346731153 3 721)))))))) (by decide +kernel)

private def tab362 : GoodTree := GoodTree.join ⟨1272742153,12,[],483⟩ tab363 tab368 (by decide +kernel)

private def tab358 : GoodTree := GoodTree.join ⟨1150388129,11,[],0⟩ tab359 tab362 (by decide +kernel)

private def tab348 : GoodTree := GoodTree.join ⟨1073733343,25,[140736376733695],255⟩ tab349 tab358 (by decide +kernel)

private def tab324 : GoodTree := GoodTree.join ⟨871889281,18,[27900456988],489⟩ tab325 tab348 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab374 : GoodTree := GoodTree.mk (branch 1374913543 10 229 (.n ⟨1364461603,9,[698604340734],0⟩ (branch 1361418727 11 0 (branch 1355405909 2 0 (leaf 1354749533 5 278489) .x) (branch 1361667583 5 32623 .x (tip ⟨1363764481,1,[10910115844],0⟩))) (branch 1367697601 3 125055 (.n ⟨1367334721,9,[2800301508607],5587199⟩ (branch 1364463103 10 3679 .x (branch 1365595153 1 0 .x (leaf 1365773347 1 174043))) .x) (branch 1374247681 5 0 (branch 1368372667 2 0 (leaf 1367775397 1 0) (leaf 1372301311 5 30823)) .x))) (branch 1378431751 4 0 (branch 1375207423 9 0 (.n ⟨1375204801,9,[176026214524],73095001⟩ (branch 1375031683 9 255 (branch 1374955573 2 0 .x (leaf 1374965833 2 0)) .x) (leaf 1375207381 4 0)) (branch 1378101247 11 7913707 (leaf 1376016289 1 0) (branch 1378374931 6 495 .x (leaf 1378426729 2 857)))) (.n ⟨1387390909,8,[44396509084],495⟩ (.n ⟨1386482239,10,[2839515625471],0⟩ (branch 1379144659 10 77169 (leaf 1378507717 11 333155323495) .x) (leaf 1387357141 8 5423459)) (.n ⟨1392174307,8,[11137394455],1495⟩ (branch 1389485563 2 0 (branch 1389382843 2 0 (leaf 1387517539 4 0) .x) (leaf 1389665281 3 27237)) (branch 1397492353 2 0 (branch 1396263679 1 0 (leaf 1394039617 2 5215) (leaf 1397399551 4 1345)) (leaf 1399366867 2 0)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab375 : GoodTree := GoodTree.mk (branch 1422035521 7 5627627 (branch 1405080785 11 546214521087 (.n ⟨1403124799,21,[11224998390,2873599588348],589⟩ (.n ⟨1403019697,4,[11224157575],0⟩ (leaf 1400302723 4 0) (tip ⟨1403095609,3,[44899059487],0⟩)) (.n ⟨1404128627,4,[22466058028],178649⟩ (.n ⟨1403129911,8,[11225039287,179600628604,718402514430],0⟩ .x (branch 1403445181 2 0 .x (leaf 1404043883 2 0))) (tip ⟨1404920315,6,[89914900158],715⟩))) (branch 1418545931 6 0 (.n ⟨1412341663,10,[723118931454],0⟩ (.n ⟨1405090633,7,[44962900254],0⟩ .x (leaf 1408466411 4 0)) (.n ⟨1412511433,8,[45200365855],0⟩ .x (branch 1414438027 5 0 (leaf 1412512277 1 0) (tip ⟨1417653247,4,[11341225974],0⟩)))) (branch 1421562181 3 341363 (branch 1421561329 5 28918831928551 (leaf 1418547317 5 96192213) .x) (leaf 1421887181 5 1133)))) (branch 1431308287 16 47425 (branch 1427664457 7 0 (branch 1422070753 4 589 (branch 1422066553 2 0 (leaf 1422065117 3 495) .x) (branch 1424490379 3 0 (leaf 1422147583 8 507) (leaf 1425495751 5 1363))) (.n ⟨1430081677,9,[11440653414],0⟩ (branch 1429715407 7 0 (.n ⟨1428346267,4,[11426770135],0⟩ .x (tip ⟨1428354709,2,[11426837668],0⟩)) (tip ⟨1429716991,11,[732015099391,11712241590271],15942235⟩)) (branch 1430253541 8 577 (leaf 1430246411 3 0) .x))) .x)) (by decide +kernel)

private def tab373 : GoodTree := GoodTree.join ⟨1399665349,4,[],0⟩ tab374 tab375 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab376 : GoodTree := GoodTree.mk (branch 1442829181 18 2284146367396077849429 (.n ⟨1442396833,13,[46156698655],341⟩ (branch 1436453593 12 961 (branch 1432935799 6 4419 (.n ⟨1431557419,16,[183239349628],125363241325⟩ .x (tip ⟨1431557461,8,[183239355007],0⟩)) (leaf 1435957867 3 0)) (.n ⟨1438173571,4,[11505388564,46021554271],0⟩ (branch 1436678203 4 25707 .x (branch 1437908251 4 29659 (leaf 1436720041 6 0) (tip ⟨1438173019,3,[11505384150],0⟩))) (.n ⟨1439593021,8,[737071626750],7763016765023⟩ .x (leaf 1441742227 2 603)))) (.n ⟨1442576341,12,[46162442910,2954396346364,11817585385471],5871⟩ .x (leaf 1442576383 11 239091))) (branch 1464856481 8 0 (branch 1449275053 12 620881 (.n ⟨1447067089,7,[46306146844],763855⟩ (leaf 1446889327 8 90865) (tip ⟨1449270079,13,[11594160628,46376642527,47489681948668],241⟩)) (branch 1452759961 4 20629215 (.n ⟨1449389353,5,[46380459294],0⟩ .x (.n ⟨1449396121,2,[11595168967],0⟩ .x (leaf 1452709549 1 0))) (branch 1453078987 3 0 (tip ⟨1453009801,2,[11624078407],0⟩) (leaf 1462033891 6 2383893353)))) (branch 1476392191 15 86343700673 .x (leaf 1478234029 3 0)))) (by decide +kernel)

private def tab372 : GoodTree := GoodTree.join ⟨1431388171,3,[],0⟩ tab373 tab376 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab379 : GoodTree := GoodTree.mk (branch 1510280701 12 238106100727 (branch 1498629421 4 694199127 (.n ⟨1498395361,10,[767178424830],5103⟩ (branch 1496602613 9 1365 (.n ⟨1490994131,9,[23855906095],837⟩ (branch 1479612121 1 0 .x (leaf 1484913109 1 0)) (tip ⟨1495790879,6,[95730616255],0⟩)) (branch 1497701983 6 0 .x (tip ⟨1497972001,3,[11983776007],0⟩))) (branch 1498400863 6 0 (leaf 1498400737 3 0) (leaf 1498624003 1 0))) (branch 1509492769 8 7490683263 (branch 1498672771 9 603 .x (.n ⟨1498672951,6,[47957534428],0⟩ .x (leaf 1498673017 7 0))) (branch 1510149769 7 6109 .x (branch 1510197109 4 5109 .x (leaf 1510197151 6 0))))) (branch 1510470847 12 0 (branch 1510340071 12 255 (tip ⟨1510283581,9,[48329074590],0⟩) (leaf 1510343677 7 0)) (.n ⟨1512376861,3,[48396059551],0⟩ (leaf 1510473721 12 5590877) (branch 1513907011 10 0 (branch 1512526633 6 0 .x (leaf 1513876991 4 195823)) (.n ⟨1514052881,3,[24224846095],0⟩ .x (leaf 1514103733 2 0)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab380 : GoodTree := GoodTree.mk (.n ⟨1562899547,10,[25006392750],60573961167⟩ (.n ⟨1550692081,4,[12405536644],0⟩ (branch 1532809609 7 42979 (branch 1517204615 7 3821 .x (.n ⟨1524211669,8,[195099093628],0⟩ .x (branch 1524253957 7 0 .x (branch 1524369673 1 0 .x (leaf 1527380863 6 0))))) (branch 1533481301 9 1377 (branch 1533245219 2 0 .x (leaf 1533475597 3 0)) (tip ⟨1545601013,4,[24729616207],1363⟩))) (branch 1559822561 8 743 (leaf 1559459917 10 515853275) (branch 1562702801 7 0 (leaf 1560018581 3 0) (branch 1562759533 13 91475 (leaf 1562703553 4 0) .x)))) (branch 1662720643 7 4701 (branch 1649942527 8 1777 (.n ⟨1634037151,8,[52289188831],0⟩ (branch 1631259247 6 0 (branch 1630830367 12 11995206091 (leaf 1630729657 3 0) .x) .x) (.n ⟨1643675647,7,[210390482814],96235⟩ (.n ⟨1634089411,4,[52290861151],0⟩ .x (branch 1634175421 1 0 .x (leaf 1641574729 2 0))) (leaf 1649402803 11 3117531615))) (branch 1660883407 10 0 (branch 1660754239 2 0 (leaf 1660554361 1 0) .x) (leaf 1662182899 8 11813347))) (.n ⟨1673410819,7,[856786339324],0⟩ (.n ⟨1663038169,8,[13304305348],339770422011⟩ (leaf 1662736963 3 383) (branch 1668288451 10 3301 .x (leaf 1668288511 4 41051))) (.n ⟨1673616409,10,[13388931271,53555725084],7652173⟩ .x (branch 1681004501 1 0 (branch 1675457533 3 0 (branch 1673628769 3 0 .x (leaf 1673744953 1 0)) (branch 1675867441 3 45635 .x (tip ⟨1676091007,4,[13408728055],0⟩))) (tip ⟨1682984827,6,[13463878615],0⟩)))))) (by decide +kernel)

private def tab378 : GoodTree := GoodTree.join ⟨1515172111,1,[],177745⟩ tab379 tab380 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab381 : GoodTree := GoodTree.mk (branch 1725742939 21 6006186831888725 (branch 1713099403 5 0 (branch 1688648449 9 5783143143 (branch 1686437089 4 45437 (branch 1684011811 2 0 .x (leaf 1684169479 1 479)) (branch 1686442111 10 505609589 .x (leaf 1688587693 2 0))) (.n ⟨1698223637,10,[108686312764],309313⟩ (branch 1697430577 8 29547 (.n ⟨1689288673,6,[54057237534],0⟩ .x (branch 1697262793 4 0 .x (leaf 1697353663 1 0))) (branch 1697787047 3 62949 .x (tip ⟨1697989549,3,[54335665564],0⟩))) (branch 1712158501 19 598308256652105929968747 (.n ⟨1701775235,5,[108913615039],0⟩ (branch 1698424079 1 0 .x (leaf 1698430957 1 3667)) (leaf 1701821971 2 0)) .x))) (.n ⟨1714552831,24,[13716422647],34665647318127804266696059⟩ (.n ⟨1714422271,14,[56178188976124],6644973809⟩ (branch 1713381157 2 0 (branch 1713373141 1 0 .x (leaf 1713373183 5 6467)) .x) (leaf 1714539751 3 75727)) (branch 1720672783 4 0 (branch 1718630791 10 26463 (branch 1718508823 3 0 .x (leaf 1718618617 2 172995)) .x) (branch 1720721269 3 0 .x (leaf 1720722841 3 0))))) (branch 1727908993 16 0 (.n ⟨1727834113,11,[884651065855],193791⟩ (.n ⟨1726645321,4,[55252650270],0⟩ .x (leaf 1726773781 2 25983)) .x) (branch 1729947391 7 329 (leaf 1728049849 6 4193) (.n ⟨1739521921,10,[3562540894207],485⟩ (.n ⟨1735230337,8,[222109483135],489⟩ (branch 1731185641 2 0 (leaf 1730576383 8 507) (leaf 1731194023 3 226289)) (.n ⟨1736660981,7,[27786575695,444585211134],0⟩ .x (tip ⟨1739201119,1,[13913608948],0⟩))) (.n ⟨1740665089,15,[891220525567,228152454545404],6112597⟩ (branch 1740097627 4 0 (leaf 1739848009 3 143827) .x) (leaf 1743145357 9 3787635)))))) (by decide +kernel)

private def tab377 : GoodTree := GoodTree.join ⟨1683462241,8,[],42569⟩ tab378 tab381 (by decide +kernel)

private def tab371 : GoodTree := GoodTree.join ⟨1479611719,2,[11836893748],0⟩ tab372 tab377 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab385 : GoodTree := GoodTree.mk (.n ⟨1749992521,10,[55999760671],1227⟩ (branch 1744827031 18 3182558705428837 (branch 1744615423 12 1259 (leaf 1743776899 2 0) (leaf 1744817023 15 359)) (tip ⟨1749614521,16,[3583210539007],0⟩)) (branch 1756815583 11 3197 (branch 1752998357 3 0 (.n ⟨1752691441,8,[56086126111],59481⟩ (.n ⟨1750272301,2,[14002178407],0⟩ .x (leaf 1752470803 5 0)) (.n ⟨1752898037,8,[112185474367],0⟩ (tip ⟨1752893813,4,[112185204031],0⟩) .x)) (branch 1755905257 6 0 (.n ⟨1753213999,3,[56102847967],0⟩ (leaf 1753003373 3 0) .x) (branch 1755905341 11 202471529051144769 .x (branch 1756792489 3 0 (leaf 1755907207 2 0) .x)))) (branch 1767089617 4 0 (branch 1762374119 3 0 (leaf 1757180983 9 0) (branch 1765822801 20 1759 (.n ⟨1763111327,5,[112839124924],483⟩ .x (leaf 1763758651 2 0)) (leaf 1765933993 8 0))) (branch 1776997639 9 680319 (branch 1769412607 7 0 (leaf 1767752857 3 3437) (branch 1769733631 12 277953 .x (branch 1772132143 3 208225 .x (leaf 1776684121 2 341)))) (branch 1780520023 4 0 (branch 1777213849 1 178899 .x (leaf 1777214407 3 0)) (leaf 1780778737 1 0)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab386 : GoodTree := GoodTree.mk (branch 1806860287 13 6078847 (.n ⟨1801183231,16,[14409465847,230551453564,14755293028350,59021172113407],0⟩ (.n ⟨1789133435,8,[114504539836,1832072637439],260469⟩ (branch 1787119489 3 323 (.n ⟨1781002939,3,[56992094047],237⟩ .x (leaf 1787052433 1 0)) (leaf 1789118977 4 1487)) (branch 1794913987 1 7495 (branch 1793181797 3 0 .x (leaf 1793512471 1 0)) (tip ⟨1800964681,2,[14407717447],0⟩))) (.n ⟨1806859213,11,[57819494814],721⟩ (branch 1806800209 4 1759 (leaf 1806513061 1 0) .x) .x)) (branch 1825753219 4 3827 (branch 1814910577 10 637 (branch 1808211967 11 24887551 .x (branch 1812017077 1 0 (branch 1811570767 3 0 .x (leaf 1811644339 2 0)) (leaf 1812322291 3 36782315))) (branch 1820458621 2 0 .x (tip ⟨1825542409,1,[14604339270],0⟩))) (branch 1829253529 3 0 (.n ⟨1826619379,9,[233807280508],3035⟩ (.n ⟨1826284861,8,[935057848828],5587955⟩ (leaf 1826212243 1 0) (leaf 1826558647 7 0)) (leaf 1828605529 7 613)) (branch 1836903997 5 0 (branch 1834543309 9 43663961 .x (leaf 1834545151 4 147029)) (branch 1843232767 9 96371 (branch 1837624849 2 0 (leaf 1837499467 1 3799) .x) (leaf 1843644673 1 0)))))) (by decide +kernel)

private def tab384 : GoodTree := GoodTree.join ⟨1780787509,8,[56985200284,227940801148],0⟩ tab385 tab386 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab387 : GoodTree := GoodTree.mk (.n ⟨2042609977,12,[16340879814],0⟩ (branch 2029070761 8 577 (branch 1864155439 1 0 (.n ⟨1851489853,8,[947962804734],0⟩ (branch 1851357019 4 0 (leaf 1851313351 4 2557) (tip ⟨1851367807,8,[14810942454],0⟩)) (branch 1852629673 2 0 (tip ⟨1852055521,5,[14816444167],733⟩) (branch 1852631509 11 867 .x (leaf 1853395483 1 0)))) (.n ⟨1971051391,11,[15768411124,1009178312191,16146852995071],0⟩ (branch 1885560433 3 0 (branch 1869163783 2 0 .x (leaf 1881687433 1 0)) (branch 1885833997 3 0 .x (branch 1967426563 2 0 .x (leaf 1967569861 7 0)))) (.n ⟨1987034041,4,[15896272327],0⟩ (leaf 1971499381 3 487265) (branch 2016635413 2 0 (branch 1990358053 1 0 .x (leaf 2016634561 3 0)) (leaf 2017356529 4 24671))))) (branch 2042479393 12 89833713 (branch 2030683003 14 10961312199 (leaf 2030573917 1 0) (.n ⟨2030829187,3,[16246633495],0⟩ (tip ⟨2030764543,15,[1039751446014],143945⟩) (branch 2030890723 3 0 (leaf 2030854333 1 0) (branch 2032514419 3 0 .x (tip ⟨2036646781,4,[16293174244],0⟩))))) .x)) (.n ⟨2045763583,16,[268142324350974],6245⟩ (branch 2042610463 10 811746784617 .x (branch 2045625097 8 0 (branch 2045520097 3 75881 (leaf 2045513857 3 0) .x) .x)) (branch 2046445507 6 0 (leaf 2045765923 3 0) (leaf 2046625759 3 229)))) (by decide +kernel)

private def tab383 : GoodTree := GoodTree.join ⟨1843658323,9,[],1889⟩ tab384 tab387 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab389 : GoodTree := GoodTree.mk (branch 2079584707 16 0 (branch 2052179161 2 0 (branch 2046820351 11 740049393 (leaf 2046816223 10 0) (.n ⟨2051735383,3,[65655532254],0⟩ (tip ⟨2048678413,7,[1048923347455],0⟩) (.n ⟨2052101119,7,[65667235807],0⟩ (leaf 2051780431 1 0) .x))) (branch 2064113347 8 0 (.n ⟨2063339281,10,[264107427967],8239171569⟩ (.n ⟨2055098197,7,[263052569215],0⟩ (tip ⟨2052807457,2,[16422459654],0⟩) .x) (branch 2063600521 11 1252226123 (branch 2063599903 9 289259 (tip ⟨2063585281,1,[16508682247],0⟩) .x) (leaf 2064105727 8 3167))) (branch 2079326563 10 1139 (branch 2064117919 6 731 (leaf 2064113473 9 3183) (branch 2070356839 8 1239527641 (tip ⟨2068458367,12,[16547666934],87177773399⟩) (.n ⟨2070488197,2,[16563905575],0⟩ .x (leaf 2071601779 2 845)))) (leaf 2079453283 10 0)))) (branch 2116571647 8 0 (.n ⟨2080112641,3,[66563604510],767⟩ (.n ⟨2079833983,17,[17037999988735],449⟩ .x (leaf 2079846529 16 3950577)) (.n ⟨2080366303,17,[1065147547134],0⟩ (tip ⟨2080358881,8,[1065143747070],365⟩) (branch 2103002809 2 0 (.n ⟨2099206279,2,[16793650230],0⟩ (leaf 2082805777 2 0) .x) (branch 2115847219 4 123489 (tip ⟨2113048351,9,[16904386804],125819⟩) .x)))) (branch 2130434143 14 3850689 (branch 2121660301 8 0 (branch 2121606247 7 0 (branch 2119143391 12 2014919276944768461 (leaf 2116654579 5 0) .x) .x) (.n ⟨2121667969,9,[1086294000127],1006486135⟩ .x (branch 2124927043 4 0 .x (leaf 2125925401 1 0)))) (leaf 2130476233 19 433176919)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab390 : GoodTree := GoodTree.mk (.n ⟨2147074051,12,[17176592407],29791201313099⟩ (.n ⟨2138104921,8,[1094709719550],0⟩ (.n ⟨2132854681,5,[273005399164],0⟩ (branch 2132844673 4 0 (branch 2132527723 4 0 .x (leaf 2132544103 4 26079)) .x) (branch 2135647621 4 2647 (leaf 2132918383 4 0) (.n ⟨2136921727,8,[273525981054],0⟩ (leaf 2136686227 3 0) (leaf 2137933453 3 0)))) (.n ⟨2138365951,18,[1094843366908],1523962563⟩ .x (.n ⟨2142764989,2,[17142119911],0⟩ (.n ⟨2141341567,3,[17130732535],0⟩ (leaf 2140260769 2 25421) .x) (branch 2145687541 14 373 (leaf 2145672049 1 255) .x)))) (tip ⟨2147205121,20,[1099369021950],88346215157⟩)) (by decide +kernel)

private def tab388 : GoodTree := GoodTree.join ⟨2130702241,17,[],617603194036969179⟩ tab389 tab390 (by decide +kernel)

private def tab382 : GoodTree := GoodTree.join ⟨2046804187,6,[],0⟩ tab383 tab388 (by decide +kernel)

private def tab370 : GoodTree := GoodTree.join ⟨1743768583,8,[],0⟩ tab371 tab382 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab392 : GoodTree := GoodTree.mk (branch 2147483647 27 43097 .x (.n ⟨2202262801,15,[70472409628],0⟩ (branch 2162253763 8 0 (branch 2157443839 8 35242333 (branch 2152164151 10 6759957832043 (branch 2148293293 3 59771 (tip ⟨2147639017,1,[17181112135],0⟩) .x) (branch 2153509111 4 0 (leaf 2152720369 2 0) (leaf 2153768929 3 128859))) (branch 2161989877 3 1123 .x (tip ⟨2162249497,4,[17297995974],0⟩))) (branch 2167623631 7 3388621285 (.n ⟨2165578783,16,[283846742245374],45505⟩ (leaf 2162653057 8 229) (branch 2166734701 2 60133 .x (leaf 2166750961 1 0))) (.n ⟨2177883709,10,[17423069670,278769114748],383⟩ (branch 2175624553 3 0 (branch 2173630561 6 0 .x (leaf 2175298513 9 2069709267)) (leaf 2176971289 3 27737)) (branch 2186380513 9 0 (tip ⟨2185066369,1,[17480530948],0⟩) (branch 2189720329 2 0 .x (leaf 2195828881 1 0)))))) (branch 2233297579 3 8053 (.n ⟨2217250081,8,[70952002588],0⟩ (branch 2205607903 14 28381 .x (.n ⟨2212666009,4,[17701328070],0⟩ .x (leaf 2216701951 1 0))) (branch 2230302817 8 44533 (.n ⟨2229270751,9,[285346656127],0⟩ (leaf 2217878563 7 7503) .x) (branch 2230518271 7 237 .x (leaf 2230566211 3 0)))) (branch 2246821921 12 26366048796406881 (.n ⟨2236046917,3,[17888375335],0⟩ (.n ⟨2234234509,8,[1143928068607],27589⟩ (leaf 2233566673 3 0) (.n ⟨2234609281,1,[17876874247],0⟩ (leaf 2234332789 1 0) (leaf 2235773707 3 383))) (.n ⟨2236543231,8,[1145110134270],0⟩ .x (leaf 2237090323 2 0))) .x)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab395 : GoodTree := GoodTree.mk (branch 2268304267 16 110608743 (branch 2248129189 14 45638260195676192593 (.n ⟨2247735229,11,[1150840437247,4603361748990],231⟩ .x (leaf 2247798793 8 0)) (branch 2255487361 9 488537 (.n ⟨2254064569,7,[1154081059324],3183⟩ (.n ⟨2253260659,6,[18026085270,288417364348],0⟩ (.n ⟨2250962353,4,[72030795294],0⟩ .x (leaf 2250978607 1 0)) (branch 2253377701 7 0 (tip ⟨2253260671,6,[72104341468],229⟩) .x)) (branch 2255277049 10 100136108869 (branch 2254412191 2 1117 .x (leaf 2255244679 2 0)) .x)) (branch 2257150801 9 11977045 .x (.n ⟨2258321917,9,[4625043286014],30061⟩ (leaf 2258172757 3 0) (branch 2258444599 2 1003 .x (leaf 2258573953 3 155747)))))) (branch 2269117951 13 502928768861 (.n ⟨2268589849,13,[18148718791],0⟩ .x (branch 2269100611 9 0 (leaf 2268653833 5 0) .x)) (branch 2303926969 3 2409 (branch 2300713783 14 0 (branch 2286682051 6 106821 .x (.n ⟨2299489643,8,[588669348604,2354677394430],0⟩ (leaf 2286682099 2 1529) .x)) (branch 2303685131 4 0 (leaf 2303511649 2 613) .x)) (branch 2321774809 12 0 (branch 2303930059 3 0 .x (branch 2312208169 4 0 (leaf 2304623917 2 6083) (branch 2318962201 2 0 (leaf 2312212813 1 0) (leaf 2319012991 7 2826061277)))) (branch 2322060511 5 47817 (.n ⟨2321892241,8,[74300551711],1021⟩ (leaf 2321787709 10 46459) .x) (leaf 2322067123 9 2243)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab398 : GoodTree := GoodTree.mk (branch 2412712513 2 0 (.n ⟨2375924017,8,[19007392135],0⟩ (branch 2344326373 8 46429 (.n ⟨2322071551,9,[74306289631],5233⟩ .x (branch 2343206869 7 34724863 (leaf 2325039511 6 753024597) .x)) (branch 2372738707 7 494223731 (branch 2354632831 8 16802643994865 (tip ⟨2344597489,2,[18756779910],0⟩) (tip ⟨2357498713,7,[1207039341054],0⟩)) .x)) (branch 2397681803 5 355 (.n ⟨2378967937,5,[19031743494],0⟩ (leaf 2376073087 13 130043) (leaf 2394928741 4 373)) (branch 2398293067 11 4753544955 .x (.n ⟨2412701737,9,[308825822334],0⟩ (branch 2399137169 1 0 (leaf 2398730371 1 0) (leaf 2411926501 1 0)) .x)))) (branch 2449165183 10 70927297 (.n ⟨2427527383,15,[1242894020094],0⟩ (branch 2427521881 2 0 (branch 2415630073 6 6387 (leaf 2412717343 9 331) .x) .x) (branch 2435272879 3 467 (branch 2428027811 5 0 (tip ⟨2427946453,3,[77694286494],0⟩) .x) (branch 2435307991 6 64727 .x (leaf 2449008643 4 207451)))) (branch 2450215699 5 495 (.n ⟨2449454191,11,[19595633524],767⟩ .x (leaf 2450178487 7 329)) (branch 2452973227 3 355 (leaf 2450218093 4 0) (branch 2461864771 5 113655 .x (leaf 2464041193 1 0)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab399 : GoodTree := GoodTree.mk (branch 2508919393 8 0 (branch 2495632423 2 0 (branch 2470143457 9 3160484069 (.n ⟨2469209713,8,[79014710814],0⟩ (tip ⟨2469058987,1,[19752471894],0⟩) .x) (branch 2489942437 2 0 (leaf 2470425619 3 2647) (branch 2491978973 6 323 .x (leaf 2491979521 8 39109453)))) (branch 2506693753 3 0 (branch 2505510991 7 276191 .x (branch 2506661821 1 0 (leaf 2506280089 3 453999) .x)) (leaf 2508601729 9 0))) (branch 2509871821 7 801099 (leaf 2508919873 9 522861) (.n ⟨2521253257,15,[82616426725374],1849241563741⟩ (branch 2510062411 7 35084198594649 (branch 2510048353 9 0 .x (leaf 2510062111 7 0)) (branch 2515284061 4 0 (leaf 2511601597 1 7509) .x)) (leaf 2523509431 6 6627)))) (by decide +kernel)

private def tab397 : GoodTree := GoodTree.join ⟨2464049353,7,[],3703⟩ tab398 tab399 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab400 : GoodTree := GoodTree.mk (branch 2553275255 7 16564719 (.n ⟨2545328923,11,[81450525534],31713⟩ (branch 2531452771 2 0 (branch 2529809647 2 973 (branch 2526213127 11 127359 (leaf 2524939327 2 0) (leaf 2526543793 2 0)) (.n ⟨2531132449,3,[20249059590,80996238367],0⟩ (tip ⟨2530206649,4,[80966612767],60257⟩) (leaf 2531136259 4 260721))) (branch 2535267601 1 2403 (.n ⟨2532830497,3,[20262643975],0⟩ (.n ⟨2532355171,8,[324141461887],323⟩ (leaf 2532254371 1 365) .x) (branch 2534440729 6 3533 (branch 2533354633 2 0 .x (leaf 2534422517 1 0)) .x)) (.n ⟨2543531209,10,[20348249668,5209151916028],3917⟩ (branch 2543525143 9 1487 (leaf 2539640213 2 0) .x) .x))) (branch 2549823103 14 78177 (.n ⟨2545922497,4,[20367379975],0⟩ (branch 2545476343 12 1377 .x (leaf 2545792033 5 0)) (branch 2545923103 9 24809 .x (branch 2545937671 6 0 .x (leaf 2549729407 6 255)))) (branch 2552968445 5 794979 (branch 2550117337 11 7651557 .x (branch 2551186723 2 0 (leaf 2551065211 2 1913) (branch 2551699177 3 255 .x (leaf 2552869867 2 2497)))) .x))) (branch 2624578219 9 473711041 (branch 2553282559 11 27214065 .x (.n ⟨2585040877,9,[20680327015],341⟩ (branch 2568636373 3 359 (branch 2563382113 1 0 .x (tip ⟨2563389271,3,[82028456671],5481⟩)) (leaf 2583638791 1 455)) (leaf 2622918421 2 0))) (branch 2633162083 11 5424079 (branch 2630070559 4 0 (branch 2629830529 7 0 (leaf 2629766521 2 0) .x) (leaf 2630070607 7 5241)) .x))) (by decide +kernel)

private def tab396 : GoodTree := GoodTree.join ⟨2523963391,11,[],434600856405⟩ tab397 tab400 (by decide +kernel)

private def tab394 : GoodTree := GoodTree.join ⟨2322071509,11,[18576572071],94948714439⟩ tab395 tab396 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab403 : GoodTree := GoodTree.mk (branch 2663054105 9 0 (branch 2650779193 11 231 (.n ⟨2648740321,7,[339038761087],29793⟩ (branch 2634017731 16 501243992311 .x (branch 2648332651 2 0 (leaf 2646585001 1 0) .x)) (.n ⟨2650204321,9,[1356904612348],0⟩ (leaf 2648740429 2 0) (leaf 2650314673 4 743))) (.n ⟨2659676407,11,[21277411254],0⟩ (branch 2651200603 4 0 (leaf 2650799071 9 109267) (branch 2652085115 7 0 (leaf 2652074833 6 0) .x)) (leaf 2663047633 8 0))) (branch 2669398267 4 0 (branch 2663382751 17 49463791 (branch 2663362085 5 0 .x (leaf 2663375419 4 0)) (branch 2669247907 4 0 .x (tip ⟨2669374777,3,[21354998215],0⟩))) (.n ⟨2671851601,11,[85499251230],1087132165721⟩ (branch 2669674477 9 2037 (leaf 2669674429 8 1060685301) (branch 2669834809 1 0 .x (leaf 2669835229 1 0))) (.n ⟨2672967679,10,[342139862911],9840721⟩ (branch 2672641385 6 0 .x (leaf 2672967515 6 0)) .x)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab405 : GoodTree := GoodTree.mk (branch 2728780801 8 0 (branch 2689949539 7 837 (branch 2684023039 10 3220033549052068015983 (branch 2680679431 2 229 .x (leaf 2681201161 2 0)) (.n ⟨2684352511,14,[343597121404],91554791789⟩ (leaf 2684203009 2 0) .x)) (branch 2722836967 17 715306573 (.n ⟨2710195591,7,[21681564724,346905035647],4176451⟩ (leaf 2692570093 4 0) (branch 2710811147 4 837 .x (leaf 2710968689 2 0))) (.n ⟨2727031711,6,[349060059007],0⟩ .x (leaf 2727528871 7 0)))) (branch 2750079043 5 0 (branch 2746175209 7 0 (branch 2736740233 7 0 (.n ⟨2732154151,1,[21857233207],0⟩ (leaf 2731546633 6 331) (leaf 2735710639 1 0)) (leaf 2744757811 7 20719672739699)) (branch 2748324769 3 0 .x (branch 2749909633 2 0 .x (leaf 2750070913 1 0)))) (.n ⟨2773421311,8,[88749481948],497197401⟩ (branch 2750409301 3 763 (.n ⟨2750406979,2,[22003255830],0⟩ (leaf 2750262793 2 0) .x) (leaf 2757242977 4 46947)) (branch 2774242561 2 0 .x (leaf 2774282083 9 0))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab406 : GoodTree := GoodTree.mk (branch 2814356501 8 1512317563 (branch 2800666111 15 811624881646122205452463041 (.n ⟨2779712119,5,[22237696948,88950787807],0⟩ (leaf 2775051091 3 0) (.n ⟨2794287361,3,[89417195551],0⟩ (.n ⟨2784117241,6,[22272937924,356367006847],731⟩ .x (leaf 2784348613 6 0)) (tip ⟨2799330743,3,[44789291884],0⟩))) (.n ⟨2809837955,7,[44957407279],1233⟩ (branch 2808251897 3 26747 (branch 2806249597 8 2807 .x (leaf 2806259821 6 1995)) (branch 2808605459 3 0 (tip ⟨2808259777,1,[22466078214],0⟩) .x)) (branch 2814031687 4 27223 (tip ⟨2812914731,7,[720106171134],4707⟩) (tip ⟨2814355841,2,[45029693454],0⟩)))) (branch 2837091851 8 554717 (branch 2825909131 1 0 (branch 2825022847 3 0 (branch 2814369871 3 57443 .x (leaf 2825022163 2 0)) (branch 2825022913 3 0 .x (leaf 2825760047 1 0))) (.n ⟨2825910163,7,[1446866003454],0⟩ .x (leaf 2835305099 7 0))) (branch 2839413553 3 2919 (.n ⟨2837094529,10,[5810369595388],0⟩ .x (branch 2839408723 10 0 (leaf 2837643931 3 969) .x)) (branch 2843664283 5 0 (branch 2839414141 7 0 .x (leaf 2843663161 2 0)) (branch 2843774219 2 0 .x (leaf 2844130421 1 0)))))) (by decide +kernel)

private def tab404 : GoodTree := GoodTree.join ⟨2774690953,7,[],2255⟩ tab405 tab406 (by decide +kernel)

private def tab402 : GoodTree := GoodTree.join ⟨2680341973,4,[],0⟩ tab403 tab404 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab407 : GoodTree := GoodTree.mk (.n ⟨2885156863,17,[1477200313854],0⟩ (branch 2873439769 8 3059 (.n ⟨2862770881,11,[366434672767,23451819057150],222325⟩ (.n ⟨2860503701,9,[45768059215],467⟩ (branch 2856692407 7 0 (branch 2847081607 3 177269 .x (leaf 2850975121 2 0)) (branch 2859771727 12 0 (leaf 2856692467 1 0) (.n ⟨2859771893,2,[45756350287],0⟩ .x (branch 2860157953 1 0 .x (leaf 2860163353 7 235))))) (.n ⟨2860515317,7,[183072980287],107617⟩ (leaf 2860507051 2 0) (tip ⟨2862612469,4,[91603599007],373⟩))) (branch 2863131307 9 16044643 .x (.n ⟨2863132543,21,[1465923862015],631⟩ .x (branch 2872901683 4 0 .x (leaf 2873423743 10 0))))) (branch 2885151361 24 572377464248642559138579165 (branch 2884788163 8 0 (branch 2875895315 4 0 .x (branch 2876345179 1 0 (leaf 2876124649 2 0) (branch 2877781579 1 0 .x (leaf 2883336979 1 0)))) .x) .x)) (branch 2885659093 14 3449 .x (branch 2898540157 8 1253 (tip ⟨2893778611,2,[23150228887],0⟩) (.n ⟨2898792139,3,[23190337108],92531⟩ (branch 2898615943 4 0 .x (leaf 2898779161 1 0)) (leaf 2906157913 1 0))))) (by decide +kernel)

private def tab401 : GoodTree := GoodTree.join ⟨2844295051,3,[],383⟩ tab402 tab407 (by decide +kernel)

private def tab393 : GoodTree := GoodTree.join ⟨2633493601,9,[84271795228],0⟩ tab394 tab401 (by decide +kernel)

private def tab391 : GoodTree := GoodTree.join ⟨2247091939,12,[],3703⟩ tab392 tab393 (by decide +kernel)

private def tab369 : GoodTree := GoodTree.join ⟨2147477503,20,[281474171273214],45698023⟩ tab370 tab391 (by decide +kernel)

private def tab323 : GoodTree := GoodTree.join ⟨1346975743,10,[],637⟩ tab324 tab369 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab415 : GoodTree := GoodTree.mk (branch 2997258799 13 161391821297 (.n ⟨2952249343,12,[1511551663614],4023399⟩ (branch 2929346821 5 0 (.n ⟨2929180831,8,[23433446644],404605⟩ .x (tip ⟨2929184851,6,[23433478804],0⟩)) (tip ⟨2929720831,14,[1500017065468],265494779026458715⟩)) (branch 2995401823 9 0 (branch 2980278529 8 329 (branch 2956468079 1 0 .x (leaf 2969450639 1 0)) (branch 2992427339 4 0 .x (leaf 2993202241 1 1021))) (branch 2996799517 12 1147 (leaf 2995403839 2 0) (.n ⟨2997247879,3,[95911932124],0⟩ .x (leaf 2997247963 1 0))))) (branch 3048553243 3 0 (branch 3020695997 9 37764031627607 (branch 3020029891 5 0 (leaf 3006083431 1 331) (branch 3020578621 5 65247 (leaf 3020575807 2 0) .x)) (branch 3020938813 6 0 .x (leaf 3027753973 6 0))) (.n ⟨3066012101,4,[49056193615],0⟩ (branch 3065619091 4 146285 (branch 3049104673 3 479 (tip ⟨3049083391,11,[390282674044],469680470867⟩) .x) .x) (branch 3094947151 6 1749 (branch 3091177727 5 757 (branch 3066951067 1 637 (leaf 3066950051 1 0) (leaf 3066962491 6 693617619)) .x) (branch 3125216323 2 0 .x (leaf 3125333387 1 0)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab416 : GoodTree := GoodTree.mk (branch 3288416353 5 467 (.n ⟨3283361791,14,[1681081236988],128310144499⟩ (branch 3125796113 8 237290679763 .x (branch 3261665689 3 3197 .x (tip ⟨3282960991,4,[26263687924],0⟩))) (branch 3287124769 7 15974755 (branch 3286949521 6 0 .x (tip ⟨3287101567,6,[420749000575],255⟩)) .x)) (.n ⟨3324379123,7,[106380131935],0⟩ (.n ⟨3321108619,12,[425101903231],54425142227⟩ (branch 3318797773 1 0 (branch 3294101401 2 0 (leaf 3293122573 7 627) (leaf 3317677451 7 0)) (leaf 3319052659 4 0)) (branch 3321703327 16 455 .x (leaf 3321933031 2 0))) (.n ⟨3326082643,7,[106434644575],5245⟩ (branch 3326057683 12 6112329 (.n ⟨3325552441,14,[26604419524],174583330349143⟩ .x (leaf 3326056903 2 0)) (tip ⟨3326076337,8,[26608610695,425737771134],0⟩)) (branch 3347232817 8 355 (leaf 3336576847 7 31985) (leaf 3347440543 1 0))))) (by decide +kernel)

private def tab414 : GoodTree := GoodTree.join ⟨3125786623,10,[],130297⟩ tab415 tab416 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab417 : GoodTree := GoodTree.mk (.n ⟨3428908927,19,[438900342655,112358487719935],399171541073⟩ (branch 3394090813 1 0 (branch 3362673001 9 164554785247 (.n ⟨3348089881,5,[107138876188],43213⟩ .x (.n ⟨3352183801,7,[1716318106108],0⟩ (leaf 3350815117 2 329) (tip ⟨3361468867,8,[430268014974],255297⟩))) (branch 3377199103 8 597 (branch 3368042413 1 0 (leaf 3368016403 5 881) (.n ⟨3369041971,1,[26952335767],0⟩ (leaf 3368338879 2 0) (leaf 3369047491 2 0))) (branch 3388067903 1 0 (leaf 3378164953 8 0) (tip ⟨3388468193,7,[216861964350,867447857407],45139⟩)))) (.n ⟨3395979079,7,[434685322110,1738741288447],18563527⟩ (branch 3395506459 4 231 (.n ⟨3394697473,5,[108630319134],0⟩ (leaf 3394536823 3 0) .x) (.n ⟨3395574493,5,[108658383774],0⟩ (leaf 3395574083 2 5613) (leaf 3395978927 1 0))) (branch 3410415709 4 49103 (branch 3403548035 5 0 (leaf 3396861673 1 0) (leaf 3403639243 1 0)) (.n ⟨3428687071,8,[438871945084],7423967⟩ (branch 3426249793 7 0 .x (branch 3426719407 4 0 (tip ⟨3426319873,3,[109642235935],0⟩) .x)) .x)))) (branch 3451885033 12 383 (branch 3437268889 3 5622985 (branch 3429079399 10 306937 (tip ⟨3428948431,7,[438905399164,1755621596670],222933⟩) (tip ⟨3429105661,15,[7022808393727],100129665117⟩)) (tip ⟨3441345463,8,[110123054814],47225⟩)) .x)) (by decide +kernel)

private def tab413 : GoodTree := GoodTree.join ⟨3347836033,9,[],259235375953⟩ tab414 tab417 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab419 : GoodTree := GoodTree.mk (branch 3470449301 8 715156831 (.n ⟨3455473561,9,[442300615804],387563⟩ (leaf 3455457283 8 0) (branch 3456079201 14 63089754689 .x (branch 3461191897 6 0 (leaf 3459683581 4 0) (tip ⟨3461763841,6,[110776442908],0⟩)))) (.n ⟨3506431247,8,[897646399230],5245⟩ (.n ⟨3489654271,15,[446675746687,28587247788028],62633746142117178327⟩ (branch 3489634303 11 502246080349 (branch 3478979071 6 18760423 (branch 3478611217 4 0 (branch 3473321983 8 20300243 .x (leaf 3475840993 3 0)) .x) (branch 3482006053 2 0 (.n ⟨3481098241,2,[27848785924],0⟩ (leaf 3479017553 2 371) .x) (leaf 3489633463 7 0))) .x) (branch 3504958321 6 1097 (.n ⟨3500029973,4,[56000479567,224001918270],0⟩ (.n ⟨3497347073,6,[55957553167],6225⟩ .x (leaf 3499229983 8 0)) (branch 3500544559 2 0 .x (leaf 3500631751 1 603))) (tip ⟨3505379539,18,[112172145247],230054685021⟩))) (.n ⟨3538115809,9,[7246061176828],0⟩ (branch 3514473703 1 0 (branch 3511811011 6 891 (leaf 3510479263 3 0) (branch 3513518731 8 473810123 .x (branch 3513649969 1 0 .x (leaf 3514467463 2 0)))) (branch 3526787029 6 879 (leaf 3526782967 9 26865) (branch 3535298497 5 25451 (leaf 3533539729 2 1139) (tip ⟨3535505647,3,[28284045174],0⟩)))) (.n ⟨3556376533,16,[113804049055],9783651⟩ (branch 3554429089 5 3785287 (branch 3539015971 1 0 .x (leaf 3539461537 1 0)) (leaf 3556349443 1 0)) (branch 3561033253 4 0 (tip ⟨3560930767,2,[28487446135],0⟩) .x))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab421 : GoodTree := GoodTree.mk (branch 3602169469 13 0 (.n ⟨3562002481,14,[28496019847],8000766461677⟩ (.n ⟨3561574459,12,[1823526123007],29949⟩ (leaf 3561481591 4 0) (leaf 3561577777 1 255)) (.n ⟨3574074877,4,[28592599015],0⟩ (branch 3562011253 7 3755899 .x (tip ⟨3574022791,1,[28592182327],0⟩)) (branch 3587898463 4 0 (branch 3574759297 3 0 (leaf 3574238851 1 0) (branch 3585454729 1 63441 (leaf 3585383863 1 0) (tip ⟨3586618771,1,[28692950164],0⟩))) (branch 3589740241 4 63173 (branch 3587962753 2 0 .x (tip ⟨3589559521,3,[114865904668],0⟩)) (tip ⟨3601922491,3,[115261519710],0⟩))))) (.n ⟨3615761749,10,[1851270015484],8476442965⟩ (branch 3605997649 1 0 (.n ⟨3602366461,16,[29510586048508],0⟩ .x (leaf 3602905087 8 229)) (leaf 3613271257 1 80619)) (branch 3617718409 8 941664839 (tip ⟨3617649121,9,[28941192967],10672128857⟩) (.n ⟨3618104587,9,[28944836695],5718371⟩ .x (leaf 3618111421 2 3833))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab422 : GoodTree := GoodTree.mk (branch 3640423393 6 255 (branch 3625519927 20 9731529 (.n ⟨3624642943,7,[115988574174],0⟩ (branch 3623124067 6 1487 (leaf 3622464673 1 0) (leaf 3624577333 2 0)) .x) (branch 3629821687 14 8305898614485 (leaf 3629754217 6 0) (leaf 3640423123 4 0))) (branch 3658584823 6 0 (.n ⟨3657942823,13,[1872866725374],0⟩ (branch 3651992563 7 2314879443 (.n ⟨3642017989,4,[29136143910],0⟩ .x (branch 3650921929 1 0 .x (tip ⟨3651506989,3,[116848223644],0⟩))) (leaf 3653210041 2 0)) (tip ⟨3658483699,9,[29267869588],0⟩)) (.n ⟨3686465527,6,[29491724215],143457⟩ (branch 3673807867 6 0 (leaf 3668642417 3 0) (branch 3686011201 8 0 (branch 3675249743 2 0 .x (leaf 3677493163 2 0)) .x)) (.n ⟨3687317503,9,[1887906561534],613⟩ (leaf 3687310471 6 10044367) (branch 3697886701 3 29763 (leaf 3693674113 1 0) .x))))) (by decide +kernel)

private def tab420 : GoodTree := GoodTree.join ⟨3620827801,11,[28966622404,463465958527],1480923798454527⟩ tab421 tab422 (by decide +kernel)

private def tab418 : GoodTree := GoodTree.join ⟨3561225643,6,[113959220575],0⟩ tab419 tab420 (by decide +kernel)

private def tab412 : GoodTree := GoodTree.join ⟨3455409313,13,[28306713092094],637⟩ tab413 tab418 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab425 : GoodTree := GoodTree.mk (.n ⟨4085219953,14,[130727038494],472131⟩ (branch 3942102781 10 22237635 (.n ⟨3704182493,10,[59266919884],633⟩ (branch 3702913273 1 0 (branch 3702735601 7 6905 .x (leaf 3702735613 8 485)) (.n ⟨3702977563,8,[1895924512255],0⟩ (leaf 3702974203 2 0) (leaf 3702979549 5 25804582174955))) (.n ⟨3707035873,8,[1898002366975],0⟩ (branch 3705259189 7 591 .x (.n ⟨3705477631,8,[1897204547068],416499441⟩ .x (leaf 3705531523 1 0))) (branch 3733327123 5 0 .x (branch 3771382123 1 0 .x (branch 3934924993 3 0 (leaf 3920567401 1 359) (leaf 3935065663 1 0)))))) (branch 4066514689 8 3883379 (branch 3979092499 5 0 (branch 3966062689 2 0 (leaf 3942998947 1 0) (tip ⟨3974060149,5,[127169924767,508679699070],0⟩)) (branch 4060885723 2 0 (leaf 3980715859 1 174297) (leaf 4065745273 3 0))) (.n ⟨4084987903,11,[33464220901375],0⟩ (branch 4084475713 7 2119 (leaf 4071025543 2 0) .x) .x))) (.n ⟨4093478401,10,[32747827207,8383443765247],0⟩ (branch 4090777987 8 0 (.n ⟨4090773793,7,[2094476182014],0⟩ (tip ⟨4090766377,8,[523618096254],0⟩) .x) (.n ⟨4091543551,14,[523717574524],8311780593⟩ (leaf 4091038243 1 0) (branch 4093132801 8 128859 (leaf 4092891007 11 0) (leaf 4093140991 8 63627512289)))) (.n ⟨4093609411,5,[32748875284],455397⟩ .x (leaf 4103063737 1 0)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab426 : GoodTree := GoodTree.mk (.n ⟨4159168771,12,[133093400668,2129494410751],0⟩ (.n ⟨4128227329,9,[8454609569788],349⟩ (branch 4104199805 5 79561 (branch 4103562769 3 28789 (leaf 4103555749 2 0) .x) (branch 4126683103 11 0 (branch 4109695003 8 449 (leaf 4105610947 6 0) (tip ⟨4126679071,8,[132053730271,528214921087],0⟩)) (branch 4127202943 9 239739 (leaf 4127191933 2 0) (leaf 4127711551 2 0)))) (branch 4158645193 11 7584345 (.n ⟨4156522561,7,[133008721948],237⟩ (branch 4128235711 6 467 (leaf 4128231901 2 0) (branch 4136916733 8 0 (leaf 4136399059 1 30827) (leaf 4141450387 2 0))) .x) .x)) (branch 4160741383 10 0 (branch 4159689091 4 9910763749 (leaf 4159668223 20 8012225) (.n ⟨4159971331,8,[2129905321470],577⟩ (leaf 4159700983 9 110565) (branch 4160716831 7 229 (leaf 4160217091 4 6415264965) .x))) (.n ⟨4243212367,6,[33945698934],0⟩ (branch 4237769479 2 47221 (branch 4205771263 7 0 (.n ⟨4205771107,2,[33646168855],0⟩ (leaf 4205693383 8 365) .x) (branch 4226096701 6 259049 (leaf 4206003271 6 25409) (leaf 4232141047 5 111133027))) (leaf 4241084863 7 0)) (branch 4249789729 4 25973 (leaf 4243320607 12 849359) (leaf 4260433153 1 0))))) (by decide +kernel)

private def tab424 : GoodTree := GoodTree.join ⟨4103470663,3,[],0⟩ tab425 tab426 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab427 : GoodTree := GoodTree.mk (branch 4261412863 22 0 (.n ⟨4261379209,18,[34091033671,34909218480127],71297373777547557022771527⟩ (leaf 4260888607 10 12502645) .x) (.n ⟨4276715659,9,[34213725271,547419604348],449⟩ (.n ⟨4274477089,11,[547133067388],7424331⟩ (.n ⟨4271327881,6,[34170623044],0⟩ (leaf 4264919269 3 5831) (branch 4271800321 1 0 .x (leaf 4273843423 9 190457))) (branch 4276333609 7 927473137378795 (leaf 4276201651 3 0) (leaf 4276608031 16 5624891843402211))) (branch 4281177493 1 0 (leaf 4280417017 12 87998693) (tip ⟨4294148101,10,[549650956924],53651798895⟩)))) (by decide +kernel)

private def tab423 : GoodTree := GoodTree.join ⟨4260632449,10,[],15128228722202695⟩ tab424 tab427 (by decide +kernel)

private def tab411 : GoodTree := GoodTree.join ⟨3702735391,13,[],119545539484639585503⟩ tab412 tab423 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab432 : GoodTree := GoodTree.mk (.n ⟨4352653729,7,[139284919324],221807⟩ (branch 4314877895 5 0 (branch 4304961457 7 3799 (branch 4296586519 5 0 (leaf 4296030481 1 0) (branch 4304921329 1 0 (leaf 4304327317 1 0) (leaf 4304959873 2 0))) (branch 4307541979 2 637 (tip ⟨4307517331,5,[34460138644],27885⟩) (tip ⟨4314359405,4,[276119001918],229⟩))) (branch 4325506531 4 83739975 (branch 4325274883 4 241 (branch 4323715807 8 0 .x (leaf 4324698667 1 495)) (leaf 4325474071 2 0)) (branch 4351391581 7 83054105903427 (tip ⟨4348680451,5,[139157774430],0⟩) .x))) (.n ⟨4394622361,5,[562511662207],87377884909⟩ (branch 4359413557 6 507 (branch 4355766949 8 455 (leaf 4352655847 13 449) (leaf 4355784673 5 733)) (.n ⟨4391854183,5,[140539333854],0⟩ (branch 4382856487 1 0 (leaf 4372745833 1 0) (leaf 4391463943 1 0)) (leaf 4393735321 2 0))) (.n ⟨4417357363,4,[141355435614],0⟩ (.n ⟨4404525331,10,[140944810588],31831⟩ .x (branch 4404535087 4 0 .x (leaf 4412001337 1 57593))) (leaf 4417374133 6 0)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab433 : GoodTree := GoodTree.mk (.n ⟨4493641699,6,[575186137468],255⟩ (branch 4461020191 6 349 (.n ⟨4458269341,7,[35666154727],0⟩ (branch 4435433533 3 0 (branch 4432758241 1 6337 (tip ⟨4426435711,5,[35411485684,141645942750],0⟩) (branch 4433002183 2 0 .x (leaf 4434220543 5 587761))) (.n ⟨4436951521,5,[35495612167],0⟩ (leaf 4435767841 2 3023) .x)) (branch 4460349661 7 837 (branch 4460349601 2 0 (leaf 4460333347 3 0) .x) (leaf 4460596489 3 2820734179))) (.n ⟨4461099007,11,[35688792055],176723⟩ .x (branch 4493373823 9 583 (branch 4461158083 4 0 .x (branch 4462487257 2 0 .x (leaf 4472013571 2 0))) .x))) (branch 4496128513 9 453 (.n ⟨4495323163,11,[143850341215],0⟩ .x (leaf 4495738591 11 601)) (branch 4496259517 9 1239445107 .x (leaf 4501192039 1 64965)))) (by decide +kernel)

private def tab431 : GoodTree := GoodTree.join ⟨4417378261,11,[],9880031⟩ tab432 tab433 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab434 : GoodTree := GoodTree.mk (.n ⟨4537188223,15,[2323040370174],0⟩ (.n ⟨4536630169,11,[36293041351],1871⟩ (branch 4517148035 5 489 (leaf 4511070607 5 0) (leaf 4517150719 7 2925936371)) (branch 4537175371 9 140123 .x (leaf 4537179697 12 0))) (.n ⟨4546616593,14,[2327867695615],0⟩ (.n ⟨4546459777,6,[36371678214],0⟩ (.n ⟨4538169343,14,[37176683257854],0⟩ (tip ⟨4537665631,10,[9293139212284],577⟩) (branch 4538228263 13 157543 (tip ⟨4538202271,9,[36305618167,580889890684,2323559562748],0⟩) .x)) (leaf 4546590847 12 9453897)) (.n ⟨4573364081,7,[1170781204734],24701⟩ (.n ⟨4572526673,4,[292641707068],1097⟩ (.n ⟨4567329107,6,[292309062847],25163⟩ (leaf 4563865783 9 0) (leaf 4567500971 1 0)) (leaf 4573364041 3 2397)) (.n ⟨4601426743,4,[147245655774],0⟩ (leaf 4573364213 5 0) .x)))) (by decide +kernel)

private def tab430 : GoodTree := GoodTree.join ⟨4501741441,13,[2304891617788],0⟩ tab431 tab434 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab437 : GoodTree := GoodTree.mk (branch 4643576089 9 12305903 (branch 4642732519 9 707331029979 (.n ⟨4638471619,9,[2374897468927],2132525935⟩ (.n ⟨4609246687,6,[36873973495],6245⟩ (branch 4603369777 4 0 (leaf 4602264481 1 0) (leaf 4607298253 1 0)) (branch 4609247803 2 0 .x (leaf 4637641291 2 0))) (tip ⟨4638623713,7,[2374975341054],637⟩)) (branch 4643299327 8 0 (leaf 4643223979 2 0) (leaf 4643571763 2 0))) (.n ⟨4644134203,17,[608715958255615],0⟩ (leaf 4644129817 8 479629177707) (branch 4644143017 17 406209 .x (.n ⟨4688654941,11,[37509239527],43266626169967⟩ (leaf 4685677363 2 0) .x)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab438 : GoodTree := GoodTree.mk (branch 4890193801 3 7291 (branch 4797405041 12 8144631 (.n ⟨4714662293,10,[75434596687],1238975959⟩ (leaf 4689231871 12 59475) (branch 4751286097 4 0 (branch 4714997809 2 0 .x (leaf 4746370211 3 0)) (.n ⟨4788846463,9,[153243086814],4078035⟩ (tip ⟨4757935747,2,[38063485975],0⟩) (tip ⟨4789001731,3,[153248055388],0⟩)))) (.n ⟨4859569621,4,[155506227871],0⟩ (.n ⟨4831282039,3,[38650256308],0⟩ (branch 4798275583 6 0 (tip ⟨4797497311,11,[2456318623231],8075018807501⟩) (branch 4823854081 1 0 (leaf 4817950867 1 0) (branch 4831238291 1 0 .x (leaf 4831242883 1 0)))) (branch 4853165917 3 0 .x (branch 4855005241 7 3421 .x (leaf 4855038259 2 1123)))) (.n ⟨4870615633,9,[155859700254],341⟩ (branch 4860948481 2 0 (leaf 4860673921 1 349) (tip ⟨4861814197,1,[38894513575],0⟩)) (.n ⟨4873373209,5,[155947942687],359⟩ (leaf 4870619671 5 4601) .x)))) (branch 4940282233 1 0 (branch 4916116231 6 737 (branch 4900431379 5 1347 (branch 4898909623 5 97389 (tip ⟨4898908381,7,[627060272767],63086084863⟩) .x) (branch 4901690953 4 0 .x (branch 4914938227 1 0 (tip ⟨4906096009,1,[39248768071],0⟩) .x))) (branch 4939605997 6 4825 (branch 4927781563 1 0 (leaf 4916123221 2 2769) (leaf 4928662813 1 0)) .x)) (branch 4940890093 6 0 (leaf 4940870029 2 0) (branch 5003116483 4 0 (branch 4955503081 6 235 .x (.n ⟨4991001851,2,[79856029614],0⟩ .x (leaf 4991004821 1 0))) (branch 5020033243 2 0 .x (leaf 5021287171 8 0)))))) (by decide +kernel)

private def tab436 : GoodTree := GoodTree.join ⟨4689231829,13,[37513854631],5620041⟩ tab437 tab438 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab439 : GoodTree := GoodTree.mk (.n ⟨5060427649,9,[647734739068],783213⟩ (.n ⟨5047002481,13,[2584065270268],4178149⟩ (branch 5030562847 7 577 .x (tip ⟨5030592241,10,[40244737927],4502372929⟩)) (.n ⟨5059618807,9,[40476950454],690141687⟩ (branch 5052104671 8 475757439832113387 (branch 5050165297 1 0 (tip ⟨5047943167,6,[646136725374],0⟩) (leaf 5051971261 3 1605)) (branch 5052577921 2 0 .x (leaf 5053077553 1 0))) (leaf 5059619167 3 0))) (branch 5087650723 10 0 (branch 5066669593 2 0 (branch 5065136707 5 0 (.n ⟨5062272361,7,[40498178887,161992715548,647970862204],0⟩ .x (.n ⟨5063528989,7,[2592526842364],742708788293⟩ .x (leaf 5064499081 1 43239))) (.n ⟨5065656163,18,[2593615955454],0⟩ .x (leaf 5065791337 1 1099))) (.n ⟨5068889969,12,[5190543328255],715⟩ .x (branch 5087040583 21 9320346676871517 (leaf 5068890101 2 0) (leaf 5087062417 7 106873063)))) (.n ⟨5099583001,10,[10443945986044],0⟩ (branch 5091590143 10 5390937 (branch 5090981953 3 0 (leaf 5090952703 9 0) .x) (tip ⟨5099339743,13,[2610861948414,41773791174654],0⟩)) (branch 5099621887 8 383 .x (leaf 5100251011 2 0))))) (by decide +kernel)

private def tab435 : GoodTree := GoodTree.join ⟨5029671383,8,[1287595874047],0⟩ tab436 tab439 (by decide +kernel)

private def tab429 : GoodTree := GoodTree.join ⟨4601539333,8,[],490053⟩ tab430 tab435 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab442 : GoodTree := GoodTree.mk (branch 5266982179 4 470365 (branch 5106560737 11 5816799 (branch 5105934455 4 1907 (.n ⟨5103399139,10,[163308772444,2612940359167],887⟩ .x (branch 5105147233 1 0 .x (leaf 5105608663 2 0))) .x) (branch 5251097473 7 90435372267 (branch 5217483619 1 30073 (branch 5209272667 8 2635 (leaf 5168738131 2 0) (leaf 5216528257 2 0)) (branch 5217565813 6 0 .x (.n ⟨5248876543,7,[2687424790015],0⟩ (leaf 5225210911 3 31945) (leaf 5250176023 10 0)))) (branch 5260171471 2 0 (branch 5251258279 9 1097 .x (.n ⟨5251258591,7,[672161099647],0⟩ .x (leaf 5259535201 1 0))) (branch 5266349281 3 0 (leaf 5260181503 10 0) .x)))) (branch 5300398531 13 255 (branch 5267081059 19 3851003 .x (branch 5268004219 10 2078433907 .x (.n ⟨5268030751,7,[168576984030,674307936124],0⟩ .x (.n ⟨5297480743,6,[169519383775],0⟩ (leaf 5296115221 1 0) (leaf 5297749573 2 0))))) (branch 5301065857 13 2627843665 (.n ⟨5300946943,12,[169630302175],0⟩ (leaf 5300922751 12 16598339469123) .x) .x))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab444 : GoodTree := GoodTree.mk (.n ⟨5361353749,7,[2745013119484],390133⟩ (branch 5345808841 8 849 (branch 5319352813 12 677423179 (leaf 5301590143 12 505440739) (branch 5336858623 7 0 (.n ⟨5336817907,8,[42694543255],1003⟩ (leaf 5326115713 1 0) .x) (branch 5339306983 1 0 (branch 5337965323 2 0 .x (leaf 5338739443 1 0)) .x))) (.n ⟨5360709511,16,[686170817407],16599950095687⟩ .x (leaf 5361197113 2 0))) (branch 5420391181 7 18661611 (branch 5368053751 9 2342551377 (leaf 5368012805 5 16367975) (branch 5384811463 3 0 (branch 5378737927 7 397227978999 (leaf 5368666715 2 0) .x) (.n ⟨5389960063,11,[172478722015],226915⟩ .x (branch 5410529149 4 2807 .x (leaf 5410813987 1 0))))) (.n ⟨5446669849,11,[2788694962687,11154779850750],1501407432057⟩ (tip ⟨5420391317,7,[1387620177150],6140379377⟩) (branch 5457502207 8 145897 (leaf 5456856931 2 231) (branch 5471108819 1 0 .x (leaf 5488535179 1 0)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab445 : GoodTree := GoodTree.mk (branch 5620356635 4 0 (branch 5550096889 7 0 (branch 5514171601 8 715354863 (.n ⟨5500818559,7,[176026193887],3416309197⟩ (branch 5497989631 10 1227 .x (branch 5499806083 1 0 .x (leaf 5500150339 1 0))) (branch 5511403831 5 3321 (leaf 5505177019 2 0) .x)) (branch 5514332893 8 229 (leaf 5514220309 2 0) (branch 5514488449 6 329 .x (branch 5546840479 1 467 .x (leaf 5548445059 1 0))))) (branch 5584946827 7 28115 (branch 5576457637 9 535066871 (leaf 5565144931 1 0) .x) (branch 5612207863 8 33113203 (.n ⟨5611685617,3,[44893484935],0⟩ (branch 5585059567 6 0 .x (leaf 5587872769 1 0)) .x) (branch 5620351279 5 1315007449 (branch 5616503783 2 0 (leaf 5613594331 1 0) .x) (leaf 5620356305 1 0))))) (.n ⟨5674183597,8,[45393468775],0⟩ (branch 5651820283 10 0 (.n ⟨5633865037,2,[45070920294],0⟩ (branch 5628712991 2 849 (leaf 5627725301 1 0) (tip ⟨5628739681,4,[45029917447],591⟩)) (branch 5650044307 2 0 (.n ⟨5641459591,7,[45131676727],58727⟩ .x (leaf 5649342313 1 0)) (leaf 5651818219 1 0))) (leaf 5674172929 9 3047)) (branch 5701982521 6 845 (branch 5687548427 1 0 (branch 5686428523 9 340437 (tip ⟨5674188931,3,[181574045791],0⟩) .x) (branch 5701962067 6 0 (leaf 5688472621 8 237) .x)) (branch 5721019403 6 58474867 (branch 5718079763 3 3025 (leaf 5701982941 1 0) (branch 5718867967 8 0 .x (leaf 5719966723 1 0))) (tip ⟨5723543509,3,[45788348070,183153392287],0⟩))))) (by decide +kernel)

private def tab443 : GoodTree := GoodTree.join ⟨5497989589,9,[2814970669564],7429207⟩ tab444 tab445 (by decide +kernel)

private def tab441 : GoodTree := GoodTree.join ⟨5301559729,5,[],0⟩ tab442 tab443 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab447 : GoodTree := GoodTree.mk (branch 5770297219 16 1256431267905 (branch 5751786515 6 1015 (.n ⟨5725574401,6,[45804595204],195533⟩ (.n ⟨5725227007,10,[11725264910334],331⟩ .x (leaf 5725569067 5 449)) (branch 5741934757 2 0 (branch 5731022323 6 6735 (leaf 5726257153 3 0) (leaf 5732037121 1 172661)) (.n ⟨5746879051,7,[735600518524],0⟩ (leaf 5745835897 5 0) .x))) (branch 5769603841 9 0 (tip ⟨5757585289,8,[46060682308,2947883667967],1755⟩) (leaf 5769609343 22 0))) (.n ⟨5788270513,3,[185224656414],0⟩ (.n ⟨5787557179,3,[46300457428],90451⟩ .x (tip ⟨5788226431,2,[46305811447],0⟩)) .x)) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab449 : GoodTree := GoodTree.mk (.n ⟨5905534877,12,[96756283424767],63102763373⟩ (branch 5859396587 4 226685 (branch 5850353569 2 0 (leaf 5812378069 3 130395) (.n ⟨5858361661,7,[187467573150],241⟩ .x (tip ⟨5858369701,6,[46866957607],0⟩))) (.n ⟨5904498511,11,[188943952351],489⟩ (tip ⟨5859425797,2,[46875406374],0⟩) .x)) (branch 5994604501 13 89149431 (branch 5990801503 3 0 (.n ⟨5984854667,6,[383030698684],1345⟩ (branch 5939637727 5 0 (tip ⟨5918451097,1,[47347608774],0⟩) (leaf 5963976523 6 0)) (leaf 5985679733 2 0)) (branch 5993597023 8 507 (branch 5993596957 2 0 (tip ⟨5990807551,7,[3067293466111],0⟩) .x) (leaf 5994517813 2 0))) (branch 6041134261 8 26189 (branch 6037979263 9 0 (leaf 6009406831 4 2007) .x) (leaf 6041387689 1 0)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab450 : GoodTree := GoodTree.mk (branch 6251610101 8 0 (.n ⟨6238586387,6,[99817382190],2157⟩ (branch 6098254453 12 0 (branch 6056072693 1 0 (branch 6055129963 1 0 .x (leaf 6056072363 1 0)) (branch 6056246933 3 0 .x (leaf 6098209303 2 0))) (.n ⟨6179520511,10,[3163914501628],0⟩ (.n ⟨6178742603,10,[395439526591],603⟩ (tip ⟨6133902007,2,[49071216055],0⟩) .x) .x)) (branch 6250810933 6 0 (branch 6240057923 6 0 (leaf 6239223947 3 65533) .x) (.n ⟨6251073901,11,[200034364830],2417⟩ .x (leaf 6251598187 11 0)))) (.n ⟨6587960833,12,[53968575143934],0⟩ (.n ⟨6574702591,15,[210390482908,13464990906367],7810683⟩ (branch 6573482347 5 454221 (leaf 6523087897 5 331) (branch 6573875443 6 0 .x (leaf 6574696423 6 0))) (branch 6586245019 1 0 (tip ⟨6580157413,4,[210565037214],0⟩) (leaf 6587690113 1 0))) (.n ⟨6638352937,6,[849709175935],97109⟩ (branch 6596018431 1 176501 (leaf 6588184159 1 0) (leaf 6596813197 2 633)) (branch 6641784703 6 0 .x (leaf 6642827281 1 64741))))) (by decide +kernel)

private def tab448 : GoodTree := GoodTree.join ⟨6041894869,10,[],0⟩ tab449 tab450 (by decide +kernel)

private def tab446 : GoodTree := GoodTree.join ⟨5812182793,7,[],857⟩ tab447 tab448 (by decide +kernel)

private def tab440 : GoodTree := GoodTree.join ⟨5724534271,6,[],341⟩ tab441 tab446 (by decide +kernel)

private def tab428 : GoodTree := GoodTree.join ⟨5100469729,2,[],0⟩ tab429 tab440 (by decide +kernel)

private def tab410 : GoodTree := GoodTree.join ⟨4294434817,16,[],525486951⟩ tab411 tab428 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab455 : GoodTree := GoodTree.mk (.n ⟨6807095437,11,[54456763494],0⟩ (.n ⟨6670412401,5,[53363299204],3581⟩ (branch 6652165273 5 1145 (branch 6651098539 7 1227 (.n ⟨6648758233,12,[3404164215295],5664877⟩ (leaf 6643891081 1 601) (leaf 6650948083 2 0)) (branch 6652115353 1 0 (leaf 6651104881 5 95699427) .x)) (.n ⟨6652166083,8,[212869314654],235⟩ .x (leaf 6670409443 2 0))) (branch 6736600891 2 0 (branch 6722777501 2 6467 (branch 6696179041 4 24901 (branch 6671932157 1 0 .x (leaf 6672767551 7 6894895557)) (leaf 6701630107 2 0)) (branch 6722933341 3 969 (tip ⟨6722932309,3,[215133833887],0⟩) (branch 6736032941 8 991 (branch 6725095369 1 0 .x (leaf 6736032733 1 0)) .x))) (.n ⟨6784940359,2,[54279522868],0⟩ (branch 6753539143 2 0 (leaf 6744276473 3 589) (branch 6754389421 2 3703 .x (branch 6757103263 2 0 .x (leaf 6775869781 1 231)))) (branch 6807093635 4 1599685867 (branch 6789977329 1 0 .x (leaf 6792894581 1 0)) .x)))) (.n ⟨6857818111,9,[877800718207],176381⟩ (branch 6857334901 3 0 (branch 6856955449 7 0 (branch 6852221443 6 341 (.n ⟨6807114529,6,[871310659710],534647⟩ .x (leaf 6828570673 1 0)) (leaf 6852970009 5 0)) (leaf 6857085871 8 2064276134730705971393)) (leaf 6857765791 12 194303303807)) (.n ⟨6858211201,7,[219462758430],0⟩ (leaf 6858198247 7 0) (branch 6882859147 3 0 (leaf 6860637337 2 0) (leaf 6882885277 3 0))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab457 : GoodTree := GoodTree.mk (branch 6912160153 12 241 (leaf 6911675521 9 866239875622009442944327) (branch 6958088173 6 0 (branch 6920634241 6 6275521 .x (branch 6924741421 8 127843 (.n ⟨6920634367,6,[885841198974],0⟩ .x (leaf 6922252723 2 0)) (branch 6940920643 2 0 .x (leaf 6958034897 1 0)))) (.n ⟨6979268491,6,[55834147927,893346366844],0⟩ (branch 6975072673 5 114147 (branch 6965244011 1 0 .x (leaf 6970456711 1 731)) (leaf 6975114247 11 173139)) (branch 6994680803 6 58099 .x (leaf 6994719619 1 591))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab458 : GoodTree := GoodTree.mk (branch 7077650431 7 716424663 (branch 7012691713 5 2015 (.n ⟨6995574773,7,[1790867141887],6079975⟩ .x (.n ⟨7001321921,10,[112021150734],5390667⟩ (branch 7000981493 4 0 .x (branch 7001253799 5 979 (tip ⟨7001242069,2,[56009936548],0⟩) .x)) (branch 7011444763 1 0 (leaf 7009913299 6 1099) (tip ⟨7011591983,2,[112185471724],0⟩)))) (branch 7022351107 1 0 (.n ⟨7012862483,6,[112205799724,1795292795647],0⟩ (tip ⟨7012820903,7,[1795282151164],0⟩) (branch 7012875703 12 3143 .x (leaf 7014442651 1 209383))) (.n ⟨7056392149,5,[225804548767],0⟩ (branch 7027299451 2 0 .x (leaf 7053322333 3 0)) (branch 7063339489 5 8045 .x (branch 7067079169 7 0 (tip ⟨7066385791,2,[56531086324],0⟩) (tip ⟨7067500597,2,[56540004774],0⟩)))))) (branch 7156541435 4 3850723 (branch 7123145521 2 0 (branch 7122016513 2 0 (branch 7121426797 3 0 (leaf 7088534263 1 0) (leaf 7121856031 1 174445)) (leaf 7123128457 2 0)) (branch 7124004919 4 26969 (leaf 7123154293 2 0) (branch 7148147197 4 0 (tip ⟨7147880023,6,[228732160735],0⟩) .x))) (branch 7226534323 7 0 (branch 7175794783 4 0 (branch 7174023923 1 0 (.n ⟨7170950431,12,[3671526620668],471915⟩ (leaf 7170911617 1 0) .x) (leaf 7174153019 2 0)) (.n ⟨7179480379,9,[57435843028],827881⟩ .x (branch 7204745083 2 0 .x (leaf 7212886657 1 0)))) (branch 7227386011 6 414303219 .x (branch 7241655601 8 10372855 (branch 7236209107 2 0 (leaf 7235298241 9 136844558843) (leaf 7236209173 9 0)) .x))))) (by decide +kernel)

private def tab456 : GoodTree := GoodTree.join ⟨6995561441,3,[],0⟩ tab457 tab458 (by decide +kernel)

private def tab454 : GoodTree := GoodTree.join ⟨6910805443,14,[221145774174,3538332386814],7885⟩ tab455 tab456 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab461 : GoodTree := GoodTree.mk (branch 7374620929 4 0 (branch 7303971193 9 715 (branch 7260025231 6 2151948598871 (branch 7246688161 1 2119 (tip ⟨7244827903,3,[231834492895],0⟩) (.n ⟨7259643121,5,[232308579870],4201⟩ (leaf 7249154653 2 0) .x)) (.n ⟨7284248509,3,[58273988070],0⟩ (branch 7280846119 7 331 .x (leaf 7284036023 1 0)) (branch 7298678689 4 0 (leaf 7293171481 2 3183) .x))) (branch 7347615283 7 0 (branch 7306477501 3 1241 (.n ⟨7304890771,6,[233756504668],495⟩ .x (branch 7304904703 8 0 .x (leaf 7305408091 1 0))) (branch 7317192703 10 3421 .x (leaf 7341604261 2 0))) (branch 7372874821 8 0 (leaf 7358947937 3 406779) (.n ⟨7374613909,6,[58996911268,235987645087],0⟩ (leaf 7374578203 1 0) .x)))) (branch 8106610279 5 6115059 (branch 7410518221 4 0 (branch 7405824403 2 0 (branch 7405432927 14 0 (branch 7395764651 6 583 .x (leaf 7399586587 1 0)) .x) (branch 7407303073 4 757 (leaf 7405958941 7 3753689) (branch 7408338943 12 469647553999 (tip ⟨7407767071,6,[59262136564],32123⟩) (leaf 7408377647 1 0)))) (.n ⟨7492004315,3,[119872069036],0⟩ (branch 7476670897 1 0 (leaf 7469781127 8 25033) (tip ⟨7476675181,1,[59813401444],0⟩)) (branch 7870131223 5 0 (leaf 7526790133 7 1661) (leaf 7932089629 1 0)))) (.n ⟨8123566531,6,[259954128988],113521⟩ (.n ⟨8122778491,12,[64982227924,259928911708,16635450349567],495⟩ (leaf 8121755953 7 0) (leaf 8123301889 1 255359)) (tip ⟨8124033409,4,[259969069087],0⟩)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab462 : GoodTree := GoodTree.mk (.n ⟨8170488121,20,[1045822479487,66932638687231,1070922218995710],96488771084370450220435795⟩ (branch 8169495127 14 2641 (branch 8168935843 11 12018821065 (tip ⟨8145027271,2,[65160218167],0⟩) .x) (tip ⟨8169964321,7,[4183021732351],0⟩)) .x) (by decide +kernel)

private def tab460 : GoodTree := GoodTree.join ⟨8143507597,10,[],591⟩ tab461 tab462 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab463 : GoodTree := GoodTree.mk (branch 8321304577 13 577 (.n ⟨8281951201,7,[4240359014910],58717720289⟩ (branch 8187265783 10 1659 (.n ⟨8185988641,8,[1047806546047],6629⟩ (branch 8182547209 15 11377299205579 (leaf 8182546303 8 0) .x) (branch 8187218911 13 12173541 (tip ⟨8186956801,10,[4191721882110],196424583017⟩) .x)) (branch 8248160161 7 0 (branch 8207137063 17 113273 .x (branch 8208403993 7 0 (leaf 8207141689 1 0) .x)) (branch 8255415229 4 359 (leaf 8253357127 8 597) (branch 8256453769 4 0 .x (branch 8281921267 2 0 (tip ⟨8274250087,9,[16945664178175],0⟩) .x))))) (branch 8318329609 10 1357 (branch 8317330051 7 0 (tip ⟨8317329793,12,[68135565664254],0⟩) (leaf 8318158873 7 5569)) (.n ⟨8319926281,7,[4259802255868],308443⟩ .x (leaf 8320475263 7 5362499451)))) (branch 8522760577 9 4158671 (branch 8330771899 8 55794483455 (tip ⟨8321465311,12,[66571722484,266286889950],141021⟩) (branch 8522758417 15 5296629 (.n ⟨8466281569,5,[1083684040828],0⟩ (branch 8451885961 3 1257 (leaf 8411386657 1 0) .x) (branch 8518762393 2 0 (.n ⟨8476692451,1,[67813539604],0⟩ .x (leaf 8486424733 6 0)) .x)) .x)) .x)) (by decide +kernel)

private def tab459 : GoodTree := GoodTree.join ⟨8170488607,16,[267730570674175],0⟩ tab460 tab463 (by decide +kernel)

private def tab453 : GoodTree := GoodTree.join ⟨7244440807,6,[],472421⟩ tab454 tab459 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab465 : GoodTree := GoodTree.mk (branch 8588861443 15 343 (branch 8588345347 20 1508598665691719 (branch 8562354859 3 1347 (branch 8547688447 8 0 (.n ⟨8529903499,5,[1091827647868],0⟩ .x (leaf 8529903511 6 121615794673)) (branch 8552419819 5 763 .x (.n ⟨8553431317,8,[1094839208575],0⟩ .x (leaf 8560507111 2 0)))) (leaf 8566634941 7 0)) .x) (.n ⟨8628714695,5,[138059435119],1901⟩ (.n ⟨8594640799,12,[275028505567,1100114022271],0⟩ (branch 8588877823 14 30307 .x (.n ⟨8593153955,7,[137490463278],0⟩ (leaf 8593143733 8 0) (leaf 8593173439 5 2355231979))) (.n ⟨8615034259,12,[68920274071],492874053⟩ (branch 8600023213 9 1147 .x (branch 8614042099 4 0 (branch 8614040473 10 0 (leaf 8600050999 3 0) .x) .x)) (branch 8628201529 2 0 (leaf 8615100337 12 15745389) (leaf 8628452449 8 495)))) (.n ⟨8629773073,12,[70695101014015],495⟩ .x (branch 8662280449 4 887 (branch 8648994841 8 30557 (leaf 8630100007 15 479) (branch 8651012131 2 0 .x (leaf 8651012521 1 0))) (branch 8670498649 9 0 (leaf 8666988397 2 0) (.n ⟨8718819181,6,[279002213788],0⟩ (branch 8707439743 4 241 (leaf 8702721187 4 0) .x) (leaf 8740449133 1 0))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab467 : GoodTree := GoodTree.mk (branch 8991193633 1 0 (branch 8922134041 3 0 (branch 8865998023 13 4571 (.n ⟨8809052017,9,[70472416135],18563823⟩ (branch 8782501417 1 0 (branch 8779232713 3 0 .x (leaf 8779234621 1 1783)) (branch 8783372623 3 0 .x (leaf 8807757727 5 331))) (branch 8834741023 8 343 (leaf 8809061773 1 0) (leaf 8852897749 2 0))) (.n ⟨8871520681,9,[283888661791],5293561⟩ (branch 8866004239 5 9453809 .x (branch 8866814323 5 5471 .x (leaf 8870853883 2 0))) (.n ⟨8922072703,16,[285506326494],1614315639289⟩ (tip ⟨8916538681,7,[4565267804668],0⟩) .x))) (branch 8942620783 3 0 (branch 8922307657 6 0 (leaf 8922198013 15 2021) (tip ⟨8934266977,3,[71474135814],0⟩)) (.n ⟨8988322753,11,[287626328094,73632339992574],0⟩ (leaf 8948340349 1 0) .x))) (branch 9091585777 6 0 (.n ⟨9034301435,9,[144548822956],0⟩ (branch 9034296065 5 0 (branch 9021108703 4 57705 (branch 9005495197 3 0 (leaf 9001834549 4 0) (leaf 9013449937 5 0)) (branch 9033775783 2 0 (leaf 9022140943 2 0) (leaf 9034296013 1 0))) .x) (branch 9076273537 12 453 (leaf 9073256011 5 0) (branch 9076456003 3 331 (leaf 9076342783 12 603) .x))) (branch 9207246323 2 0 (.n ⟨9093179257,7,[72745434055],0⟩ .x (leaf 9206721427 4 0)) (.n ⟨9215009281,6,[73720074244,294880296990],0⟩ (leaf 9213348223 4 507) (branch 9215677657 1 0 (leaf 9215191669 8 3851363) (.n ⟨9218493247,14,[18879474169855],53664047205⟩ .x (leaf 9248877181 5 0))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab469 : GoodTree := GoodTree.mk (branch 9418531201 7 1405 (.n ⟨9302024191,5,[74416193527],59589⟩ (branch 9278009413 1 0 (branch 9275328511 11 0 .x (leaf 9275873377 2 0)) (branch 9287579647 13 751 (branch 9287116849 7 349 (leaf 9286569091 1 0) (leaf 9287139097 1 255)) (leaf 9288242143 9 2781))) (branch 9378445297 8 0 (.n ⟨9371354683,5,[299883349854],0⟩ (tip ⟨9305194369,5,[74441554950],383⟩) .x) (tip ⟨9378463657,6,[1200443348094],0⟩))) (branch 9502554067 9 539739 (branch 9502503433 6 0 (branch 9492692983 9 0 (branch 9418531327 7 0 .x (branch 9428520853 1 0 .x (leaf 9491590691 2 0))) (leaf 9492731369 2 0)) .x) (branch 9575467393 5 331 (leaf 9503750449 9 355) (leaf 9579771493 7 0)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab470 : GoodTree := GoodTree.mk (branch 9876212149 2 27733 (branch 9737095063 5 0 (.n ⟨9596567539,10,[76772540310],355⟩ (branch 9590800207 12 737 (leaf 9590792191 9 1227) (leaf 9594976387 4 142801)) (branch 9635964643 9 0 (tip ⟨9596567551,9,[307090161631],341⟩) (branch 9643203091 2 0 .x (leaf 9710108713 1 0)))) (.n ⟨9829876327,9,[78639010615],0⟩ (branch 9741231253 10 6523 (leaf 9741231223 6 106607) (branch 9780357121 2 231 (.n ⟨9741231967,5,[1246877691774],191469⟩ .x (leaf 9770497921 1 455)) (branch 9780357247 6 73965 .x (leaf 9812188051 1 0)))) (branch 9857360803 7 278143 (branch 9832231921 3 0 (leaf 9829876411 1 485) .x) .x))) (branch 9992010823 1 0 (branch 9931676617 7 631 (branch 9881760787 1 0 .x (tip ⟨9907847491,7,[1268204478847],11774398841599⟩)) (leaf 9981957343 6 0)) (branch 10061185013 4 0 (.n ⟨10042574333,6,[160681189327],506333⟩ (branch 10025412541 7 0 .x (leaf 10028516353 4 0)) (branch 10061139967 11 0 .x (tip ⟨10061184481,7,[1287831613567],349⟩))) (.n ⟨10095853567,12,[20676308105214],0⟩ .x (leaf 10099118023 2 0))))) (by decide +kernel)

private def tab468 : GoodTree := GoodTree.join ⟨9589621441,9,[76716971524],521257309⟩ tab469 tab470 (by decide +kernel)

private def tab466 : GoodTree := GoodTree.join ⟨9275323009,16,[],4571⟩ tab467 tab468 (by decide +kernel)

private def tab464 : GoodTree := GoodTree.join ⟨8765735029,6,[],1995⟩ tab465 tab466 (by decide +kernel)

private def tab452 : GoodTree := GoodTree.join ⟨8522760703,9,[],0⟩ tab453 tab464 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab474 : GoodTree := GoodTree.mk (branch 10213052315 5 0 (branch 10200469333 10 2333328363 (branch 10130263753 3 0 (branch 10119619969 6 0 (branch 10119237127 3 75335 (leaf 10106155027 1 0) (tip ⟨10119237613,13,[5181049657854],864485⟩)) (branch 10129046467 3 0 (branch 10120775923 5 174811 .x (tip ⟨10124544721,12,[1295941724287,20735067588604],0⟩)) (tip ⟨10130030857,6,[81040246855],0⟩))) (branch 10132094989 6 255 .x (branch 10183226401 2 0 (branch 10181944483 2 0 (leaf 10174129687 7 1907) .x) (.n ⟨10198679551,8,[326357745631],323⟩ (leaf 10183750081 1 60027) (leaf 10200467071 8 733))))) (.n ⟨10213049885,6,[163408798159],0⟩ (.n ⟨10201161241,4,[81609289927],0⟩ .x (branch 10211537899 2 0 (leaf 10210009783 1 0) .x)) .x)) (.n ⟨10520332909,5,[84162663270,336650653084],0⟩ (.n ⟨10451847907,7,[1337836532094],0⟩ (branch 10351549723 7 650563 (branch 10338901357 1 0 (leaf 10337476243 1 0) .x) (branch 10416324481 2 0 (branch 10352850583 4 721 .x (tip ⟨10353459577,1,[82827676615],0⟩)) (tip ⟨10434962911,4,[333918813148],0⟩))) (.n ⟨10498260313,10,[5375109280255],96329⟩ (leaf 10451864287 7 0) (branch 10503716737 19 9652297 (leaf 10502454271 3 0) (leaf 10519070593 6 0)))) (.n ⟨10600847617,7,[1356908494975],603⟩ (.n ⟨10532693539,3,[337046193247],0⟩ (.n ⟨10520358943,10,[336651486175,5386423778814],0⟩ (leaf 10520358817 4 0) .x) (branch 10572989881 4 0 (branch 10536011107 2 0 .x (leaf 10536011263 6 0)) (leaf 10586402473 5 64895))) (branch 10602121603 6 0 .x (branch 10605895273 3 0 .x (branch 10606395511 9 1368768954965 .x (leaf 10606441921 2 323))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab475 : GoodTree := GoodTree.mk (branch 10737418235 9 0 (.n ⟨10737387515,9,[687192800958],737⟩ (branch 10721126233 6 42865 (branch 10672373587 5 383 (branch 10638965641 5 0 .x (leaf 10652453107 2 495)) (branch 10676742589 4 0 (branch 10676431417 4 4715 (.n ⟨10672414303,15,[5464276123134],237⟩ .x (leaf 10673635813 14 979)) .x) (branch 10676950993 2 0 .x (leaf 10691870719 5 57936991055)))) (.n ⟨10736099329,20,[87950125703164],1716844113519⟩ (leaf 10736025605 5 0) (leaf 10736873473 6 0))) .x) (branch 11001575413 6 0 (branch 10977711961 9 1003 (.n ⟨10893324601,20,[22309528782847],18945758503310796541744169929⟩ (branch 10775740123 2 0 (leaf 10763426371 4 16888440133) (branch 10843295767 4 591 .x (leaf 10843875317 1 0))) (branch 10907435767 4 0 .x (branch 10946963753 1 0 .x (branch 10976400289 1 352451 .x (tip ⟨10976410369,6,[1404980527228],62437⟩))))) (branch 10979094067 8 0 (tip ⟨10978404949,6,[1405235833468],0⟩) (tip ⟨10996023253,6,[351872744094],0⟩))) (branch 11013367711 7 467 (branch 11013343153 12 0 (leaf 11001657973 9 1015) .x) (branch 11092973113 9 7652691 (branch 11028039515 4 0 (branch 11022791281 7 631 .x (tip ⟨11024826367,6,[88198610934],0⟩)) (branch 11091853483 7 0 (leaf 11089831807 1 25435) .x)) (leaf 11097095497 1 0))))) (by decide +kernel)

private def tab473 : GoodTree := GoodTree.join ⟨10638705631,13,[85109645044,5447017283068],576871360991⟩ tab474 tab475 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab478 : GoodTree := GoodTree.mk (branch 11377093871 3 0 (branch 11257489793 8 3167 (.n ⟨11100225457,5,[1420828858495],307965⟩ (branch 11100193711 4 81733 (leaf 11099127271 5 307823) .x) (branch 11206397833 5 0 (.n ⟨11152276297,6,[89218210375,1427491366015],0⟩ (leaf 11137355161 1 0) (leaf 11179108309 2 0)) (.n ⟨11239362493,8,[5754553596415],0⟩ (.n ⟨11224993279,5,[89799946231],0⟩ .x (tip ⟨11239351819,6,[1438637032830],0⟩)) (leaf 11240713213 8 5397601)))) (branch 11300760469 5 119360731 (branch 11286083329 6 173127 (branch 11267731277 1 0 .x (leaf 11282919181 14 55245317221)) (leaf 11294882233 6 0)) (branch 11372497321 2 631 (.n ⟨11348366051,2,[181573856814],0⟩ (leaf 11306891647 7 47965) (leaf 11348367193 10 0)) (leaf 11374940911 6 573616444796120273)))) (.n ⟨11448369661,20,[91586957284],29143⟩ (.n ⟨11389729693,9,[364471350174],0⟩ (leaf 11385666289 16 12295285718877) (.n ⟨11430494273,6,[2926206533884],162015⟩ .x (.n ⟨11442014803,14,[366144473695],0⟩ (leaf 11439087487 9 27881) .x))) (branch 11450451967 12 2858531153 (branch 11450433667 5 365 (leaf 11449060351 5 0) .x) (branch 11462133187 4 0 (branch 11462055481 2 371 (.n ⟨11450458111,11,[5862634552828],4047⟩ .x (leaf 11451148801 5 7409)) .x) (branch 11503271779 5 5894455651 (branch 11483869501 2 0 (leaf 11481050611 1 0) .x) (branch 11503568915 4 1239 .x (leaf 11504529073 3 2925))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab479 : GoodTree := GoodTree.mk (branch 11576540947 1 2635 (branch 11539202179 8 1133 (.n ⟨11539174663,9,[369253589214],0⟩ (.n ⟨11515170577,6,[92121364615,1473941833854],0⟩ .x (leaf 11516992129 3 757)) .x) (.n ⟨11575114603,12,[370403667294],0⟩ (branch 11540610727 10 0 .x (leaf 11575114057 1 0)) (branch 11576452303 3 3067 .x (tip ⟨11576536669,1,[92612293348],0⟩)))) (branch 11811066773 8 0 (branch 11594200381 7 493008205 .x (branch 11718851467 4 4715 (branch 11697762613 4 5883 (branch 11595542689 2 0 .x (leaf 11623381213 1 0)) .x) (leaf 11809628171 6 0))) (branch 12081192649 4 0 (branch 11981600863 1 0 (branch 11927922163 2 0 (leaf 11921953769 1 0) .x) (branch 12078061579 1 0 (leaf 11988986563 1 0) .x)) .x))) (by decide +kernel)

private def tab477 : GoodTree := GoodTree.join ⟨11505383293,5,[],3307983⟩ tab478 tab479 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab481 : GoodTree := GoodTree.mk (branch 12503184181 7 7876524037850741 (.n ⟨12359017451,7,[197744279215,3163908467455],0⟩ (branch 12196488481 4 0 (branch 12101208643 1 0 (branch 12083694751 5 467 (branch 12082268647 7 0 .x (leaf 12082530181 5 0)) (leaf 12101046283 1 0)) (leaf 12137636915 9 227905437013)) (.n ⟨12357524161,5,[395440773151,1581763092607],323⟩ (.n ⟨12267849967,8,[98142799734],0⟩ .x (leaf 12357461633 2 0)) .x)) (branch 12359041013 6 0 (tip ⟨12359032831,15,[6327824809468,404980787806207],110608891⟩) (.n ⟨12502859071,11,[400091490271,6401463844348],115787766907871345⟩ (branch 12364808093 2 0 .x (branch 12502135879 8 88237702007 (tip ⟨12475697267,2,[199611156271],0⟩) .x)) (leaf 12503121851 6 323)))) (.n ⟨13281753853,5,[425016123294],0⟩ (branch 13149392863 7 7455977 (branch 13133447167 10 0 (branch 12513511051 5 731 .x (branch 12515704291 2 603 .x (branch 13046613607 1 77553 .x (leaf 13046663137 1 0)))) (leaf 13149392383 6 0)) (.n ⟨13275424003,11,[6797017089535],495⟩ (.n ⟨13274588521,14,[1699147330687],237199675495⟩ (tip ⟨13149396991,7,[105195175924,6732491259388],8015709⟩) .x) (tip ⟨13276209151,6,[106209673204],0⟩))) (branch 13304330533 7 0 (branch 13287198061 5 141537 (leaf 13286775553 5 0) (branch 13304306119 1 0 (leaf 13304099713 1 0) .x)) (branch 13386321409 7 0 (branch 13343863643 1 0 (tip ⟨13304330623,5,[425738579934],0⟩) (leaf 13346307547 1 0)) .x)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab482 : GoodTree := GoodTree.mk (branch 13716383413 6 0 (.n ⟨13713909631,4,[438845108188],0⟩ (branch 13578395563 1 0 (branch 13514254753 6 1247 (.n ⟨13388931271,6,[107111450164],601673⟩ .x (branch 13403652331 2 79943 .x (leaf 13445866639 6 0))) (tip ⟨13551418859,9,[867290806975],255⟩)) (branch 13582272493 3 0 (leaf 13579444537 2 0) (branch 13614190873 10 467 (leaf 13585780993 5 0) (.n ⟨13706541889,5,[1754437361790],0⟩ .x (tip ⟨13712704609,1,[109701636868],0⟩))))) (.n ⟨13714735207,5,[1755486106495],534089⟩ (.n ⟨13714145581,8,[1755410634367],59129⟩ (leaf 13713953761 1 0) .x) (branch 13715872207 8 24809 (tip ⟨13715635711,8,[109725085687],0⟩) .x))) (.n ⟨13805955073,20,[28953186293252094],3586933⟩ (branch 13716396367 19 4394813610828507 .x (.n ⟨13748055001,2,[109984440007],0⟩ (tip ⟨13719752989,13,[112392216485887],577⟩) (tip ⟨13749076681,5,[439970453788],0⟩))) (tip ⟨13805963263,7,[7068653190655],0⟩))) (by decide +kernel)

private def tab480 : GoodTree := GoodTree.join ⟨13387075609,7,[],0⟩ tab481 tab482 (by decide +kernel)

private def tab476 : GoodTree := GoodTree.join ⟨12081962539,1,[],2157⟩ tab477 tab480 (by decide +kernel)

private def tab472 : GoodTree := GoodTree.join ⟨11098854649,5,[88790837191],0⟩ tab473 tab476 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab485 : GoodTree := GoodTree.mk (branch 13916175241 4 26061 (.n ⟨13823337859,14,[28310195935231],7762556166353⟩ (.n ⟨13821676801,7,[110573414407,442293657631],206401⟩ .x (tip ⟨13822725247,6,[110581801975],0⟩)) (branch 13839570937 7 0 .x (branch 13849591681 4 104550339 (leaf 13844846809 8 1551648989) (leaf 13914469441 3 120766719)))) (.n ⟨14025752557,4,[112206020455],0⟩ (branch 13989441653 6 3752667 (.n ⟨13958533459,12,[446673070684],3785069⟩ (.n ⟨13948062847,8,[1785352044414],507⟩ (leaf 13922673049 2 7619) (leaf 13956919807 5 0)) (leaf 13989428321 2 0)) (branch 14000163683 2 0 (branch 13991109539 4 0 .x (leaf 13999940167 12 355)) (branch 14002683893 5 0 .x (branch 14025724969 4 1907 (leaf 14025645359 1 0) .x)))) (branch 14245456513 20 0 (branch 14225479171 2 0 (branch 14114367643 5 0 (branch 14107040659 1 0 (.n ⟨14031536707,1,[112252293655],0⟩ .x (leaf 14057897443 1 0)) (leaf 14107394411 2 96749)) (branch 14142022789 1 0 (leaf 14132761471 1 59339) (leaf 14177040613 2 0))) (branch 14244032983 2 0 (leaf 14243706559 3 0) (leaf 14244194149 2 887))) (tip ⟨14247941941,8,[7294946273791],88779045999⟩)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab487 : GoodTree := GoodTree.mk (.n ⟨14492497891,3,[463759932510],0⟩ (.n ⟨14425784315,8,[3693000784639],879⟩ (branch 14359100953 4 0 (branch 14351857441 3 102482175 (branch 14347943773 1 0 (leaf 14341953469 1 0) (leaf 14348121847 1 0)) (branch 14358085783 2 0 .x (leaf 14358960757 8 1659))) (.n ⟨14359168921,13,[459493405468],227679⟩ .x (branch 14407751803 1 0 .x (leaf 14408449123 1 0)))) (branch 14454873703 13 0 (leaf 14453062651 4 20829683) (branch 14488868431 6 0 (.n ⟨14472445849,1,[115779566790],0⟩ (leaf 14470926367 5 0) .x) (leaf 14489976481 5 975)))) (branch 14634423031 8 2896194633 (branch 14616268489 6 480378831 (branch 14606139379 3 235 (branch 14568057859 1 0 .x (leaf 14604038587 1 0)) (branch 14607169921 1 0 .x (tip ⟨14612955019,5,[467614560607],53790709⟩))) .x) (branch 14634450673 6 0 .x (leaf 14682780991 6 329)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab488 : GoodTree := GoodTree.mk (.n ⟨16238248321,23,[8513518735720444,34054074942881790],1577251316447731636960119571023⟩ (branch 14983992493 4 0 (branch 14827147483 5 0 (branch 14815534141 6 27727 (branch 14749227817 5 373 (tip ⟨14745862111,9,[117966896884],849⟩) (leaf 14811659521 11 3949027)) (branch 14816733173 2 743 (leaf 14816729971 6 455) .x)) (branch 14829967939 6 710957645393 (tip ⟨14828185921,4,[118625487364],862927⟩) (leaf 14966838841 3 2881))) (branch 15771995971 1 0 (branch 15079722319 2 0 .x (leaf 15739758241 2 0)) (branch 16213220071 1 123615 (branch 16046282011 2 0 .x (leaf 16210324831 4 29659)) .x))) (branch 16339913059 9 365 (branch 16245541489 6 467 (branch 16243596673 11 53919999 (leaf 16243589371 3 241) .x) (branch 16246833451 3 0 (branch 16245556981 9 38813951 .x (leaf 16246603651 4 3183)) (branch 16247444803 5 0 .x (branch 16261384927 1 0 .x (leaf 16337956993 8 887))))) .x)) (by decide +kernel)

private def tab486 : GoodTree := GoodTree.join ⟨14695231087,5,[117561848694,1880989579134],0⟩ tab487 tab488 (by decide +kernel)

private def tab484 : GoodTree := GoodTree.join ⟨14295760693,7,[],0⟩ tab485 tab486 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab490 : GoodTree := GoodTree.mk (branch 16374007297 11 857 (branch 16366108543 11 5339987 (.n ⟨16363112329,7,[2094478378108],0⟩ (leaf 16340961631 8 0) (tip ⟨16365078811,17,[33515681404927],7488160475⟩)) (.n ⟨16371946051,6,[130975568407],4181⟩ (tip ⟨16366174207,7,[130929393655],0⟩) .x)) (branch 16633644163 6 0 (.n ⟨16416808955,7,[262668943278],242243⟩ (branch 16413882577 10 0 (branch 16374529663 8 64089 .x (leaf 16374560767 6 5624533)) .x) (.n ⟨16548626419,9,[33891586906111],255⟩ (branch 16453530913 3 0 .x (leaf 16512844927 3 0)) (branch 16563810937 1 0 .x (leaf 16565896339 1 0)))) (branch 16642930621 12 3951073 (branch 16634652169 10 132040545 (leaf 16634350393 6 235) (branch 16640641057 2 0 (leaf 16638673057 4 0) (leaf 16642871017 4 718921))) (.n ⟨16955236351,9,[542567563231],583⟩ (branch 16910651599 3 834403 .x (tip ⟨16928554081,7,[135428432644],0⟩)) (.n ⟨17041727713,4,[545335286815],0⟩ (.n ⟨16999166617,2,[135993332934],0⟩ (tip ⟨16972849489,1,[135782795911],0⟩) .x) (leaf 17042130121 11 1042430965)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab491 : GoodTree := GoodTree.mk (.n ⟨17176674313,12,[140711315972095],0⟩ (.n ⟨17043546271,21,[558482924208127],5263754047835873570768621⟩ .x (branch 17106469423 3 0 (branch 17059774693 4 0 (leaf 17052078545 2 0) (branch 17104807009 5 422905 (leaf 17063215993 5 0) .x)) (branch 17106960523 5 4973 (leaf 17106493951 7 584523) (branch 17141586433 4 0 (leaf 17121148771 3 25321) (leaf 17166731203 4 0))))) (branch 17335535857 3 0 (branch 17259425165 4 2846503769 (branch 17199116083 4 0 (leaf 17189772961 1 0) (branch 17256484351 10 631 (branch 17214204967 4 109787 .x (leaf 17230166941 1 8035)) .x)) (.n ⟨17280149881,9,[2211859184764],1365⟩ (leaf 17269585603 1 0) (branch 17302027747 2 0 (leaf 17301995287 1 489) (leaf 17323485601 5 1629)))) (branch 17603452771 6 2925589197 (branch 17480893939 6 109126564442059333 (branch 17414941633 1 0 (tip ⟨17408409769,4,[139267278148],583⟩) (branch 17480428717 4 3539 (tip ⟨17423138749,1,[139385109990],0⟩) .x)) (branch 17491029961 4 0 (leaf 17481910783 6 0) (branch 17558469199 2 569085 .x (leaf 17601298109 2 0)))) (.n ⟨17618102407,19,[36081873729535],848404724643296507⟩ (leaf 17618102137 4 0) (branch 17738020339 6 3291 (branch 17618173921 4 6869 (tip ⟨17618104033,10,[9020469264895],30463⟩) (branch 17728426279 3 0 .x (leaf 17738000839 1 0))) (leaf 17743039219 7 2303)))))) (by decide +kernel)

private def tab489 : GoodTree := GoodTree.join ⟨17042530303,13,[],0⟩ tab490 tab491 (by decide +kernel)

private def tab483 : GoodTree := GoodTree.join ⟨16340879329,21,[535457933852671],25951329624310458996291⟩ tab484 tab489 (by decide +kernel)

private def tab471 : GoodTree := GoodTree.join ⟨13807621609,18,[1767375565948,1809792579534847],275304415318571479⟩ tab472 tab483 (by decide +kernel)

private def tab451 : GoodTree := GoodTree.join ⟨10100957617,7,[],0⟩ tab452 tab471 (by decide +kernel)

private def tab409 : GoodTree := GoodTree.join ⟨6643388161,6,[],763091⟩ tab410 tab451 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab497 : GoodTree := GoodTree.mk (branch 18152804347 7 162661 (.n ⟨17985141247,12,[143881129975],237⟩ (branch 17844666241 10 70533697 .x (.n ⟨17868216577,8,[142945732615],0⟩ .x (.n ⟨17896680619,3,[572693779804],373⟩ (branch 17873876059 4 343 (leaf 17868533341 2 0) (tip ⟨17888373193,7,[9158847074815],489⟩)) (branch 17984616961 9 1412479823093300819 (leaf 17982382153 1 0) .x)))) (branch 18148610617 5 1011 (.n ⟨18029434219,4,[576941895007],999⟩ (branch 18010990267 3 0 (leaf 18010859323 4 0) (leaf 18011123617 4 0)) (branch 18065381989 6 25063 (branch 18044385679 7 62807842925 (tip ⟨18035262841,7,[144282102724],8255483⟩) .x) (leaf 18067536313 2 0))) (branch 18149623267 6 0 .x (leaf 18152416003 4 0)))) (.n ⟨18185943169,21,[145487545350,37244811610110],0⟩ (branch 18152947711 12 13715651 .x (leaf 18183653827 1 229)) (.n ⟨18186363121,8,[145490904967],3853015⟩ (leaf 18186358513 9 0) (branch 18293456347 4 453 (branch 18293317267 3 7879 (leaf 18236797921 1 0) .x) (branch 18497771161 8 1217 (branch 18426683263 1 0 .x (tip ⟨18430018561,6,[147440148487,2359042375807],0⟩)) .x))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab499 : GoodTree := GoodTree.mk (branch 19192988671 5 3743367509 (.n ⟨18756873781,4,[600219960991],0⟩ (.n ⟨18610362367,10,[38114022127615],453⟩ (branch 18559637941 1 0 (leaf 18553992643 8 323) (branch 18575132939 5 2881 .x (branch 18576426259 1 0 .x (leaf 18600641881 2 5841)))) (branch 18708607189 5 6698257627 (leaf 18610388611 4 189305) (leaf 18756779353 2 0))) (branch 19153026943 14 6735 (branch 18985241137 5 1021 .x (branch 19039685443 3 1387 (leaf 19006998923 1 0) .x)) (.n ⟨19190158147,6,[2456340242814],0⟩ (branch 19159429357 1 424055 (leaf 19156071877 1 0) (branch 19181454413 3 0 (tip ⟨19179242881,6,[153433943044],4573⟩) .x)) (leaf 19190769653 8 669519)))) (branch 19446748033 7 6493 (branch 19412811169 6 0 (.n ⟨19323999559,9,[2473471943551,39575551096828],0⟩ (branch 19193135077 7 0 (leaf 19193134927 5 32465) (tip ⟨19322783413,8,[618329069215],349⟩)) (branch 19409256577 3 0 (leaf 19324971413 1 0) (leaf 19409257123 3 0))) (branch 19445279149 3 59389 (leaf 19425273923 5 0) .x)) (.n ⟨19714764061,5,[157718112487],0⟩ (branch 19606763809 2 0 (branch 19472205913 4 0 (leaf 19446782293 1 0) (branch 19482478621 4 0 .x (leaf 19510847821 1 1643))) (branch 19714720393 7 0 (leaf 19659752779 3 0) .x)) (branch 19856102401 2 0 (.n ⟨19714801633,3,[630873652255],0⟩ .x (branch 19755938617 1 0 .x (leaf 19855951219 1 0))) (leaf 19964016347 4 229))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab500 : GoodTree := GoodTree.mk (branch 20363810209 8 101877661519 (.n ⟨20238004609,4,[647616147487],0⟩ (branch 20071357321 1 0 (.n ⟨20012463673,3,[640398837535],0⟩ (branch 19965060781 3 0 .x (leaf 19969037929 4 637)) (.n ⟨20050684261,3,[160405474087],0⟩ (leaf 20042868361 5 0) .x)) (branch 20191705087 15 191064392413 (branch 20142620299 4 0 (leaf 20118657619 1 0) (leaf 20191618621 3 0)) (tip ⟨20201996209,5,[161615969668],0⟩))) (.n ⟨20350722979,7,[651223135324],170253541765601⟩ (branch 20262396961 5 2015394679 (leaf 20239162849 5 1290807801423) (.n ⟨20275560437,6,[324408966990],5404381⟩ (leaf 20262523201 9 0) .x)) .x)) (.n ⟨20400933517,6,[2611319490175],79483⟩ (branch 20367540223 10 365 (leaf 20366433379 3 0) (branch 20389345411 3 0 .x (leaf 20398448659 6 0))) (.n ⟨20413356031,12,[2612909571964],0⟩ (leaf 20401055743 20 790996053322089285) (branch 20422551511 8 10877190487 .x (leaf 20423766553 1 0))))) (by decide +kernel)

private def tab498 : GoodTree := GoodTree.join ⟨19965046303,5,[],751⟩ tab499 tab500 (by decide +kernel)

private def tab496 : GoodTree := GoodTree.join ⟨18551656969,8,[9498448368127],4178811⟩ tab497 tab498 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab503 : GoodTree := GoodTree.mk (branch 21201685123 10 28925 (branch 21007272823 13 224343074119 (.n ⟨20831462401,5,[2666427187324],1641⟩ (.n ⟨20543655739,1,[164349245908],0⟩ (tip ⟨20507113681,6,[164056909444],597⟩) (leaf 20549090923 4 534729)) (branch 21004510081 6 0 (branch 20838308971 4 0 .x (leaf 20907497047 5 4571)) (tip ⟨21005034367,9,[168040274934],0⟩))) (branch 21038127469 9 255487 (branch 21037815193 5 0 (leaf 21034792957 1 0) .x) (branch 21067948807 7 577 (branch 21067823233 3 2007 (tip ⟨21040665691,1,[168325325527],0⟩) .x) (.n ⟨21172679377,1,[169381435014],0⟩ (leaf 21068324863 6 0) .x)))) (branch 21347434477 4 0 (branch 21277411261 9 9649026281 (leaf 21203804161 11 7271) (branch 21307064315 2 0 (leaf 21306499393 5 0) (leaf 21344745031 8 231))) (.n ⟨21360264637,7,[170882117095],1241⟩ (branch 21357395797 5 0 (leaf 21353861083 1 0) .x) (branch 21383235871 10 1879 (tip ⟨21374812807,12,[2735976039294],20083417⟩) (leaf 21383272429 3 329))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab504 : GoodTree := GoodTree.mk (branch 21516197281 9 8831363173 (branch 21457494049 9 3949029 (branch 21445307623 14 7848167 (branch 21442211563 4 0 .x (leaf 21444911161 4 48577)) .x) (branch 21474836479 12 1525 (branch 21474667519 12 1072213647837157 (leaf 21473726467 1 0) .x) .x)) (branch 21782706937 6 0 (branch 21542568259 8 3181335133 (.n ⟨21540560473,7,[689297935135],0⟩ (leaf 21540559531 2 0) .x) (branch 21681565301 4 0 (leaf 21548931643 3 0) .x)) (branch 21830687617 6 0 (branch 21820233727 4 0 (branch 21820228267 2 359 (leaf 21814855927 2 0) .x) (leaf 21830246281 4 0)) (branch 21955423879 6 48193 (branch 21885009133 4 0 (leaf 21885003187 2 0) (leaf 21951560551 1 0)) (leaf 21955528627 3 0))))) (by decide +kernel)

private def tab502 : GoodTree := GoodTree.join ⟨21383578295,1,[],0⟩ tab503 tab504 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab506 : GoodTree := GoodTree.mk (branch 22515023861 8 0 (branch 22274789917 4 0 (.n ⟨22003150783,4,[704100825054],0⟩ (branch 21992046463 11 4955 (leaf 21958167193 4 0) (leaf 21998585473 1 0)) (branch 22194190927 1 0 (branch 22003315903 5 633 .x (.n ⟨22189128601,1,[177513028807],0⟩ (leaf 22186969891 1 979) .x)) (branch 22197517513 4 0 .x (leaf 22200408661 1 0)))) (branch 22358392789 1 0 (.n ⟨22341019609,9,[45754408159230],7490552293⟩ .x (leaf 22351160863 11 769607161)) (tip ⟨22404995233,8,[716959847454],341⟩))) (.n ⟨22781137801,3,[182249102404],3455055⟩ (.n ⟨22744988773,4,[727839640734],0⟩ (branch 22609643503 1 0 (branch 22600183213 2 0 (leaf 22563187369 4 5980401) (branch 22607267587 6 205397 .x (leaf 22607281261 5 3483430001))) (.n ⟨22696734769,4,[726295512607],0⟩ (branch 22613784973 5 0 .x (leaf 22696732091 2 3933)) (leaf 22703691733 4 581883))) (branch 22749902773 5 0 (branch 22749158881 9 757 (branch 22749011287 2 0 (leaf 22747758133 1 0) .x) .x) (branch 22754360737 4 0 (leaf 22753042037 2 0) .x))) (branch 22872592193 7 95833 (branch 22803788149 2 1357 .x (.n ⟨22853539129,1,[182828313028],0⟩ (leaf 22807931989 5 0) (leaf 22871266867 3 0))) (.n ⟨22875448831,15,[46848919205887],0⟩ (leaf 22875405823 10 1271) (.n ⟨22878173813,6,[5856812496127],329⟩ .x (tip ⟨22884077581,1,[183072620647],0⟩)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab507 : GoodTree := GoodTree.mk (branch 23081073313 7 0 (branch 22898112511 8 235 .x (branch 22987520629 5 597 .x (branch 23067894301 2 0 (tip ⟨23010770863,4,[736344667614],0⟩) .x))) (branch 23191942273 4 26345 (branch 23085272701 11 14830584980457413179605 (leaf 23082543103 6 0) (leaf 23152904563 7 0)) (branch 23617814561 5 733639 (.n ⟨23395525183,4,[748656805854],0⟩ (leaf 23279971927 5 359) (branch 23437724651 1 0 (leaf 23434775573 1 0) .x)) (branch 23619256331 5 0 .x (leaf 23619436543 6 0))))) (by decide +kernel)

private def tab505 : GoodTree := GoodTree.join ⟨22884122593,3,[],0⟩ tab506 tab507 (by decide +kernel)

private def tab501 : GoodTree := GoodTree.join ⟨21955549081,8,[702577570591],0⟩ tab502 tab505 (by decide +kernel)

private def tab495 : GoodTree := GoodTree.join ⟨20426099765,8,[20916326159356],237⟩ tab496 tab501 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab511 : GoodTree := GoodTree.mk (branch 23622320117 10 290919 .x (branch 23974388029 4 27371 (branch 23843859941 1 0 (branch 23784791393 4 1347 (leaf 23673805661 2 0) .x) (branch 23967584161 5 255 (leaf 23947037713 3 3651277) (leaf 23967586303 6 533335))) (branch 24050185643 2 28381 (tip ⟨23978037121,4,[767297187871],0⟩) (tip ⟨24167579647,10,[193340637174],0⟩)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab512 : GoodTree := GoodTree.mk (branch 25001714203 8 173139 (branch 24388586113 6 255 (branch 24242085247 21 146919 (branch 24226388113 6 0 (branch 24224988913 5 229 (leaf 24224890811 1 0) .x) .x) .x) (.n ⟨24718082047,7,[197744656374],0⟩ (branch 24715041131 5 633 (branch 24390045283 1 0 (leaf 24390022561 5 507) (branch 24392976919 1 343 .x (branch 24536416189 1 1363 .x (tip ⟨24715040131,5,[790881284190],453⟩)))) (leaf 24718011329 4 0)) (branch 24951485401 3 373 (branch 24806500171 3 3887313 (branch 24725087519 2 0 .x (leaf 24729421079 1 0)) (leaf 24951346937 1 0)) (branch 24954214477 2 4831 .x (leaf 24954535231 8 4461))))) (.n ⟨26298809881,18,[3366247664764,215439850545151,861759402180604],0⟩ (branch 26295115009 12 4179543243 (branch 25006368091 3 0 (branch 25006118593 2 0 (tip ⟨25001826943,6,[800058462175],0⟩) .x) (leaf 26143246849 1 0)) (.n ⟨26297109529,12,[841507504927],3582085639985192789⟩ (branch 26295449581 5 4555 .x (tip ⟨26295575491,6,[841458415708],497410767⟩)) (.n ⟨26298793981,13,[210390351847],16503225090739524569⟩ (leaf 26298760207 5 0) .x))) (branch 26563499773 6 0 (branch 26317466863 2 0 (leaf 26305645321 5 326987) (branch 26352808633 1 0 (leaf 26320780261 2 0) (branch 26539719107 1 0 .x (leaf 26552418301 6 53865235813)))) (tip ⟨26573888221,4,[212591105767],0⟩)))) (by decide +kernel)

private def tab510 : GoodTree := GoodTree.join ⟨24222031753,2,[],0⟩ tab511 tab512 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab513 : GoodTree := GoodTree.mk (branch 27431718253 6 235 (.n ⟨27104542883,4,[1734690744508],0⟩ (.n ⟨26806520809,5,[857808665887,3431234663550],0⟩ (branch 26784716473 7 0 (branch 26608664563 2 0 (branch 26603791591 1 0 .x (tip ⟨26608610899,3,[212868887188],0⟩)) (branch 26774670367 8 3302081 .x (tip ⟨26777862541,6,[214222900324],359⟩))) .x) (branch 26959292221 6 1064386815 (.n ⟨26940817013,7,[6896849155327],927169⟩ (tip ⟨26891720131,2,[215133761044],0⟩) (.n ⟨26943996101,4,[431103937614],0⟩ .x (leaf 26952321889 1 0))) (.n ⟨27012645763,5,[864404664415],0⟩ .x (.n ⟨27028567711,3,[216228541684],373⟩ (leaf 27017595487 6 10170876141) .x)))) (branch 27427766941 6 5694435 (branch 27425741821 5 7132168521 (branch 27156469369 4 0 .x (branch 27171578191 7 51497161 .x (branch 27283263823 9 613 .x (leaf 27423913963 1 0)))) (leaf 27427407871 6 999309903)) (branch 27431268223 9 0 (branch 27431220127 6 38813927 (leaf 27428421967 5 0) .x) (.n ⟨27431272447,12,[56179245971455],881⟩ (leaf 27431271421 11 453) .x)))) (.n ⟨27615079441,16,[14138920673788],6667580935748937958107⟩ (branch 27610224643 6 0 (branch 27531541309 4 10373193 (branch 27530803759 10 1351 (branch 27516957913 3 1759 (leaf 27516944473 1 0) .x) .x) .x) (leaf 27610240201 12 4288701533)) (branch 27699129133 6 3289049 (branch 27648509953 10 3657 (branch 27643340419 5 0 .x (tip ⟨27643353601,6,[884587315230],341⟩)) (branch 27686339929 7 7424491 (tip ⟨27682326271,6,[885834440670],5723⟩) (branch 27689667211 5 24364247 (leaf 27689169331 1 0) .x))) (branch 27897096193 6 0 (branch 27763597301 6 5103 .x (leaf 27855906881 4 0)) (branch 27900455329 6 0 .x (tip ⟨27911962663,3,[893182805214],0⟩)))))) (by decide +kernel)

private def tab509 : GoodTree := GoodTree.join ⟨26594926579,5,[],0⟩ tab510 tab513 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab516 : GoodTree := GoodTree.mk (branch 27978721999 4 349 (.n ⟨27917287411,11,[228698418470908],0⟩ (leaf 27917234143 7 0) .x) (branch 28305401521 5 359 (branch 28219730689 1 0 (branch 28109298919 1 349 (branch 28005154133 5 603 (leaf 27978776573 6 278667814785573993) .x) (branch 28214296189 3 41589 (leaf 28209781189 3 2923) .x)) (.n ⟨28228739029,5,[3613278595710],0⟩ (leaf 28221852961 6 359) (tip ⟨28265512831,5,[904496410588],7646675⟩))) (.n ⟨28435449647,5,[1819868777407],0⟩ (branch 28312281601 10 6603882731 (tip ⟨28309894219,6,[226479153748,3623666460028],371⟩) (tip ⟨28427970271,2,[227423762164],0⟩)) (.n ⟨28450958299,6,[227607666390],5301119⟩ .x (branch 28451012263 5 0 .x (leaf 28491682903 1 0)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab517 : GoodTree := GoodTree.mk (.n ⟨28974180769,10,[59339122214908],0⟩ (.n ⟨28696461349,8,[3673147052670],15877491⟩ (.n ⟨28495882549,8,[227967060390],6007⟩ (leaf 28493281951 6 123733) (branch 28593913729 3 62289 .x (.n ⟨28626135035,5,[1832072642236],0⟩ (leaf 28598074249 1 497) .x))) (branch 28851486095 3 0 (branch 28817978533 4 0 (branch 28696529863 3 0 .x (leaf 28817963011 2 0)) (leaf 28823029453 2 0)) (branch 28941734089 11 420990939 (leaf 28926077611 7 0) .x))) (branch 29318601637 6 0 (.n ⟨29172702409,5,[933526477087],1507⟩ (.n ⟨28986447769,1,[231891582151],0⟩ (branch 28980147907 2 0 (tip ⟨28978295449,1,[231826363588],0⟩) (leaf 28982395489 1 0)) (branch 29127344111 1 0 (leaf 28996618537 1 0) (leaf 29136143531 1 0))) (.n ⟨29212249249,7,[3739167903868],986728557⟩ (leaf 29205934591 8 613) (tip ⟨29268845791,5,[936603065311],331⟩))) (branch 29498307943 3 0 (.n ⟨29352720289,5,[939287049247],5368649⟩ .x (leaf 29366418719 2 0)) (branch 29498533363 7 2911 .x (branch 29629205863 3 652649 (leaf 29549384713 5 619879) .x))))) (by decide +kernel)

private def tab515 : GoodTree := GoodTree.join ⟨28492600789,4,[],231⟩ tab516 tab517 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab519 : GoodTree := GoodTree.mk (.n ⟨32679903103,12,[16732110388734],58552805⟩ (.n ⟨32422544629,8,[1037521428127,16600342850047],5713⟩ (.n ⟨31479425443,7,[1007341614174],0⟩ (.n ⟨29967995773,5,[958975864734],0⟩ (.n ⟨29879124511,7,[239032996084],4187046253⟩ (leaf 29633460607 6 79069) (leaf 29931749041 8 63622636103)) .x) (branch 32418670621 4 763 (leaf 32270075491 1 0) .x)) (.n ⟨32574023149,6,[260592185188],2045⟩ (branch 32476626817 2 688097 (branch 32424591361 5 597 .x (leaf 32471034601 3 0)) (branch 32494269763 3 3976517 (leaf 32493268897 3 1991) (leaf 32495980093 2 0))) (branch 32673919363 12 130247 (leaf 32592385591 5 3883599) (leaf 32675883619 3 0)))) (branch 32681766937 9 0 (leaf 32681759623 9 0) (branch 32732284033 2 0 (leaf 32731967617 5 0) (branch 32732348413 7 507 .x (leaf 32743892101 6 355))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab520 : GoodTree := GoodTree.mk (branch 33272825881 2 0 (branch 33013432567 6 0 (.n ⟨32748875227,6,[4191856029054],338167⟩ .x (branch 32749121311 11 8589138291 .x (leaf 32830270867 2 241))) (branch 33091287787 7 2255 (branch 33025949569 5 633 (leaf 33025815457 2 0) .x) (branch 33246352417 4 30963 (branch 33097000339 2 0 .x (leaf 33246337027 5 7515)) (branch 33271498243 7 0 (branch 33252179497 1 0 .x (leaf 33268637323 2 0)) .x)))) (.n ⟨33285865471,12,[272677809938428],65925268045⟩ (branch 33285611521 4 235 (branch 33277345663 11 767 (branch 33273151843 3 0 .x (branch 33273156673 4 0 .x (leaf 33273350167 10 603))) (leaf 33285408769 2 0)) (branch 33285733633 4 0 .x (tip ⟨33285860863,7,[1065147547615],373⟩))) (branch 34075049353 4 6517 (branch 33945698491 5 25943 (branch 33906294271 10 8078022649157 (.n ⟨33857108161,10,[270856865284],373⟩ .x (leaf 33904263511 4 0)) (leaf 33943996993 5 7935)) .x) (.n ⟨34122257599,7,[272978060788],483⟩ (branch 34119351649 2 0 (tip ⟨34083444649,6,[1090670228764],0⟩) (leaf 34119516847 5 1018188253)) (branch 34170622921 4 0 (leaf 34126449793 1 0) (leaf 34209613951 5 0)))))) (by decide +kernel)

private def tab518 : GoodTree := GoodTree.join ⟨32747983363,11,[],0⟩ tab519 tab520 (by decide +kernel)

private def tab514 : GoodTree := GoodTree.join ⟨29629738423,6,[],507⟩ tab515 tab518 (by decide +kernel)

private def tab508 : GoodTree := GoodTree.join ⟨27917207539,6,[],365⟩ tab509 tab514 (by decide +kernel)

private def tab494 : GoodTree := GoodTree.join ⟨23622252533,7,[],324929⟩ tab495 tab508 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab524 : GoodTree := GoodTree.mk (.n ⟨34821227689,10,[71313874307071],980315⟩ (branch 34355273761 11 731 (branch 34213888417 5 0 (branch 34213594201 4 0 (leaf 34210653289 4 0) (leaf 34213855231 7 99593022451)) (.n ⟨34243336009,6,[4383147009148],507⟩ .x (branch 34355150881 6 343 (leaf 34276865737 1 26821) .x))) (branch 34820970529 9 0 (branch 34596056857 2 1365 (branch 34509595279 5 1063796687 .x (leaf 34595797237 1 0)) (branch 34603990513 1 0 (leaf 34603986787 1 0) (branch 34668019651 1 2511 .x (leaf 34804775233 4 0)))) .x)) (.n ⟨35684247691,9,[4567583704447],2503⟩ (branch 35062878439 3 0 (branch 34832055169 8 0 (.n ⟨34830024673,5,[1114560789534],0⟩ (leaf 34829881123 3 507) .x) (.n ⟨34874758927,4,[278998071414],0⟩ (leaf 34846277353 4 3652045) (leaf 34960857163 5 0))) (branch 35494617511 1 6381 (.n ⟨35462831731,5,[283702653844],12808538989541⟩ (branch 35206853221 1 0 (leaf 35062940161 1 0) (leaf 35338858417 1 737)) (leaf 35473746421 6 597)) (.n ⟨35672414431,5,[1141517261790],467⟩ .x (.n ⟨35672686591,9,[4566103883647,73057662138367],0⟩ .x (leaf 35682257251 3 0))))) (branch 35684925007 8 0 .x (branch 35689051939 1 0 (.n ⟨35688929377,4,[285511435015],0⟩ (leaf 35688740377 1 76921) .x) (branch 35689201663 9 0 .x (leaf 35699897953 1 0)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab526 : GoodTree := GoodTree.mk (.n ⟨36811432873,5,[1177965851934],0⟩ (branch 35970076069 9 99856070881 (.n ⟨35964877441,13,[4603504312447,294624275996670],7869703662657⟩ (leaf 35962568923 11 26479) (branch 35968897033 9 125223407 .x (tip ⟨35969199619,4,[287753596948],156739⟩))) (branch 36305617891 4 0 (.n ⟨36137205739,7,[289097645910],241⟩ (.n ⟨36070525681,10,[288564205447],3955927⟩ (tip ⟨35970282493,13,[1151049039775],0⟩) (leaf 36087799807 10 1907)) (branch 36305301889 3 1217 (tip ⟨36301255807,6,[290410046455],0⟩) .x)) (branch 36367481089 5 0 (leaf 36366344191 9 0) (branch 36371886337 7 0 (leaf 36371851651 3 507) (branch 36586634513 4 1123 (leaf 36507221999 1 0) .x))))) (branch 37513783381 4 0 (branch 36862711009 10 136669511140983002833 (.n ⟨36858961969,3,[1179486783007],0⟩ (leaf 36854022943 4 43983) .x) (branch 37153079167 10 0 (branch 37103490883 7 0 (leaf 37096785079 2 0) (branch 37145783641 10 174699 (leaf 37107949897 4 0) .x)) (branch 37507039219 3 26841 (.n ⟨37220722687,7,[297765781495,4764252503935],0⟩ .x (tip ⟨37220723059,3,[1191063137887],453⟩)) (branch 37513568209 2 0 (leaf 37508536771 1 176087) .x)))) (branch 38015074303 14 881 (branch 38009502443 6 484863355 (branch 37770402643 3 0 .x (leaf 37970735363 1 0)) (leaf 38010157567 8 1233)) (.n ⟨38385111811,5,[1228323577950],485⟩ (branch 38318737921 2 0 (branch 38305981081 4 0 (leaf 38301158923 1 0) (leaf 38310771703 8 0)) (branch 38363199487 8 867 .x (leaf 38379241459 1 0))) (branch 38385977333 2 0 .x (leaf 38536997221 1 869)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab527 : GoodTree := GoodTree.mk (.n ⟨40237371053,6,[643797936847],3781⟩ (branch 39504304933 3 241 (branch 39191276911 3 5979 (.n ⟨38949994093,4,[1246399810975],0⟩ (leaf 38948566273 6 0) (branch 39121558339 1 0 (leaf 38964925063 8 0) .x)) (branch 39424790113 2 0 (.n ⟨39328929307,1,[314631434455],0⟩ (branch 39258539041 5 0 .x (leaf 39321141703 1 0)) (leaf 39421704367 2 0)) (branch 39429446851 3 0 .x (branch 39429526909 4 60027 (leaf 39429448063 7 891) (leaf 39487274017 2 0))))) (branch 40083943651 4 489923 (branch 39829105811 7 4175 (branch 39638662627 4 0 (tip ⟨39526959757,3,[316215678054],0⟩) .x) (branch 40024931803 4 0 (leaf 39927624547 4 0) (leaf 40032592183 2 0))) (branch 40160547613 2 0 (.n ⟨40101353029,6,[320810824228,1283243296927],6905⟩ .x (tip ⟨40103633407,3,[320829067255],0⟩)) (branch 40161011557 5 0 .x (tip ⟨40237314967,2,[321898519734],0⟩))))) (branch 40478248717 1 0 (.n ⟨40401388297,13,[5171377702014],157037⟩ (.n ⟨40383106171,7,[323064849364],0⟩ (leaf 40242520063 10 0) (leaf 40399994977 2 423003)) .x) (branch 40533356257 8 28919 (branch 40520001601 5 0 (branch 40517633593 5 73965 (tip ⟨40483342579,5,[5181867850108],0⟩) .x) (leaf 40520852131 2 0)) .x))) (by decide +kernel)

private def tab525 : GoodTree := GoodTree.join ⟨38823624643,2,[],0⟩ tab526 tab527 (by decide +kernel)

private def tab523 : GoodTree := GoodTree.join ⟨35953503169,12,[287628025348],2108681575459151⟩ tab524 tab525 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab530 : GoodTree := GoodTree.mk (branch 40802189293 7 0 (.n ⟨40734769057,7,[5214050439294],0⟩ (.n ⟨40701204571,5,[325609636567],3519711⟩ (branch 40553240803 2 0 .x (leaf 40694072131 5 0)) (leaf 40727952739 1 0)) (.n ⟨40802072557,5,[326416580455],235⟩ (branch 40794406969 2 927083 (.n ⟨40794050047,8,[326352400374],0⟩ (leaf 40777394603 1 0) .x) (leaf 40796663521 4 4160113)) .x)) (branch 42003932161 4 849 (branch 41014227361 6 857 (.n ⟨40845064069,11,[20912672803324,334602764853244],845⟩ (.n ⟨40827193111,13,[1306470179551,83614091491327],430932142632686230683903⟩ .x (leaf 40840155991 7 453)) (branch 40847884417 4 0 .x (leaf 41012876701 1 849))) (.n ⟨41413838161,3,[1325242821148],0⟩ (leaf 41411293489 5 60811912669) (.n ⟨41993289049,3,[335946312388],1117⟩ (tip ⟨41675816191,2,[333406529527],0⟩) .x))) (branch 42076254859 7 1139 (branch 42008980099 2 0 .x (.n ⟨42014787319,1,[336118298548],0⟩ .x (leaf 42069585787 3 0))) (branch 42080847481 5 605153 .x (branch 42356144269 5 26461 (leaf 42345369481 3 879) (leaf 42379847149 1 0)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab532 : GoodTree := GoodTree.mk (.n ⟨42884627641,9,[343077021127,21956929352188,87827717408764],25983⟩ (.n ⟨42712693729,5,[1366806199327,5467224797308],0⟩ (branch 42408274081 3 5607 (tip ⟨42407575543,10,[1357042417375],0⟩) (branch 42412477753 10 2261 .x (branch 42689616499 2 0 .x (tip ⟨42702506647,1,[341620053175],0⟩)))) (branch 42767450251 2 25553 (.n ⟨42766470601,6,[5474108236927],634579⟩ (branch 42720529273 6 231 (tip ⟨42713544703,10,[1366833430495],0⟩) .x) .x) (branch 42785011441 4 0 (leaf 42767482393 2 0) .x))) (branch 43097781073 2 0 (branch 42899256931 2 0 (tip ⟨42889781419,4,[1372473005407],733⟩) (branch 42944307215 2 0 (leaf 42914947171 4 0) (branch 42944389115 4 763 .x (leaf 43024516309 2 0)))) (branch 43595565463 5 449 (branch 43363130591 4 1003 (leaf 43103207131 2 0) (tip ⟨43372978291,3,[1387935305310],0⟩)) (branch 43765207999 1 235 (leaf 43653473791 2 0) (.n ⟨43911036313,3,[1405153162014],0⟩ .x (leaf 43978472353 1 0)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab533 : GoodTree := GoodTree.mk (branch 44702976649 5 763647 (branch 44371901923 6 577 (branch 44098969021 6 0 (branch 44006553589 4 3753957 (leaf 44001013813 4 0) (leaf 44006631763 6 0)) .x) (branch 44611665853 2 0 (branch 44400561181 1 0 .x (leaf 44545843201 4 5759)) .x)) (branch 45030047683 4 0 (branch 44888412013 1 0 (branch 44805187741 2 0 (leaf 44716763647 6 0) (tip ⟨44810647681,5,[1433940725790],0⟩)) (branch 44998430147 1 0 (leaf 44957450173 2 0) (branch 45029959111 4 975 (leaf 45006979061 2 0) .x))) (branch 45570573667 4 0 (branch 45203826691 9 587597 (leaf 45200390803 1 0) (tip ⟨45214529713,5,[1446864950815],0⟩)) .x))) (by decide +kernel)

private def tab531 : GoodTree := GoodTree.join ⟨43984009291,3,[1407488297311],229⟩ tab532 tab533 (by decide +kernel)

private def tab529 : GoodTree := GoodTree.join ⟨42405019651,18,[21711370061308,347381920980991,22232442942783487],1227⟩ tab530 tab531 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab535 : GoodTree := GoodTree.mk (branch 46170533749 12 448349159 (.n ⟨45796216831,14,[366369734644,5861915754367,23447663017468],0⟩ (.n ⟨45750463621,4,[366003708964],0⟩ (tip ⟨45745097123,2,[731921553964],0⟩) (branch 45768155213 6 869 .x (leaf 45793429501 2 0))) (branch 45848178571 5 22070643 (leaf 45801807871 16 5342642891) (leaf 46014479869 6 229))) (branch 48097369261 2 0 (.n ⟨46875541493,7,[12000138622207],618111⟩ (.n ⟨46802840191,6,[1497690886111],0⟩ (.n ⟨46380248353,3,[1484167947295],0⟩ (leaf 46376642555 2 0) (leaf 46383871363 1 0)) (leaf 46875171299 3 0)) (.n ⟨47935166179,4,[383481329430],0⟩ (branch 47235988087 6 0 (leaf 47235629111 5 4195) (branch 47687810749 4 0 .x (leaf 47894088721 3 0))) (.n ⟨47956830847,7,[383654646775],0⟩ (leaf 47947395583 3 0) (leaf 47957540737 3 0)))) (branch 48312614869 6 1395 (leaf 48312522763 3 0) .x))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab537 : GoodTree := GoodTree.mk (branch 49459232701 7 7261 (branch 48476088637 4 0 (branch 48335158909 7 15876439 (branch 48335064223 5 3882833 .x (leaf 48335067061 4 0)) (branch 48335159293 10 224507 .x (leaf 48449533633 2 0))) (branch 48874815487 7 982991869 (branch 48779643433 2 0 (leaf 48484135807 4 453) (leaf 48780021859 2 0)) (branch 49430121217 4 0 (leaf 49063846271 1 0) (leaf 49436164093 9 0)))) (branch 52186652929 3 1259 (branch 49914321941 6 0 (.n ⟨49909070453,7,[798545127244,12776722035964],0⟩ (leaf 49902931859 3 0) .x) (branch 50012585983 10 0 (branch 50012499317 4 483 (leaf 50008591207 9 0) .x) (branch 50012782523 3 0 .x (leaf 52181332303 1 0)))) (branch 52597470253 4 0 (tip ⟨52533387871,4,[1681068411871],0⟩) (branch 52597519927 2 5371 .x (branch 52597620223 9 1015 (tip ⟨52597587961,15,[107719860144124],332652200385⟩) .x))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab538 : GoodTree := GoodTree.mk (branch 54319414129 10 0 (branch 53542855339 4 0 (branch 53108178943 8 0 (branch 53095502287 6 373 (branch 52705221643 1 0 .x (leaf 52774505449 1 0)) (.n ⟨53100695209,3,[1699222246687],539515⟩ .x (tip ⟨53104842739,5,[1699354967647],2007⟩))) (.n ⟨53216703361,4,[1702934507548],489⟩ (leaf 53207583091 7 2245) (leaf 53515648033 3 0))) (branch 53888417719 7 483 (.n ⟨53628369121,2,[429026952967],0⟩ (branch 53545338367 6 857 .x (tip ⟨53555725081,6,[428445800644],0⟩)) (branch 53690774593 4 0 .x (branch 53869690711 1 0 .x (leaf 53887992191 4 3697511)))) (leaf 53903790973 1 0))) (branch 54850926877 10 879 (leaf 54799001527 16 92899) (.n ⟨54856817773,3,[1755418168735],0⟩ (branch 54851467261 3 3425 .x (leaf 54855795487 1 1913)) (tip ⟨54862387933,4,[1755596413855],0⟩)))) (by decide +kernel)

private def tab536 : GoodTree := GoodTree.join ⟨52611215689,3,[1683558902044],0⟩ tab537 tab538 (by decide +kernel)

private def tab534 : GoodTree := GoodTree.join ⟨48329074021,5,[6186121474684],0⟩ tab535 tab536 (by decide +kernel)

private def tab528 : GoodTree := GoodTree.join ⟨45721748171,4,[],0⟩ tab529 tab534 (by decide +kernel)

private def tab522 : GoodTree := GoodTree.join ⟨40546123211,5,[],237⟩ tab523 tab528 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab542 : GoodTree := GoodTree.mk (branch 55293074593 6 0 (branch 55063082551 5 891 (branch 54996277387 6 1495 (leaf 54880412617 5 0) (branch 55061494753 14 1253 .x (leaf 55062923161 2 0))) (branch 55286443543 19 490651885 (.n ⟨55230172873,7,[28277848510974],0⟩ .x (leaf 55256040139 2 1477)) (branch 55290480673 7 786403 (leaf 55287578623 9 0) .x))) (branch 55297597951 13 2342682235 (tip ⟨55297281121,11,[28312207933948],406179212931859189746284535⟩) (branch 55517027291 4 0 (.n ⟨55379492863,16,[7258700888539135],483⟩ (.n ⟨55358105311,3,[1771459369950],0⟩ .x (leaf 55364650879 4 0)) (branch 55397929717 3 0 (leaf 55388221837 3 0) (tip ⟨55398367219,5,[1772747751007],779997⟩))) (branch 55698083713 1 0 (leaf 55573151381 3 0) (leaf 55777257127 5 3929815))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab543 : GoodTree := GoodTree.mk (branch 57696010895 1 0 (branch 56450505577 1 0 (.n ⟨55964157953,3,[895426527247],0⟩ (branch 55823925313 6 0 (branch 55790801281 3 0 .x (leaf 55800579721 3 64893)) (.n ⟨55957446413,4,[895319142604],0⟩ (leaf 55834148863 6 973) (leaf 55957712071 3 0))) (branch 56007491573 7 62144853 (branch 55964436943 3 0 .x (branch 55987679617 1 881 (leaf 55987662169 2 0) .x)) (.n ⟨56092737173,9,[897483794767],837⟩ (branch 56058581401 2 0 .x (leaf 56086122769 3 0)) (branch 56216342569 4 0 (leaf 56095840757 5 355) (leaf 56220296383 1 0))))) (branch 57366139339 5 467 (branch 56986131883 7 179701 (branch 56651063023 3 1641 (branch 56609803801 1 0 .x (tip ⟨56619788437,6,[452958307494],0⟩)) (branch 56870897569 5 497662943 .x (leaf 56981413327 1 0))) (branch 57196148371 3 5292609 (leaf 56991765097 7 0) .x)) (branch 57407436193 7 178539 (leaf 57393223943 3 0) (.n ⟨57637863391,10,[1844411628508,7377646514047,118042344224767],5203⟩ (leaf 57433414663 3 0) .x)))) (branch 57819363793 3 731 (.n ⟨57703087753,12,[1846498808095],0⟩ .x (branch 57812416027 4 0 (leaf 57808401571 4 1777) .x)) (branch 57970238383 6 0 (branch 57955522129 4 0 (tip ⟨57887610889,9,[7409614193791],5587707⟩) (leaf 57958621561 3 3336389)) (branch 57994307071 8 365 (.n ⟨57994287091,3,[1855817186908],0⟩ (tip ⟨57972480067,1,[463779840535],0⟩) .x) (branch 58465042561 4 371 (branch 58429633279 3 0 .x (leaf 58443826627 3 0)) .x))))) (by decide +kernel)

private def tab541 : GoodTree := GoodTree.join ⟨55790786563,2,[],0⟩ tab542 tab543 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab545 : GoodTree := GoodTree.mk (branch 64981840603 7 453 (branch 59319574753 4 0 (branch 58975386721 4 227939 (.n ⟨58780740913,5,[1880983709214],0⟩ (leaf 58722068227 4 0) (leaf 58795393003 1 0)) (.n ⟨59258353621,5,[7585069263487],497104323⟩ (.n ⟨58983446899,7,[30199524812287],259671⟩ (leaf 58982811787 4 0) (branch 58997079523 2 0 .x (leaf 59166117197 4 25447))) (branch 59267018521 4 0 .x (leaf 59280404851 2 349)))) (branch 62961246823 4 2647 (branch 59758249021 13 1042468197949817 (branch 59657809087 2 6109 (leaf 59657801857 7 1048036165) .x) (leaf 59863495201 2 77565)) (.n ⟨64845089131,5,[8300171408767],0⟩ (leaf 64166782957 3 0) (leaf 64953253507 9 1552993509)))) (branch 65464179817 9 733899 (branch 65459987497 8 0 (branch 65456193697 5 237 (branch 64986537667 2 0 (tip ⟨64982227927,10,[8317725174655],28903⟩) (branch 65126665573 1 0 .x (leaf 65359324993 1 0))) (leaf 65459872033 2 0)) .x) (branch 65985188959 1 0 (branch 65655437311 14 24756939 (branch 65504017219 4 0 (.n ⟨65497733923,4,[2095927485534],0⟩ (leaf 65488065283 1 0) .x) (branch 65504018329 5 1304472609095 .x (leaf 65652776947 2 0))) (branch 65660410663 2 0 .x (branch 65667235835 2 0 (tip ⟨65667235819,5,[2101351546207,8405406184830],0⟩) (branch 65785554943 6 0 .x (tip ⟨65976882397,1,[527815059175],0⟩))))) (branch 66263710081 4 0 (branch 66051769471 2 0 (tip ⟨66026856991,6,[8451437694844],0⟩) .x) (leaf 66537591961 1 0))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab546 : GoodTree := GoodTree.mk (branch 68182084489 9 5531070847239289 (branch 66571993057 3 0 (branch 66546186403 5 62973 (leaf 66545588299 4 0) (branch 66570754051 5 0 (branch 66554564641 3 973 .x (leaf 66555084961 1 0)) (tip ⟨66571722487,9,[136338887653375],605123⟩))) (branch 67813523227 4 455 (.n ⟨66646175119,2,[533169400951],0⟩ (leaf 66645459457 2 0) (branch 67718139289 3 637 (leaf 67714246657 2 0) .x)) (.n ⟨68149969351,7,[2180799019231],0⟩ (leaf 67893374881 9 751) (leaf 68175238633 3 0)))) (.n ⟨68427972121,22,[2189695107871,140140486903807,574015434357997567],24661073824891463⟩ (branch 68419096441 1 0 (branch 68373152041 5 0 (tip ⟨68244515197,10,[545956121574,139764767123454],24819⟩) (leaf 68417655373 2 0)) (branch 68419521697 2 0 .x (leaf 68426269231 2 255))) (branch 68706353251 8 3877851 (leaf 68484056731 1 497) .x))) (by decide +kernel)

private def tab544 : GoodTree := GoodTree.join ⟨66538630153,12,[2129236164895],0⟩ tab545 tab546 (by decide +kernel)

private def tab540 : GoodTree := GoodTree.join ⟨58537803673,9,[1873209717534],0⟩ tab541 tab544 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab548 : GoodTree := GoodTree.mk (branch 69363976009 9 14664356763917201277 (.n ⟨68718821377,9,[140736146180094],0⟩ .x (branch 68757126391 13 0 (branch 68718952447 13 110659 .x (leaf 68745383405 2 0)) (branch 69192109387 4 1871 (branch 69038108045 2 0 (branch 68912310259 4 2269 (leaf 68799877603 1 0) .x) (.n ⟨69115828129,5,[552926625028,8846826000511],0⟩ (leaf 69098405539 1 0) .x)) (branch 69204866593 3 0 .x (leaf 69207973033 4 0))))) (branch 71344826719 6 0 (.n ⟨70805312161,4,[566442497287],0⟩ (.n ⟨69923588737,3,[559388709894],0⟩ (branch 69659772961 10 54903230025 .x (branch 69659914399 6 1252024941 .x (tip ⟨69692278687,5,[557538229495],331⟩))) (branch 70472409361 6 797039 (leaf 70259995843 6 41921) .x)) (.n ⟨70989234919,6,[9086622069628],0⟩ (branch 70947528661 3 176233 .x (leaf 70972165447 6 0)) .x)) (.n ⟨71893979041,11,[147238869075967],4561353855⟩ (branch 71376581623 10 667983 (branch 71369417857 9 130196915145 (branch 71363515261 1 453 .x (tip ⟨71368835737,1,[570950685894],0⟩)) .x) (branch 71473864657 2 81127 .x (branch 71474143231 9 241 .x (leaf 71696980261 5 2509)))) .x))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab550 : GoodTree := GoodTree.mk (branch 72177680257 3 0 (.n ⟨71940133981,6,[2302084287390],0⟩ (.n ⟨71929286953,16,[36827794919934,9427915499503614],0⟩ (branch 71907006337 10 399578434589784043 (tip ⟨71906582023,5,[2301010624735],0⟩) .x) (leaf 71929720579 5 714701)) (.n ⟨72162383869,17,[9458467978477567],241⟩ (branch 71965505587 2 0 (leaf 71940564991 11 5325006793) (branch 72043849531 2 47857 (leaf 72027315559 3 0) (.n ⟨72044305111,2,[576354440887],0⟩ .x (leaf 72119836783 1 0)))) (leaf 72167795041 2 1395))) (.n ⟨72598478851,10,[580787830804],3134012676980973⟩ (.n ⟨72594870841,4,[580758966727],0⟩ (branch 72274411453 6 0 (leaf 72270206689 4 0) (leaf 72274411477 7 0)) .x) (branch 74296934689 1 331 (branch 74189041189 14 365 (branch 72610079491 1 0 (leaf 72601809409 2 601) (.n ⟨73011912217,4,[584095297735],0⟩ (tip ⟨72610534531,2,[580884276244],0⟩) .x)) (leaf 74216112127 7 0)) (branch 74402667649 4 56358389745 (.n ⟨74305591681,5,[2377778933788],66308329⟩ (leaf 74300530093 2 0) .x) (branch 75013500649 3 879 (.n ⟨75013375081,2,[600107000644],0⟩ (leaf 74441445373 9 0) .x) (leaf 75013863847 1 5593)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab552 : GoodTree := GoodTree.mk (.n ⟨76033761683,5,[1216540186927],0⟩ (.n ⟨75027562333,12,[614625790631934],3676434669⟩ (leaf 75027131989 1 0) (branch 76033369603 3 383 (.n ⟨75427944581,2,[1206847113294],0⟩ .x (branch 76018859873 1 0 .x (leaf 76029550417 1 767))) .x)) (branch 77776501183 1 0 (branch 76758480643 7 13560005365 (branch 76034342809 2 0 .x (leaf 76621394761 1 0)) (branch 77173432291 1 0 (leaf 76760962051 3 0) (branch 77753114581 2 3581 (leaf 77651247043 1 0) .x))) (branch 78382534039 6 7155 (branch 78242557051 4 0 (leaf 77776516063 1 0) (leaf 78242656951 2 0)) (branch 78499975849 1 999 (branch 78493729921 1 438869 .x (tip ⟨78493730419,2,[627949843350],0⟩)) (leaf 78638986507 4 0))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab553 : GoodTree := GoodTree.mk (branch 80952016531 2 76357 (branch 80202706057 6 11721683 (branch 79449080059 4 969 (.n ⟨79024206649,7,[632193653190],2429⟩ (leaf 78858885211 2 0) .x) (branch 79856065117 4 0 (branch 79658211611 4 231 .x (leaf 79678923787 3 0)) (leaf 80049862201 2 0))) (branch 80792928577 3 0 (.n ⟨80767090561,3,[2584546897950],25447⟩ (.n ⟨80766212341,9,[10338075179647],1445920900072403⟩ (tip ⟨80489119733,6,[1287825915724],0⟩) (tip ⟨80766936637,2,[646135493095],0⟩)) .x) (branch 80846784001 5 214503825437009 (branch 80841398401 3 0 (leaf 80833443997 2 0) .x) .x))) (branch 81050051617 5 193919 (branch 80966685031 3 0 (branch 80956651777 3 41839 .x (leaf 80966204971 2 5723)) (branch 80966844397 4 627 .x (leaf 81039848611 2 0))) (branch 81465286921 7 11870675 (branch 81101623031 3 0 (branch 81050571073 1 0 .x (leaf 81059484097 2 0)) (leaf 81402429763 3 0)) (.n ⟨81586064569,1,[652688516550],0⟩ (leaf 81465325633 1 0) (tip ⟨81594105727,9,[652752845814],112479⟩))))) (by decide +kernel)

private def tab551 : GoodTree := GoodTree.join ⟨78844750723,9,[],0⟩ tab552 tab553 (by decide +kernel)

private def tab549 : GoodTree := GoodTree.join ⟨75026446723,6,[],373⟩ tab550 tab551 (by decide +kernel)

private def tab547 : GoodTree := GoodTree.join ⟨71906579881,8,[],437797105⟩ tab548 tab549 (by decide +kernel)

private def tab539 : GoodTree := GoodTree.join ⟨68710170691,12,[],29121⟩ tab540 tab547 (by decide +kernel)

private def tab521 : GoodTree := GoodTree.join ⟨54865258951,3,[],0⟩ tab522 tab539 (by decide +kernel)

private def tab493 : GoodTree := GoodTree.join ⟨34209777163,5,[],0⟩ tab494 tab521 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab559 : GoodTree := GoodTree.mk (branch 85389735841 8 12842226218109 (branch 84162871543 10 803338845 (branch 82030500121 3 1405 (branch 81633935521 6 0 .x (branch 81704808155 3 0 (leaf 81695067673 4 2919) (leaf 81704885593 5 0))) (branch 83479534573 4 0 (branch 83353132777 4 341 (branch 83329958599 2 0 .x (leaf 83330595721 2 271465)) .x) (branch 84029574511 3 1605 (branch 83923058341 1 0 .x (leaf 84007824259 2 743)) (tip ⟨84162257761,3,[673298062084],0⟩)))) (branch 84824934097 7 0 (branch 84288088699 3 57887567 (branch 84271790209 4 715 (leaf 84271313023 6 0) .x) (tip ⟨84628785601,2,[677030284804],0⟩)) (branch 85217731355 6 0 (leaf 84846858259 1 0) .x))) (.n ⟨85899272191,24,[10995106840447,43980427361791,720575321895600127],864388741392611⟩ (branch 85534312693 4 0 (branch 85499250961 3 770033 (branch 85420071643 3 0 .x (leaf 85426441747 1 449)) (leaf 85533087379 4 62243949)) (branch 85781736679 17 8775413162221 (leaf 85771425793 2 0) (branch 85894475809 3 241 (leaf 85888786441 1 633) (leaf 85898670079 5 269288980845)))) (.n ⟨87259376887,6,[11169200241534],0⟩ (branch 86715361213 2 0 (.n ⟨85899280351,7,[687194242804],7913707⟩ .x (leaf 86049028291 1 0)) (leaf 87250042723 3 0)) (branch 87306916351 3 0 (leaf 87259486009 3 46571) .x)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab560 : GoodTree := GoodTree.mk (.n ⟨89793230977,17,[2942344592654335],5463⟩ (branch 88013275093 3 0 (.n ⟨87832229011,4,[2810631328351],0⟩ (branch 87530415871 4 22043215 (leaf 87509559169 2 0) .x) (branch 87967834069 8 0 (tip ⟨87832249909,2,[702657999270],0⟩) (leaf 88001933473 7 2409))) (branch 89359231841 2 28537 (branch 88801803577 7 0 (branch 88734859651 2 0 (branch 88734822403 4 0 (tip ⟨88198479871,7,[45157621693948],495⟩) .x) (leaf 88749479809 1 0)) .x) (branch 89432861269 2 0 (.n ⟨89421485827,1,[715371886615],0⟩ (leaf 89363906743 1 0) .x) (branch 89578583567 2 891 .x (leaf 89776823947 1 3171))))) (.n ⟨91501625699,5,[5856104044735],0⟩ (branch 90861079093 3 0 (.n ⟨90429125113,3,[2893732003614],0⟩ (branch 89914900279 2 0 .x (branch 90059408021 8 255 .x (branch 90358984801 1 0 .x (leaf 90372924049 1 685393)))) (leaf 90786939457 2 0)) (branch 91117837543 6 0 (branch 91012580821 3 0 (leaf 90998828281 2 0) (leaf 91012580863 6 0)) (branch 91229500591 2 0 (leaf 91215054709 5 57610256757) (branch 91490106661 1 42097 (leaf 91231727641 1 26343) .x)))) (branch 91619546497 6 0 (branch 91536118421 5 0 (leaf 91501887487 5 79483) (branch 91586842621 3 467 .x (branch 91608668191 6 0 (leaf 91608668149 2 507) (leaf 91609184257 1 0)))) .x))) (by decide +kernel)

private def tab558 : GoodTree := GoodTree.join ⟨87509559139,4,[700076473111,2800305892447],0⟩ tab559 tab560 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab562 : GoodTree := GoodTree.mk (.n ⟨92324838049,10,[2954394817564],42630531848560059985⟩ (.n ⟨91887511297,8,[735100090374],0⟩ (leaf 91638490889 1 0) (branch 92313397303 11 0 (branch 91950072121 3 0 (leaf 91933376641 1 453) .x) (tip ⟨92324315263,12,[2954378088414,756320790634495],4461⟩))) (tip ⟨92341532629,7,[47278864706047],13926157383⟩)) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab563 : GoodTree := GoodTree.mk (branch 94477475873 2 0 (branch 92978528413 3 0 (branch 92341796863 16 0 .x (branch 92976911809 2 583 (leaf 92767729543 1 0) .x)) (branch 93751082881 3 1139 (.n ⟨93119887711,8,[11919345627007],0⟩ (tip ⟨93119887669,11,[11919345621628],3455435485⟩) (branch 93750366347 2 2881 (branch 93750342587 3 322159 (leaf 93733900291 1 0) .x) (leaf 93750898477 3 0))) (leaf 94471798817 4 1271))) (branch 97101095293 7 0 (branch 95852856193 3 0 (.n ⟨94600255343,3,[1513604085484],0⟩ (branch 94477656053 4 3265 .x (tip ⟨94489008127,16,[193513488644094],0⟩)) (leaf 95338953511 4 0)) (branch 96652617661 1 0 (branch 96194738443 2 0 (branch 95913661693 9 0 (leaf 95903021131 3 2387) (leaf 95915081347 2 0)) (branch 96640587811 2 764765 (leaf 96624953377 2 497) (leaf 96652614847 1 0))) (branch 96807576451 2 255 (tip ⟨96669555127,6,[773356441014],0⟩) (branch 96901274179 1 0 (leaf 96899572187 1 0) (leaf 96985956523 1 0))))) (branch 99226121971 4 0 (.n ⟨97731865729,10,[781854925830],0⟩ (.n ⟨97570668511,8,[780565348087],32593⟩ .x (leaf 97571326273 1 0)) (.n ⟨98860162381,8,[790881299044],0⟩ (branch 98142799733 8 640761421531 .x (leaf 98859881647 7 0)) (leaf 98872043173 3 0))) (.n ⟨99817429069,6,[12776630920828],0⟩ (tip ⟨99805383421,3,[798443067364],0⟩) (branch 100025046721 2 0 (leaf 100007443547 2 1735) (leaf 105054350911 1 0)))))) (by decide +kernel)

private def tab561 : GoodTree := GoodTree.join ⟨92341796821,12,[47278999972350],0⟩ tab562 tab563 (by decide +kernel)

private def tab557 : GoodTree := GoodTree.join ⟨91620196363,6,[],292325⟩ tab558 tab561 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab567 : GoodTree := GoodTree.mk (branch 108431407939 4 331 (.n ⟨106269388417,2,[850155107335],0⟩ (branch 106254022891 7 57705 (.n ⟨105357244513,3,[3371431824414],0⟩ .x (.n ⟨106196106427,6,[13593101622654],140373⟩ (leaf 105565159363 2 0) (leaf 106201339771 2 0))) (leaf 106261973023 3 179417)) (branch 107090558089 5 42333 (branch 106421540803 5 0 .x (tip ⟨106433845843,8,[54494129071614],869⟩)) (branch 108114036361 1 0 (branch 107226082093 2 0 (leaf 107111450161 6 24943) (leaf 107809488343 3 0)) (leaf 108413890051 9 16650141837082682741)))) (.n ⟨109713784321,3,[877710274567],0⟩ (branch 109584728887 2 0 (branch 108913497673 4 0 .x (leaf 108913553191 7 162032707443)) (.n ⟨109711538653,10,[56172307790335],96639⟩ (branch 109709656057 2 0 (leaf 109656339943 1 0) .x) .x)) (.n ⟨109726323631,4,[877810589047],0⟩ (branch 109725089791 11 14203601 (leaf 109725085663 9 0) .x) (branch 110580750403 6 0 (branch 110122382401 1 8153 .x (leaf 110125846219 4 0)) .x)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab568 : GoodTree := GoodTree.mk (branch 111309009667 2 467 (branch 110745457153 7 237 (.n ⟨110594672641,8,[56624472392191],0⟩ .x (branch 110729938687 2 0 (leaf 110715999421 3 481378799) .x)) (.n ⟨110758114297,5,[14177038630015],0⟩ .x (branch 111054389237 4 1477 (.n ⟨110795859421,4,[3545467501471],0⟩ .x (leaf 111034260913 1 0)) (leaf 111295266319 2 0)))) (.n ⟨113225969569,5,[905807756551],0⟩ (branch 111996957823 2 0 (.n ⟨111395142889,8,[891161143111],0⟩ (leaf 111329401801 3 0) (.n ⟨111668296063,10,[3573385474014],329⟩ (leaf 111601187713 2 0) (.n ⟨111668936671,10,[3573405973470],52218450941⟩ .x (leaf 111928872673 5 192467)))) (branch 112192315393 1 0 (leaf 112183361923 2 0) (branch 112853125183 1 0 (branch 112205162663 2 0 .x (leaf 112791939289 2 0)) (branch 113073354673 1 0 .x (tip ⟨113219689507,8,[905757516054],3634885⟩))))) (branch 113241542941 8 58207 (leaf 113240224843 3 0) (branch 113949646969 2 0 (branch 113262952447 9 383 .x (leaf 113867046953 1 0)) (branch 114366085501 4 3545 (leaf 113952420481 1 0) .x))))) (by decide +kernel)

private def tab566 : GoodTree := GoodTree.join ⟨110594534329,7,[14156100394111],0⟩ tab567 tab568 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab570 : GoodTree := GoodTree.mk (branch 116016637537 2 1123 (.n ⟨115639057609,12,[14801799373950],10273729⟩ (branch 115391741137 1 0 (branch 114916281937 1 0 (branch 114368877589 1 603 .x (leaf 114499066489 3 343)) (.n ⟨115271802901,1,[922174423207],0⟩ (tip ⟨115260995491,1,[922087963927],0⟩) (leaf 115287823393 2 0))) (branch 115405366565 3 0 .x (branch 115624776913 1 0 .x (leaf 115636996537 3 1027159)))) (branch 115725565849 2 61407 (leaf 115725563809 2 0) (branch 115948617661 2 795591 (leaf 115917241459 2 0) (leaf 115988574169 3 0)))) (branch 120428642773 9 0 (branch 118582775407 4 188625 (branch 116829946369 1 419803 (branch 116152134673 5 0 .x (tip ⟨116547968707,1,[932383749655],0⟩)) (branch 118471759711 1 0 (branch 117679780843 2 0 .x (tip ⟨118339084057,3,[946712672455],0⟩)) (leaf 118533423103 7 0))) (.n ⟨118638694939,14,[3887552755761148],52002211293⟩ (leaf 118637998153 3 3545) (leaf 119726990359 1 0))) (branch 129111796021 3 4179787 (.n ⟨125922493519,4,[4029519792604],0⟩ .x (leaf 129110870467 2 0)) (branch 129690735157 7 0 .x (leaf 129973075207 1 7663))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab571 : GoodTree := GoodTree.mk (.n ⟨131321834899,5,[1050574679188,16809194867070],1487⟩ (branch 130996502467 4 0 (branch 130928619649 10 33014001 .x (branch 130991277601 8 357713 (tip ⟨130980487171,6,[4191375589470],0⟩) (branch 130996127683 3 0 .x (tip ⟨130996485247,6,[1047971881975,16767550111614],0⟩)))) (branch 131305303417 5 0 (branch 131007785773 3 0 .x (leaf 131305291783 1 0)) (leaf 131311060129 3 0))) (.n ⟨133093126273,3,[4258980040734],0⟩ (.n ⟨132365028529,2,[1058920228231],0⟩ (leaf 132103798753 3 1003) (.n ⟨133093007521,2,[1064744060164],0⟩ (branch 133069136923 3 0 .x (leaf 133092508033 2 0)) .x)) (.n ⟨133119066211,8,[4259810118751],598653⟩ (.n ⟨133109002339,3,[1064872018711],0⟩ (leaf 133093392739 3 3581) (leaf 133109380489 1 0)) (branch 133126439011 2 0 (leaf 133125445891 2 0) .x)))) (by decide +kernel)

private def tab569 : GoodTree := GoodTree.join ⟨130912137667,1,[],74823⟩ tab570 tab571 (by decide +kernel)

private def tab565 : GoodTree := GoodTree.join ⟨114368724199,17,[],1816765054139296892245⟩ tab566 tab569 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab573 : GoodTree := GoodTree.mk (.n ⟨136837931851,2,[1094703454807],0⟩ (.n ⟨136364134561,14,[279273747580924],585305⟩ (branch 134582188417 4 0 (branch 133143207937 3 0 (branch 133126692991 2 0 .x (leaf 133127479327 1 849)) (leaf 133143444991 8 0)) (.n ⟨136347525247,3,[1090780201975],0⟩ (branch 135431091841 4 11253085924041 .x (leaf 135641890807 10 1123)) (leaf 136348565503 12 383))) (.n ⟨136489030393,8,[4367648972575],58053⟩ (leaf 136477384069 3 205295) (.n ⟨136704592513,6,[4374546960415],0⟩ (leaf 136506378859 2 0) (.n ⟨136783266847,6,[1094266134775],589⟩ .x (leaf 136835963311 1 0))))) (.n ⟨137421389857,8,[1099371118854],0⟩ (.n ⟨136855159897,2,[1094841279175],0⟩ (.n ⟨136854868459,6,[17517423162750],0⟩ (branch 136839230977 2 0 .x (leaf 136852407949 1 0)) (leaf 136854901021 2 0)) (branch 137420996737 3 25435 (branch 137136963517 1 6629 (leaf 137066160061 1 0) (leaf 137323933441 7 3884011)) .x)) (leaf 137421905953 10 0))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab574 : GoodTree := GoodTree.mk (.n ⟨137437872127,22,[4503564193857534],29393⟩ (tip ⟨137437511683,6,[4398000373855],0⟩) (branch 139319530921 2 0 (branch 138384240409 7 26349 (branch 138358901497 4 3633475 (leaf 137490774973 1 0) (leaf 138370229563 3 0)) (branch 138416208451 8 36642927450076180329 (branch 138411763201 9 5820023 .x (branch 138415169731 1 0 .x (leaf 138416195011 2 0))) (.n ⟨138597007489,9,[17740416958590],27855⟩ .x (leaf 139294572163 4 241)))) (branch 142664616769 5 3948799 (branch 139927002961 3 0 (branch 139926961513 2 0 (.n ⟨139384542301,3,[4460305353628],0⟩ .x (leaf 139501225891 1 2261)) .x) (.n ⟨141355435129,2,[1130843481031],0⟩ (branch 140835476263 3 1363 (leaf 140539333729 1 0) (branch 140945114383 1 0 .x (leaf 141338829403 1 0))) (leaf 141944428441 3 0))) (branch 142690746241 4 8145 (leaf 142690474207 1 0) (.n ⟨142756534369,9,[18272836399228],733⟩ (leaf 142737603403 1 0) (leaf 142757050147 3 260821)))))) (by decide +kernel)

private def tab572 : GoodTree := GoodTree.join ⟨137422045183,14,[4397505445854],256887⟩ tab573 tab574 (by decide +kernel)

private def tab564 : GoodTree := GoodTree.join ⟨133126447171,4,[],24825⟩ tab565 tab572 (by decide +kernel)

private def tab556 : GoodTree := GoodTree.join ⟨105228963529,14,[3367326832927,215508917307388],12501341⟩ tab557 tab564 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab578 : GoodTree := GoodTree.mk (.n ⟨143880992701,9,[73667068262908],2509⟩ (branch 143813196193 5 0 (.n ⟨142757329801,9,[1142058638407],8010727⟩ .x (leaf 142807670617 3 0)) (branch 143863703551 6 12177493 (.n ⟨143814295423,11,[1178126708105215],0⟩ .x (branch 143858299483 4 235 .x (leaf 143862743107 1 0))) (.n ⟨143876078113,11,[1178632831901695],5982825⟩ .x (branch 143876411401 9 1097 .x (leaf 143880272383 6 0))))) (leaf 143881404349 9 743)) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab580 : GoodTree := GoodTree.mk (.n ⟨145486678177,7,[1163893425415],1015⟩ (branch 145203549571 3 627 (.n ⟨145163437849,5,[4645230011167],4211⟩ (branch 144070247611 1 1040739 (branch 144054626791 3 323 (leaf 144054500047 2 1871) .x) (branch 144354225007 4 0 (branch 144087561649 1 0 .x (leaf 144324767611 4 0)) (leaf 144530678269 1 2001))) (branch 145188880609 7 4174824127215270219 .x (leaf 145196957701 6 8994341119))) (branch 145470054913 5 0 (leaf 145220020489 1 631) .x)) (branch 145490904697 9 597 .x (branch 147424753561 4 0 (.n ⟨147307814737,5,[18855400286334],0⟩ (branch 146099292383 2 0 .x (leaf 146154531083 1 0)) .x) (branch 147443083861 9 3949041 .x (leaf 147450633601 1 3334345))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab581 : GoodTree := GoodTree.mk (branch 152068395673 7 0 (branch 150034791043 6 0 (.n ⟨148585367449,3,[1188682939590],0⟩ (leaf 148585363123 3 0) (leaf 148611405643 6 0)) (branch 152039909509 4 331 (branch 150696501121 2 0 (leaf 150055133653 4 0) (leaf 151882653331 3 0)) (branch 152056716449 4 0 (tip ⟨152040104071,1,[1216320832567],0⟩) .x))) (branch 155859646549 1 3149 (branch 153539678497 2 0 (branch 153451504321 2 27211 (branch 152235280307 3 0 .x (branch 152344216513 3 0 .x (leaf 153205293259 2 0))) .x) (branch 155553000223 3 5741 (branch 155301308737 6 60485 (leaf 155274056923 1 0) .x) (.n ⟨155558912203,4,[4977885190494],0⟩ .x (tip ⟨155578497241,3,[1244627977927,4978511911708],0⟩)))) (branch 156765857719 5 2103475789 (.n ⟨156484806001,1,[1251878448007],0⟩ (branch 156457290463 1 0 .x (tip ⟨156457366561,1,[1251658932487],0⟩)) (leaf 156485312689 3 857)) (.n ⟨156766306231,5,[1254130449844],497⟩ .x (tip ⟨157032110611,2,[1256256884887],0⟩))))) (by decide +kernel)

private def tab579 : GoodTree := GoodTree.join ⟨148405256191,10,[303933964679167],696751786152151873⟩ tab580 tab581 (by decide +kernel)

private def tab577 : GoodTree := GoodTree.join ⟨143931011131,3,[],45649⟩ tab578 tab579 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab584 : GoodTree := GoodTree.mk (branch 161533348987 10 5249429205 (branch 159357979609 5 7848527 (branch 158928443809 3 0 (branch 158048262571 3 7359063 (.n ⟨158029266067,2,[1264234128535],0⟩ .x (tip ⟨158029270969,1,[1264234167750],0⟩)) (branch 158048413297 6 3273337 .x (leaf 158089029997 3 2387))) (tip ⟨159316421101,1,[1274531368807],0⟩)) (branch 160978653341 3 0 (leaf 160948540189 3 15974641) (.n ⟨161360246881,7,[20654111600764],492891467⟩ .x (branch 161360248201 1 0 .x (tip ⟨161513014321,2,[1292104114567],0⟩))))) (branch 162930418459 5 647078425721 (branch 161907801337 2 0 (leaf 161615323057 6 63622392059) (branch 162204479257 6 845 (.n ⟨162099948643,3,[5187198356574],0⟩ (leaf 161932409923 1 0) .x) (leaf 162910840201 5 0))) (.n ⟨166706471641,5,[21338428370047],0⟩ (branch 163408798115 5 2120251897 (.n ⟨163098622313,2,[2609577957007],0⟩ .x (branch 163188211453 11 341 .x (tip ⟨163188367417,3,[1305506939335],0⟩))) (branch 165645610423 1 0 .x (branch 166660875847 1 0 .x (leaf 166705947547 1 577)))) (.n ⟨167963568859,8,[1343708550870],0⟩ (branch 166958740423 2 0 .x (leaf 167962636873 1 0)) .x)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab585 : GoodTree := GoodTree.mk (branch 171558266713 2 0 (branch 169651208113 6 191603 (branch 169650722737 6 39469287 (branch 169634097313 6 0 (.n ⟨168325477039,1,[1346603816310],0⟩ (leaf 168307877887 1 0) (leaf 168576134851 1 0)) .x) .x) (.n ⟨171065919361,2,[1368527354884],0⟩ (leaf 170758626721 5 58496312401) (branch 171069931453 5 0 .x (tip ⟨171542704351,7,[21957466156924],0⟩)))) (branch 172413153049 2 0 (branch 172323499783 3 0 (branch 171658929217 4 0 .x (leaf 171798560701 7 86712303957)) (branch 172345523953 3 0 (leaf 172345195501 2 0) (leaf 172391191033 4 0))) (.n ⟨174261596569,4,[5576371090207],0⟩ (leaf 172478725873 2 0) (branch 175664457979 4 0 (.n ⟨175019118121,5,[22402447119484],603⟩ .x (leaf 175151371693 3 0)) .x)))) (by decide +kernel)

private def tab583 : GoodTree := GoodTree.join ⟨167972202553,6,[],0⟩ tab584 tab585 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab587 : GoodTree := GoodTree.mk (branch 180102815701 1 0 (.n ⟨178198319269,3,[5702346216607],323⟩ (.n ⟨176397221731,14,[1445046040420350],612382458489⟩ (branch 176374754011 2 349 (leaf 176025690241 6 1259) .x) (branch 178049191009 2 0 (branch 177602205931 2 0 (leaf 177469726549 3 0) .x) .x)) (branch 178879015681 5 2033 (branch 178446644317 2 0 (leaf 178424625035 3 441677) (leaf 178718280337 5 195953)) (branch 179257700737 7 0 (leaf 179235680191 1 3197) (branch 179851618237 1 0 .x (leaf 180027916277 2 0))))) (branch 183205932031 1 0 (branch 182034890609 1 0 (.n ⟨181574057857,4,[1452592462854],0⟩ (branch 180858250123 4 0 (branch 180567854209 2 0 .x (leaf 180858140653 1 0)) .x) (.n ⟨182033501329,4,[1456268010630],0⟩ (leaf 181999222171 3 891) (leaf 182034885289 2 128859))) (branch 182970085793 2 0 (leaf 182462786101 6 255563) (branch 183072236831 7 0 (leaf 182980380559 2 0) .x))) (branch 183218114593 1 0 (branch 183207184387 3 1227 (leaf 183206057599 9 3206009) (branch 183207195307 3 0 .x (tip ⟨183217423777,2,[1465739390215],0⟩))) (branch 183239305987 10 3734902759453305 (leaf 183218210101 1 0) .x)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab588 : GoodTree := GoodTree.mk (branch 184616223361 11 116376762031325555 (branch 183775022593 9 0 (.n ⟨183240753151,7,[1465926025204],0⟩ .x (tip ⟨183415121347,1,[1467320970775],0⟩)) (branch 184057931731 5 5292911 (leaf 183900175897 3 0) (tip ⟨184271863297,5,[23586798502015],0⟩))) (.n ⟨184648581001,18,[1477188648004,1512641175560190,24202258808963071],2784024917099073⟩ .x (branch 191827257301 4 237 (branch 187164110347 1 0 (branch 184660697131 9 3701475 .x (branch 185521872793 1 0 .x (leaf 185988131671 1 0))) (branch 187164201421 5 0 .x (branch 191515347553 3 0 .x (leaf 191705645953 1 0)))) (branch 192266190397 1 0 (leaf 191830162567 3 1011) (branch 192289843441 1 0 .x (leaf 193215074389 2 0)))))) (by decide +kernel)

private def tab586 : GoodTree := GoodTree.join ⟨183240753109,8,[],733466615⟩ tab587 tab588 (by decide +kernel)

private def tab582 : GoodTree := GoodTree.join ⟨175936372693,8,[],601⟩ tab583 tab586 (by decide +kernel)

private def tab576 : GoodTree := GoodTree.join ⟨157096347703,14,[],156411⟩ tab577 tab582 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab591 : GoodTree := GoodTree.mk (branch 219444442111 3 422377 (branch 212523945943 4 0 (branch 197743016641 3 631 (.n ⟨195099093589,4,[1560792748711],0⟩ (branch 193339110253 5 5994227 (leaf 193323338701 4 9649026117) (branch 194202190519 2 597 (leaf 193799913131 1 0) .x)) (.n ⟨195141361663,8,[99912377171455],1233⟩ (leaf 195119132041 1 0) (branch 197720312857 1 0 .x (leaf 197720324761 6 231)))) (branch 208717564441 1 0 (branch 199634667751 3 0 (branch 199610678989 2 0 .x (leaf 199611723109 1 143351)) (branch 200051523313 3 0 (branch 199680847817 1 0 .x (leaf 199682424821 4 975)) .x)) (branch 211171365319 3 0 (tip ⟨210714089071,7,[26971403401087],1133⟩) (branch 212431095043 7 1133 (leaf 212406104737 3 25595) .x)))) (branch 215618976667 6 686029 (branch 212869289971 1 255 (.n ⟨212570464801,4,[6802254873628],1749⟩ .x (branch 212796784441 3 0 (leaf 212759411059 1 4479) .x)) (branch 214222900249 4 0 .x (branch 214277729209 1 0 (leaf 214224597121 1 0) (branch 215422057369 1 139457 .x (leaf 215573683279 1 0))))) (branch 217827073753 2 0 (branch 217563608701 4 2665 (branch 217372618753 3 31473 (leaf 216822701743 5 0) .x) .x) (branch 219423383041 5 331 (leaf 219169353253 2 0) .x)))) (.n ⟨221173603489,9,[28310221246588,113240884986367],0⟩ (branch 219985239997 7 0 (branch 219448452991 9 3268014591004101 (leaf 219448374241 2 0) .x) (branch 220920563713 5 0 (leaf 220244490379 1 0) .x)) (branch 221190182809 6 3793 (leaf 221189134339 5 17415813523435) .x))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab593 : GoodTree := GoodTree.mk (branch 231450469717 4 2127 (.n ⟨224343217393,9,[114863727305214],0⟩ (branch 223295684923 1 0 (branch 221477393923 5 1147 (leaf 221458479097 1 1357) (branch 222886366571 1 0 (leaf 221512034323 3 237) .x)) (branch 224001912299 3 0 (leaf 223993875583 1 0) (leaf 224042942453 7 6987))) (branch 227940718549 7 715 (.n ⟨225797191339,1,[1806377530710],0⟩ .x (.n ⟨226272339901,1,[1810178719207],0⟩ .x (leaf 226833068503 3 0))) (branch 229730175361 2 0 (leaf 228732170959 5 737) (branch 230538211207 2 0 (tip ⟨230523302017,4,[1844186416135],0⟩) (tip ⟨231276297211,4,[1850210377684],0⟩))))) (.n ⟨233019445699,2,[1864155565591],0⟩ (.n ⟨231793444009,7,[29669560833150],0⟩ (leaf 231557306467 3 0) (branch 231822092641 4 1021 .x (branch 231834491233 1 0 (leaf 231833643103 1 0) (leaf 231980661133 1 0)))) (.n ⟨235945102471,2,[1887560819767],0⟩ (.n ⟨234149496619,2,[1873195972951],0⟩ (leaf 233666771329 1 539075) (leaf 234821760169 5 410993253)) (branch 235988320243 2 0 (leaf 235986463003 3 0) (branch 236678170091 3 0 .x (leaf 236931375649 2 0)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab594 : GoodTree := GoodTree.mk (branch 259968229273 5 0 (branch 259381469827 3 0 (branch 241337450089 4 0 (branch 236946165203 4 6078919 .x (leaf 237033644761 1 0)) (branch 252366545197 2 0 (leaf 251818506673 4 1253) (.n ⟨259380357031,5,[8300171424990],4955⟩ (leaf 252366552481 2 0) .x))) (.n ⟨259811975041,6,[2078495800324],862075⟩ (tip ⟨259394882911,1,[2075159063284],0⟩) (leaf 259928896219 7 4448117443))) (branch 261454135009 16 100618354919 (leaf 261437231233 2 0) (.n ⟨261455619871,9,[535461109495807],3388722649⟩ (leaf 261455386111 7 0) .x))) (by decide +kernel)

private def tab592 : GoodTree := GoodTree.join ⟨236943514399,1,[],0⟩ tab593 tab594 (by decide +kernel)

private def tab590 : GoodTree := GoodTree.join ⟨221190815641,9,[7078106100510],2151606014616301⟩ tab591 tab592 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab595 : GoodTree := GoodTree.mk (branch 273671796109 6 0 (branch 272729642881 6 8153967 (branch 266185206811 3 96377 (branch 262589690929 1 0 (branch 261858787327 15 490391109 (branch 261841495081 2 0 (leaf 261840986401 2 0) (leaf 261856989571 5 733)) (leaf 261961015297 4 0)) (branch 264206520481 1 0 (branch 264105697789 2 241 (branch 264074473501 1 0 (leaf 262951847803 2 0) .x) (leaf 264175337473 3 0)) (branch 266170003843 3 0 (branch 264729532717 5 1271 .x (leaf 264778022899 6 128631)) (leaf 266171969563 2 0)))) (.n ⟨266286891007,10,[34084722048895],1525⟩ (.n ⟨266285891587,5,[2130287132694],0⟩ (branch 266254950463 4 0 (branch 266238116041 1 1357 .x (leaf 266254409857 1 0)) (leaf 266255212513 1 0)) (branch 266286161923 3 63441 .x (leaf 266286886783 7 0))) (branch 270570481591 12 3065301935719474425 .x (branch 272695042303 1 0 (leaf 271564485847 1 0) (leaf 272695050367 2 5319415))))) (branch 272730423169 15 97239 (leaf 272729643007 7 329) (branch 273009607711 2 3373923 .x (leaf 273015098959 2 156925)))) (.n ⟨274842255427,11,[562876939114494],2923⟩ (branch 274841862403 4 0 (branch 274827034723 9 0 (branch 273709736851 3 7371 (leaf 273678216817 3 365) (branch 273710841727 10 717391 .x (branch 273719258209 2 0 .x (leaf 274645883779 1 0)))) .x) (tip ⟨274842181897,6,[35179799282815],2261⟩)) (branch 274842779647 11 29177677 (leaf 274842517603 4 97513) (branch 275028505441 9 1605 (branch 274842779713 7 0 .x (leaf 274981532797 2 1139)) (leaf 275028505567 9 0))))) (by decide +kernel)

private def tab589 : GoodTree := GoodTree.join ⟨261456134143,9,[133865540681215],0⟩ tab590 tab595 (by decide +kernel)

private def tab575 : GoodTree := GoodTree.join ⟨193305509821,6,[],0⟩ tab576 tab589 (by decide +kernel)

private def tab555 : GoodTree := GoodTree.join ⟨142757058529,2,[],0⟩ tab556 tab575 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab601 : GoodTree := GoodTree.mk (branch 287762806783 9 449 (branch 285449176291 1 0 (branch 279710564653 6 7409 (branch 277176309001 3 4051 (branch 276768481603 3 0 .x (leaf 276832416361 1 0)) (leaf 278688504169 3 471110101375)) (branch 283738042843 2 0 (branch 281605813453 1 0 (leaf 280112203681 2 0) (leaf 282712211413 9 349)) (branch 283888453921 7 0 .x (leaf 285380676253 2 0)))) (.n ⟨285514659601,8,[9136469107228],4963⟩ (branch 285478488289 8 10199255 .x (branch 285512796451 2 61663 (leaf 285512407003 1 0) .x)) (branch 286658151727 1 0 (branch 285855902089 1 1395 (leaf 285514661821 1 0) (leaf 285896604019 3 343)) (branch 287752548379 3 0 (leaf 287751045193 2 0) .x)))) (branch 290407514623 8 0 (branch 290377834777 3 0 (branch 290344599553 2 0 (branch 288074641909 1 2781 .x (leaf 288603163777 1 507)) .x) .x) (branch 290981735953 2 0 (branch 290922350083 2 0 (leaf 290440622113 2 0) (leaf 290973356353 9 26189)) (branch 294615611347 4 3488979 (leaf 294499347841 3 227153) (branch 294854692453 1 0 (leaf 294631881203 3 0) (.n ⟨294880283809,3,[9436169081884],0⟩ .x (leaf 294886178773 3 3481837))))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab602 : GoodTree := GoodTree.mk (branch 315433240393 2 0 (branch 304119996241 4 0 (.n ⟨297314557921,2,[2378516463367],0⟩ (branch 297171156889 3 699127 (tip ⟨297170590183,4,[9509458885854],0⟩) .x) (branch 304081682329 6 46429 (branch 304075426309 2 0 (leaf 299310519841 1 0) (leaf 304081666051 3 582727)) .x)) (branch 310586998723 3 0 (.n ⟨307090161521,6,[4913442584335],359⟩ (branch 306446022073 1 0 (leaf 304135218691 1 231) (leaf 307052666881 2 0)) (branch 310548098563 1 0 (leaf 308350868533 7 0) .x)) (branch 314031751897 2 0 (branch 311156994439 3 0 (tip ⟨311117824363,3,[9955770379615],0⟩) (branch 311588669221 1 0 .x (leaf 313987544179 2 876783))) (.n ⟨314031807961,4,[10049017854751],0⟩ .x (branch 315398247433 2 0 (leaf 314568739783 1 0) .x))))) (branch 324160785763 10 30654805 (branch 318715988459 3 0 (branch 316058391211 5 243679 (leaf 315435544483 1 0) (branch 317108176219 2 0 (leaf 316097421571 1 1659) (leaf 318632823871 2 0))) (branch 321956022169 3 3851591 (leaf 320829067129 2 0) (tip ⟨323365623937,3,[2586924991494],0⟩))) (branch 326377660417 6 0 (branch 324266884633 1 0 .x (leaf 324408958003 4 715517)) (.n ⟨330844841281,2,[2646758730247],0⟩ (leaf 326434684291 2 0) .x)))) (by decide +kernel)

private def tab600 : GoodTree := GoodTree.join ⟨294903081643,1,[],0⟩ tab601 tab602 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab604 : GoodTree := GoodTree.mk (branch 351510424609 5 94063 (branch 339206729857 5 0 (.n ⟨337153967971,4,[2697231743764],0⟩ (branch 336078536359 3 0 (branch 333923634139 3 0 .x (leaf 334459116643 1 0)) (.n ⟨336651616177,1,[2693212929415],0⟩ (leaf 336651482017 1 0) .x)) (branch 337154932579 4 0 .x (branch 338994460069 1 0 .x (leaf 339206723587 2 0)))) (branch 341645788963 3 373 (branch 339260604343 10 613 (leaf 339258016063 2 0) (leaf 341516929849 2 0)) (branch 344690062279 2 0 (branch 343579930657 1 0 (tip ⟨342139569379,2,[2737116555030],0⟩) (leaf 344256539719 2 359)) (branch 351330989203 4 0 (tip ⟨351288290461,1,[2810306323687],0⟩) (leaf 351331010101 3 3153))))) (branch 358512812803 1 0 (branch 356396638471 1 0 (branch 352052428669 4 0 (branch 352050413173 8 46831 .x (tip ⟨352051044739,1,[2816408357910],0⟩)) (branch 354975137113 2 0 (leaf 352929803719 2 79317) (leaf 356394982309 1 0))) (.n ⟨357436926151,4,[11437981636828],0⟩ (tip ⟨356396639743,8,[11404692471774],0⟩) .x)) (branch 366005454223 3 3372783 (branch 359201223169 3 5980881 .x (branch 364426440193 1 0 (.n ⟨360237627497,3,[5763802039948],0⟩ .x (tip ⟨361624282687,6,[46287908183935],0⟩)) (tip ⟨365961473797,2,[2927691790375],0⟩))) (.n ⟨366411732991,9,[187602807291388],6467⟩ (.n ⟨366076248463,3,[11714439950815],0⟩ .x (leaf 366368533471 1 0)) .x)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab605 : GoodTree := GoodTree.mk (branch 369297255553 5 0 (branch 366480283009 4 75727 (.n ⟨366414921601,4,[2931319372804],0⟩ (leaf 366414352393 2 0) (branch 366478611931 1 47821 (leaf 366434148547 1 0) (leaf 366478704811 2 5759))) (branch 369058241731 5 6763 (.n ⟨366481506301,6,[2931852050407],0⟩ (leaf 366480965503 9 0) (.n ⟨368114336137,2,[2944914689094],0⟩ .x (tip ⟨368363919529,3,[11787645424924],0⟩))) (leaf 369297162001 16 79775461365526424942625343095143))) (branch 369300078463 16 0 .x (branch 370403740339 5 91091 (branch 369321042049 8 329 .x (branch 369321746389 4 27731 .x (leaf 369569554357 4 633))) (branch 371043745483 8 0 (branch 370449314491 7 24903 (tip ⟨370446473137,3,[2963571785094],0⟩) .x) (branch 377887915903 7 589 (leaf 377886670981 3 0) (branch 377909895301 1 0 .x (leaf 381475389283 1 0))))))) (by decide +kernel)

private def tab603 : GoodTree := GoodTree.join ⟨366414222847,17,[],423381⟩ tab604 tab605 (by decide +kernel)

private def tab599 : GoodTree := GoodTree.join ⟨333453554011,2,[],0⟩ tab600 tab603 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab608 : GoodTree := GoodTree.mk (branch 422255081473 4 0 (branch 399221167591 5 4175 (branch 383654514559 9 0 (branch 383649126229 5 0 (branch 383577766903 8 0 (leaf 383030692963 1 0) (tip ⟨383590209469,2,[3068721675750],0⟩)) .x) (branch 390960311713 5 0 (leaf 386609913673 3 343) (leaf 395488534859 4 3665885))) (branch 400066333141 3 229 (branch 399364849123 3 237 (leaf 399271419667 1 0) (tip ⟨400051537219,3,[12801649191007],3273⟩)) (branch 420218606047 1 2245 (leaf 400102283761 4 241) (branch 420270309247 7 1249296619 .x (branch 420751759489 3 0 .x (leaf 420915607681 1 0)))))) (branch 435127217359 4 1532413051 (branch 428522999041 3 1601 (branch 425191096621 2 0 (branch 425101903129 2 0 .x (leaf 425175176191 1 767)) (branch 425738577043 3 891 (leaf 425721722473 1 0) (leaf 428472381313 2 0))) (branch 432457906561 2 3963 (branch 430844114251 2 0 (branch 428904286081 1 5883 .x (leaf 429079500121 1 0)) (leaf 432202381351 1 373)) (.n ⟨434624398729,7,[222527692149244],27005⟩ (tip ⟨434341177531,2,[3474729420247],0⟩) (leaf 434633527789 2 4461)))) (branch 438561921379 7 668621 (branch 438338705683 4 0 (leaf 436533209929 3 0) (branch 438389399191 3 0 .x (leaf 438559957921 1 0))) (branch 438844846081 5 631 (tip ⟨438836982751,2,[3510695862007],0⟩) (.n ⟨438888871039,1,[3511110968311],0⟩ (branch 438871526521 2 0 .x (tip ⟨438888753151,2,[3511110025207],0⟩)) .x))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab609 : GoodTree := GoodTree.mk (branch 442267067521 9 279825616108562019299547 (.n ⟨440505073597,6,[56384649420414],0⟩ (branch 439032087457 1 0 (branch 438925524889 3 0 (leaf 438907884463 2 0) .x) (.n ⟨439970218609,3,[14079046995487],0⟩ (leaf 439968533593 4 0) (leaf 439970452969 2 0))) (.n ⟨441843891487,11,[3534751131894],93765⟩ (branch 441788876833 6 0 .x (leaf 441841382161 2 0)) .x)) (.n ⟨448085884321,1,[3584687074567],0⟩ (branch 442864580377 6 0 (branch 442344583561 3 1003 (tip ⟨442324900099,6,[56617587212668],255⟩) .x) (branch 448003821571 2 0 (leaf 443035071481 2 0) (leaf 448082459627 4 223561))) (.n ⟨452079488521,2,[3616635908164],0⟩ (.n ⟨449511809251,4,[3596094474004],0⟩ (branch 448813361179 7 52516799041 (leaf 448769294317 1 341) (branch 448824082223 1 0 .x (leaf 449429460001 1 0))) (.n ⟨451659819691,8,[57812456920447,231249827681788],99587114325⟩ (branch 451427359897 1 0 .x (leaf 451601352841 2 0)) .x)) (branch 452969627491 3 0 (leaf 452520857653 2 0) (branch 453208399801 1 235 .x (leaf 455836447531 1 589)))))) (by decide +kernel)

private def tab607 : GoodTree := GoodTree.join ⟨438900359167,9,[],0⟩ tab608 tab609 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab611 : GoodTree := GoodTree.mk (branch 474552403753 5 0 (branch 467294940289 3 3454807 (branch 461102907127 7 1259 (branch 458018602633 4 0 (branch 457732765729 2 0 (leaf 457464342133 1 0) .x) (.n ⟨458079453187,1,[3664635625495],0⟩ .x (leaf 459135124489 1 343))) (branch 462553778611 3 43243 (.n ⟨461624702023,7,[14771990464734],495⟩ .x (leaf 462498279769 1 0)) (leaf 464612636623 2 0))) (.n ⟨468302429383,6,[14985677740254],0⟩ (branch 467634975781 10 1501 (leaf 467510208811 3 231) (leaf 468216681343 8 2357150039)) (branch 473573755579 7 1239463661 (branch 469858995457 1 0 (leaf 469585762489 1 0) (tip ⟨471867584281,4,[15099762696990],3047⟩)) (tip ⟨474136143841,1,[3793089150727],0⟩)))) (branch 522844447207 2 757 (branch 521507422339 9 51954395 (branch 519841255543 4 0 (branch 518789750239 4 0 .x (leaf 518793463681 2 0)) (leaf 521140737121 1 0)) (tip ⟨522782956321,4,[4182263650564],3833⟩)) (branch 523650798211 8 943686835225065 (.n ⟨522908138041,9,[16733060417310,1070915866707967],867⟩ (leaf 522874584361 1 255) .x) (branch 523968202273 4 453 (branch 523679884369 1 0 .x (leaf 523890049027 2 0)) (leaf 525257049103 1 0))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab612 : GoodTree := GoodTree.mk (.n ⟨547423776481,15,[280280973558270],1405⟩ (branch 545356792573 3 0 (branch 532370548483 5 949873 (branch 528185245513 5 0 (leaf 525610257181 1 0) (branch 528316359037 1 0 .x (leaf 532306060483 1 0))) (branch 532508074243 1 0 (branch 532373078401 6 78087609052353 .x (leaf 532476313987 2 0)) (.n ⟨541838207959,3,[17338822654684],0⟩ (leaf 541724381647 3 0) (.n ⟨543096331801,7,[4344770654407],495⟩ .x (leaf 543973082017 7 483))))) (branch 547033158589 3 737 (branch 545393221759 9 13864092239 (leaf 545356808827 1 0) (.n ⟨546818384089,4,[4374547072710,17498188290847],0⟩ (tip ⟨545931274351,1,[4367450194804],0⟩) .x)) (.n ⟨547422736249,14,[17517527559964,70070110239870],341⟩ (branch 547133065249 1 0 .x (branch 547406891023 5 0 .x (leaf 547422704107 1 2151))) (leaf 547422736669 2 0)))) (branch 549683986633 6 0 (branch 549650809627 6 5454831 (leaf 547423776967 12 0) .x) (tip ⟨549684503041,7,[281438465556988],5622099⟩))) (by decide +kernel)

private def tab610 : GoodTree := GoodTree.join ⟨525288328321,3,[],0⟩ tab611 tab612 (by decide +kernel)

private def tab606 : GoodTree := GoodTree.join ⟨456075006973,3,[],0⟩ tab607 tab610 (by decide +kernel)

private def tab598 : GoodTree := GoodTree.join ⟨383030675819,2,[],0⟩ tab599 tab606 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab616 : GoodTree := GoodTree.mk (branch 581966403313 1 0 (branch 570956704291 1 0 (branch 557135560609 2 44235 (branch 554911794889 2 0 (branch 552624709729 1 3944281 .x (tip ⟨553664832181,1,[4429318657447],0⟩)) .x) (branch 565468952641 1 0 (branch 558004930969 1 0 (leaf 557280393121 5 241) (branch 562124768353 4 0 .x (leaf 565423872469 1 2397))) (branch 570942949363 1 0 (tip ⟨570908105707,3,[4567264845654],0⟩) .x))) (.n ⟨576222904447,15,[4609783235575],0⟩ (branch 571020935167 8 237 (leaf 570958801057 4 0) (branch 575454814141 2 0 (leaf 571024813939 1 757) (leaf 575507708449 2 0))) (branch 580889738563 6 0 (branch 576347506561 1 349 .x (leaf 578194795891 1 633)) (leaf 581950146721 1 1015763)))) (branch 588997021441 5 25327 (branch 581968068337 7 26611 (leaf 581966923903 10 0) (leaf 584395495291 1 5322977)) (branch 589695586303 3 0 (branch 588998722037 3 355 (branch 588998128813 2 0 .x (leaf 588998682499 1 0)) (branch 589031263333 1 0 .x (branch 589231313329 1 0 .x (leaf 589665204223 5 0)))) (branch 593621024767 7 128099 (branch 589805043781 4 4679 (leaf 589699014529 1 96761) .x) (branch 594269762329 1 41979 (leaf 593656420309 1 0) (leaf 594400562521 3 44509)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab618 : GoodTree := GoodTree.mk (branch 646710529537 5 0 (branch 621864692479 1 0 (branch 608270092331 1 0 (branch 604325293531 4 0 (leaf 600216938737 1 0) (branch 608226852613 2 0 .x (leaf 608236385209 1 92397))) (branch 614070634297 3 0 (branch 612903561601 1 0 .x (leaf 614067845131 2 0)) (branch 621446641603 2 0 (leaf 614180323327 5 0) .x))) (branch 643914613261 3 229 (branch 640398835033 4 0 (leaf 623438801011 4 831615) (leaf 642564859393 2 0)) (branch 646016317567 6 536461635 (leaf 643915840403 1 0) (leaf 646461042817 8 1871)))) (branch 648396548161 9 68241499 .x (branch 648532008973 5 1653 (leaf 648399888649 2 0) (leaf 648533213599 3 0)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab619 : GoodTree := GoodTree.mk (branch 683116560211 1 0 (branch 657538530529 4 365 (.n ⟨652664515441,11,[5221316123527,5346627710492670],1314990587⟩ (branch 651219436891 1 255 .x (tip ⟨651718410793,3,[20854989145375],0⟩)) (branch 653227392991 8 6855585612379 (leaf 652750226017 1 0) (leaf 653559921433 2 0))) (.n ⟨672162381511,2,[5377299052087],0⟩ (branch 661809048211 4 11813205 .x (leaf 669038856931 2 0)) (branch 677988920071 1 0 (branch 677775874189 1 522213 .x (leaf 677781045229 1 0)) (branch 678532547071 7 0 (leaf 678532536961 4 5567311) (leaf 681742753801 2 0))))) (branch 686171398153 7 589 (branch 683321777113 11 6095 .x (branch 683327440441 3 7485685 .x (leaf 683994078961 1 0))) (branch 689526346009 1 0 (branch 686639768641 2 255 (leaf 686237116249 5 4729338693) (leaf 688637411593 3 0)) (branch 702657811147 3 0 (leaf 702447257671 4 7285) (leaf 703486664311 2 0))))) (by decide +kernel)

private def tab617 : GoodTree := GoodTree.join ⟨648856937497,3,[],0⟩ tab618 tab619 (by decide +kernel)

private def tab615 : GoodTree := GoodTree.join ⟨594556521151,8,[4756452169207],5251301⟩ tab616 tab617 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab621 : GoodTree := GoodTree.mk (branch 742028827093 4 0 (branch 732288947357 1 0 (.n ⟨705796950811,3,[5646375606487],0⟩ (branch 704106112981 1 241 (branch 703742667349 6 3466703 .x (leaf 703745490901 1 1003)) (branch 705794528473 4 0 (leaf 705585820273 1 0) .x)) (branch 723392291161 1 0 (.n ⟨716626496233,7,[22932047879455],0⟩ (leaf 711508583809 1 42465) (branch 719404963505 2 8008549 .x (leaf 719407021745 2 0))) (branch 727927825483 2 0 (leaf 726296231809 1 0) (branch 731880326791 3 0 (leaf 728900790253 4 242255) (leaf 732202524673 1 0))))) (.n ⟨738598704391,9,[23635158540510],125377331541⟩ (branch 732963012601 6 0 (.n ⟨732961931263,11,[23454781800414,375276508806655],0⟩ (.n ⟨732736804831,5,[93790311018367],1351⟩ .x (leaf 732827921407 7 603)) .x) (branch 735529333999 3 1003 .x (branch 738594522103 12 14598385 (leaf 736228409737 1 0) .x))) (leaf 740892946261 3 235))) (branch 773297412169 7 53598155 (branch 767320648363 3 0 (.n ⟨767297153569,7,[392856142627327],5471⟩ (branch 755819782411 3 1779 .x (leaf 766822590241 2 255)) .x) (tip ⟨773222034049,15,[6185776272388],7283895024755478998395372117⟩)) (branch 840436811293 9 1222735259349 (.n ⟨776806560793,6,[24857809945375],0⟩ (branch 773356517377 1 0 .x (branch 773361073621 3 6735 .x (leaf 775516302163 2 0))) (branch 790977069707 4 0 (branch 776811425527 1 0 .x (leaf 790972378691 1 0)) (branch 800195604193 2 0 (leaf 800059571953 3 0) .x))) (branch 841459193857 6 0 .x (branch 841507914529 6 0 .x (leaf 841560326521 5 20103511)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab622 : GoodTree := GoodTree.mk (.n ⟨883682541289,11,[7069460330310,28277841321244,1809781844559870],0⟩ (branch 877672291261 3 0 (branch 850095784081 1 373 (branch 849675765097 9 13246057578279233 .x (leaf 849729242371 4 371)) (.n ⟨857110927033,5,[27427549665055],0⟩ .x (branch 869254170649 1 0 (leaf 868472360449 7 9460362590053977) (tip ⟨876785696767,4,[7014285574135],0⟩)))) (branch 877798991743 8 261730057935 (branch 877782791167 1 3468917 .x (leaf 877798519777 4 0)) (branch 879940436731 1 495 (leaf 878169714973 2 0) (branch 879940960189 4 0 .x (tip ⟨881009321821,1,[7048074574567],0⟩))))) (branch 884599570741 4 0 (.n ⟨883687782973,20,[28278009055135],455⟩ (leaf 883687311361 7 388075) .x) (branch 884654415769 2 0 (branch 884601241603 6 597 .x (leaf 884652728629 1 0)) (branch 884689391233 2 0 .x (leaf 884752107553 5 349))))) (by decide +kernel)

private def tab620 : GoodTree := GoodTree.join ⟨841831708231,8,[],0⟩ tab621 tab622 (by decide +kernel)

private def tab614 : GoodTree := GoodTree.join ⟨703614807169,19,[5628918457350],19434598920571627461592634737048061⟩ tab615 tab620 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab625 : GoodTree := GoodTree.mk (.n ⟨925112460049,12,[7400899680388],0⟩ (branch 903312731389 6 469549379 (branch 892652830723 2 0 (.n ⟨891447912811,10,[114105332839807],691194459⟩ (tip ⟨886064887969,1,[7088519103748],0⟩) .x) (branch 896160485959 1 0 (branch 893344677901 2 0 .x (.n ⟨893346381811,2,[7146771054487],0⟩ .x (leaf 895433571139 1 0))) (branch 897538514953 3 0 (tip ⟨897518432539,6,[7180147460308],0⟩) .x))) (branch 914928684223 2 0 (.n ⟨911672460289,4,[7293379682311],0⟩ (branch 905936663383 2 0 .x (leaf 905992806457 2 0)) (leaf 911706955099 1 0)) (branch 917881655167 7 130184969041 .x (branch 924995511091 2 994765 (leaf 918368379763 1 0) (tip ⟨924996118411,6,[7399968947287],0⟩))))) (branch 1039872917401 2 3827401 (branch 1037397444289 2 3179 (branch 939287094251 3 0 (branch 929234319217 1 0 (leaf 925802237497 3 0) (leaf 935269950739 1 0)) (branch 948134585473 1 0 (leaf 943934647129 2 0) (leaf 966527549105 1 0))) (branch 1037525881129 7 961 .x (leaf 1037651991367 3 0))) (.n ⟨1045754908801,3,[8366039270407],0⟩ (branch 1042281474139 6 0 .x (leaf 1045749433633 2 0)) (leaf 1045821543961 4 1501)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab626 : GoodTree := GoodTree.mk (branch 1066338802531 2 32085 (branch 1064745141379 7 43260691245399 (branch 1052210338009 2 0 (branch 1047746551297 3 0 .x (branch 1047778017667 3 0 .x (branch 1047963893761 3 0 .x (leaf 1050442427317 4 5488365)))) (branch 1064730364729 3 331 (branch 1063941642307 2 1783 (leaf 1060085920513 2 0) (leaf 1064075593729 2 0)) (leaf 1064739933193 2 0))) (.n ⟨1065133017121,8,[8521064136967,34084256547871],31855⟩ (leaf 1064880898561 2 0) (leaf 1065139437601 3 837))) (branch 1094844429277 1 0 (.n ⟨1090719859069,13,[8725758872548],62619098244057392225⟩ (leaf 1076669229187 4 0) (leaf 1090787483521 4 0)) (branch 1099301897731 5 100887347435 (branch 1096366841377 3 1123 (tip ⟨1095981180271,4,[8767849442164],603⟩) .x) (leaf 1099364566081 2 329)))) (by decide +kernel)

private def tab624 : GoodTree := GoodTree.join ⟨1045824536089,18,[8567394599641087],205581082215039305⟩ tab625 tab626 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab628 : GoodTree := GoodTree.mk (branch 1154800748671 7 507 (branch 1126600115239 6 739295487 (branch 1099374264577 10 7291 (leaf 1099373740291 7 1897) (branch 1099503239167 8 0 (tip ⟨1099376361463,10,[35180043566814],0⟩) (leaf 1099926199985 1 0))) (branch 1141917600157 6 60080459 (branch 1127560914793 2 0 (leaf 1126683126487 2 0) (branch 1130848824883 1 0 .x (leaf 1141902452737 2 0))) (.n ⟨1150505567401,5,[147264712627327],1014133⟩ (branch 1142033026177 1 0 .x (leaf 1143577566841 1 0)) (branch 1150806888961 3 6095 .x (leaf 1151012962303 7 24963449))))) (.n ⟨1163893390729,10,[9311147125830],3784945⟩ (branch 1161788653027 5 2899 (.n ⟨1161769591201,5,[37176626918431],3256001⟩ (leaf 1161769136161 2 0) (leaf 1161785329123 1 0)) (branch 1163689431169 4 0 .x (branch 1163714135371 2 0 .x (leaf 1163791835407 1 0)))) (.n ⟨1179544533589,4,[37745425074844],0⟩ (branch 1177966715521 1 0 (branch 1170772304273 4 763 (leaf 1170636948833 1 0) .x) (leaf 1177966720897 4 359)) (branch 1191054104461 1 0 (leaf 1188682904881 3 0) (branch 1200443359219 2 879 .x (leaf 1216473078577 2 31981)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab629 : GoodTree := GoodTree.mk (.n ⟨1357206552577,13,[10857652420615,173722438729854],0⟩ (branch 1303522573729 3 18462715 (branch 1296642712969 2 331 (.n ⟨1292844425503,11,[661936345857535],0⟩ (branch 1277673481403 2 107997 (leaf 1246877602009 5 323) (leaf 1283252805181 1 0)) (branch 1292922574897 5 0 .x (leaf 1295262410209 1 0))) (branch 1297067399737 4 0 (leaf 1296906921613 1 0) (tip ⟨1297635829729,1,[10381086637828],0⟩))) (branch 1325165182903 2 0 (branch 1306444818589 5 114409727 .x (leaf 1307279672857 4 0)) (branch 1355062181257 7 715 (branch 1348619730943 7 0 (leaf 1333822226119 1 26333) .x) (branch 1355551748251 7 0 (tip ⟨1355396616481,7,[43372691727390],715⟩) (leaf 1357039829311 1 373))))) (branch 1405071392281 8 0 (branch 1372499884033 1 0 (branch 1367737672351 2 0 (.n ⟨1361754320767,7,[10894034566134],0⟩ .x (tip ⟨1366656829999,4,[43733018559964],0⟩)) (leaf 1372466092801 4 57705)) (branch 1373271392809 1 356295 (leaf 1373030742049 1 0) (branch 1379129266153 5 10140761 .x (leaf 1394169419047 2 4060485)))) (branch 1408212216373 4 2539 (.n ⟨1407490629631,7,[11259925037047],0⟩ (leaf 1405315663789 2 355) (leaf 1407964939273 1 0)) (branch 1433940715681 4 26298327 (leaf 1411589109583 2 0) (tip ⟨1436515728481,1,[11492125827847],0⟩))))) (by decide +kernel)

private def tab627 : GoodTree := GoodTree.join ⟨1242419953057,1,[9939359624454],0⟩ tab628 tab629 (by decide +kernel)

private def tab623 : GoodTree := GoodTree.join ⟨1099373216131,3,[8794985729044],0⟩ tab624 tab627 (by decide +kernel)

private def tab613 : GoodTree := GoodTree.join ⟨885909614809,1,[],0⟩ tab614 tab623 (by decide +kernel)

private def tab597 : GoodTree := GoodTree.join ⟨549687132289,12,[4397497058310],3147932031⟩ tab598 tab613 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab634 : GoodTree := GoodTree.mk (branch 1755563908093 3 4124019 (branch 1683119047993 1 0 (branch 1465478676733 1 0 (.n ⟨1438814044093,6,[46042049410974],0⟩ (branch 1438802723773 6 767 (leaf 1438627423549 2 0) .x) (branch 1459673967151 4 0 (branch 1440961527137 1 0 .x (leaf 1455855650923 2 0)) (.n ⟨1465470814141,7,[187580264210047],3944915⟩ .x (tip ⟨1465478327167,2,[11723826617335],0⟩)))) (branch 1546530125857 1 0 (branch 1545809039209 2 0 (leaf 1465657562329 2 0) (.n ⟨1546444068097,9,[3167117451462654],881⟩ .x (leaf 1546491170689 1 0))) (branch 1600398172699 4 0 (branch 1551032604283 5 0 .x (leaf 1551775391701 5 479)) (leaf 1682915750497 3 0)))) (.n ⟨1738212093271,3,[55622786984671],45133⟩ (branch 1700093281633 6 0 (branch 1685872742167 8 1619 .x (branch 1686448629379 1 0 .x (leaf 1699349909563 1 0))) (branch 1702072055437 3 0 (leaf 1700731940737 1 0) (leaf 1714221853963 2 0))) (branch 1755279924127 10 0 (branch 1753567944343 3 879 (leaf 1753357326337 1 255) .x) .x))) (branch 1767379041481 10 14095002617 (branch 1756337754967 6 748917 (branch 1755595365283 6 0 .x (branch 1755702098431 7 10340211 .x (leaf 1756126707613 1 0))) (branch 1767365082577 5 42075 (branch 1761968876953 1 0 .x (leaf 1767160563841 1 869)) (leaf 1767373984969 2 0))) (leaf 1769197454239 1 0))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab635 : GoodTree := GoodTree.mk (branch 2094478312963 12 0 (branch 1881452573953 2 0 (.n ⟨1809172977151,13,[926296564301311],7849565⟩ (leaf 1795036865077 6 45665) (branch 1836701655043 4 8253297 (.n ⟨1823736543379,5,[58359569388127],30203⟩ (branch 1814664547921 3 479 .x (leaf 1823525748349 4 751)) .x) (branch 1852469548441 5 4141025 (tip ⟨1844411628511,5,[236084688449407],0⟩) (branch 1873150884313 1 0 (leaf 1870882469887 8 323) (leaf 1873155684481 1 0))))) (branch 2075308064281 13 193099079945143151 (.n ⟨1896531152311,2,[15172249218487],0⟩ (branch 1891149799003 2 0 .x (leaf 1891387896841 2 0)) (.n ⟨2075291674783,3,[66409333593055],0⟩ (branch 2018826434929 2 1021 .x (leaf 2018917013581 3 0)) .x)) (branch 2084563087279 2 143591 (leaf 2078495784961 1 241) (leaf 2091507822979 1 3449)))) (branch 2129880096769 7 0 (branch 2128149157891 3 6369 (branch 2101160493283 5 601 (tip ⟨2095860910081,2,[16766887280644],0⟩) (leaf 2101351546057 2 26349)) (branch 2129233380739 5 1604979541091 (leaf 2129228041513 1 0) .x)) (.n ⟨2167092394309,2,[17336739154468],0⟩ (leaf 2130266034241 10 1271) (.n ⟨2187932517961,1,[17503460143684],0⟩ (leaf 2170264043863 1 0) (leaf 2189677894741 1 0))))) (by decide +kernel)

private def tab633 : GoodTree := GoodTree.join ⟨1769526525127,7,[226499395216255],0⟩ tab634 tab635 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab637 : GoodTree := GoodTree.mk (branch 2199006445567 9 25285 (.n ⟨2199001759777,10,[4503555604023295],0⟩ (leaf 2198745383689 5 0) (leaf 2199002152993 7 467)) (branch 2309614782463 14 0 (branch 2255117099281 2 0 (branch 2209220806657 12 1755 (leaf 2208873381889 3 45039) .x) (branch 2283632454049 2 0 (leaf 2261697669589 3 0) (branch 2301010554049 2 0 (leaf 2284117276807 6 8187) .x))) (branch 2374479570103 10 0 (branch 2355930358783 1 0 (branch 2323022673889 2 1233 .x (leaf 2327786781457 12 255)) (.n ⟨2355992554801,6,[75391761753628],0⟩ .x (leaf 2359213301761 3 0))) .x))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab639 : GoodTree := GoodTree.mk (branch 2556036839329 2 0 (branch 2493755204053 1 0 (branch 2377796711893 6 0 (leaf 2374897433539 1 0) (branch 2400834203017 1 113377 .x (branch 2417298169831 1 0 .x (leaf 2489260703641 4 360289)))) (.n ⟨2542855133089,2,[20342841064708],0⟩ (leaf 2503761517531 4 0) (branch 2550029579749 2 0 (leaf 2549062718329 1 0) .x))) (branch 2614071596503 5 8045 (.n ⟨2590934079361,4,[82909890539550],1271⟩ (branch 2575516371679 1 14498385 (tip ⟨2575192152157,1,[20601537217254],0⟩) (leaf 2586677607841 1 6109)) (branch 2604890211139 1 0 (leaf 2593601497153 1 0) (leaf 2604897663811 1 0))) (branch 2710124331007 9 0 (branch 2686930595203 1 0 .x (leaf 2688238313923 2 0)) (.n ⟨2723508641533,7,[1394436424464894],0⟩ (leaf 2714413105153 6 0) (tip ⟨2745536765953,3,[87857176510495],0⟩))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab640 : GoodTree := GoodTree.mk (branch 2905176539521 2 0 (.n ⟨2868837972097,6,[22950703776775,367211260428415],0⟩ (branch 2822683611967 3 627 (branch 2792989900801 4 4041 (tip ⟨2758605087631,6,[353101451216767],4059⟩) (branch 2809783665259 1 0 .x (tip ⟨2814959732131,1,[22519677857044],0⟩))) (branch 2823183804373 3 495 .x (leaf 2851173117943 8 0))) (leaf 2879906349667 9 64708691)) (branch 2954576789503 5 24799045 (branch 2931315703807 12 341 (branch 2912558251889 3 0 (leaf 2905182001537 4 0) (branch 2930448682093 1 0 .x (tip ⟨2931310112767,1,[23450480902134],0⟩))) (branch 2934794259937 4 0 (leaf 2931824788897 2 0) (leaf 2942402801203 1 0))) (.n ⟨2979836405407,7,[381419059892095],631⟩ (branch 2954914955221 3 121061631 .x (leaf 2956556434813 7 633)) (branch 3069193009789 2 0 .x (branch 3093444294613 6 0 .x (leaf 3097908852097 1 0)))))) (by decide +kernel)

private def tab638 : GoodTree := GoodTree.join ⟨2748776710111,13,[351843418894204],35949979861213398091⟩ tab639 tab640 (by decide +kernel)

private def tab636 : GoodTree := GoodTree.join ⟨2374484098249,5,[],365⟩ tab637 tab638 (by decide +kernel)

private def tab632 : GoodTree := GoodTree.join ⟨2198724937891,3,[],229⟩ tab633 tab636 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab643 : GoodTree := GoodTree.mk (branch 3734105907529 1 0 (branch 3510753644227 3 0 (.n ⟨3507142786249,10,[7182628426237951],97477⟩ (branch 3366247726591 8 12264573 (branch 3163907943169 10 837 .x (leaf 3194180595481 1 507)) (branch 3459649161889 6 973 (tip ⟨3400128724579,2,[27201029796631],0⟩) .x)) (.n ⟨3510265885507,5,[449314033344895],383⟩ .x (leaf 3510695599897 3 0))) (branch 3571265304961 6 5390573 (branch 3553089730243 2 0 (branch 3510767140003 4 485 .x (branch 3512685559807 5 0 .x (tip ⟨3539029313569,1,[28312234508550],0⟩))) (leaf 3571254040579 8 2826322291)) (branch 3692542600387 4 0 (branch 3586584641593 1 0 (leaf 3584030596177 2 0) (leaf 3688164573187 1 0)) (tip ⟨3700449843487,13,[7578521279461375],715⟩)))) (branch 4202699486551 2 0 (branch 3746304258127 9 229 (leaf 3745733451673 3 0) (branch 4189715579041 4 64463 (branch 4183265104327 10 0 (leaf 4036205089129 1 0) .x) (branch 4189740595297 3 617301 .x (leaf 4191879561217 1 32247)))) (branch 4260045785251 2 0 (branch 4258964379931 1 0 (branch 4224945601021 3 0 .x (leaf 4258959241633 3 0)) (branch 4259500171681 5 205643 (leaf 4259499997183 8 0) (leaf 4259827400707 2 0))) (branch 4377033339199 1 9894115 (branch 4363119767647 2 0 (branch 4260582400033 2 0 .x (tip ⟨4260590256127,7,[34084722049015],0⟩)) (leaf 4368065679361 3 567151)) (branch 4379381889991 9 1816679989485 (leaf 4378961425609 4 92613) .x))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab644 : GoodTree := GoodTree.mk (.n ⟨4457119608961,2,[35656956871684],0⟩ (.n ⟨4435087555201,16,[145328949008826367],45116269⟩ (branch 4397484213313 8 404433 (branch 4397476016137 11 0 (leaf 4397470847137 10 160859) .x) (branch 4397999325283 2 0 .x (leaf 4418610997249 2 0))) .x) (branch 4602057455521 5 8135771 (.n ⟨4568132560921,4,[146180241949468],0⟩ (branch 4517084984857 1 0 .x (leaf 4567583180227 3 0)) (branch 4580956761487 3 349 (branch 4568208827521 3 45559 (leaf 4568158243969 3 3374951) .x) (leaf 4602044288929 4 52087247))) (branch 4971573127321 2 0 (branch 4646582902243 3 0 (.n ⟨4604044890409,8,[589317745972351],716423517⟩ .x (leaf 4646045294593 2 0)) (branch 4719868542463 6 339779 (branch 4647140270083 4 0 .x (leaf 4717016231113 2 0)) (branch 4871510384147 2 28411 .x (leaf 4969391825161 1 0)))) (.n ⟨5133601226113,4,[164275239235615],0⟩ (branch 4978521407179 3 2291910367 .x (leaf 5046973737859 3 30059)) (branch 5228480373223 11 0 (leaf 5213747130961 1 0) (branch 5373865256521 3 54414943 .x (leaf 5375151568441 1 0))))))) (by decide +kernel)

private def tab642 : GoodTree := GoodTree.join ⟨4397207525377,5,[],331⟩ tab643 tab644 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab646 : GoodTree := GoodTree.mk (branch 5863692392449 2 479 (branch 5446321212781 5 241 (branch 5427842515327 13 29786903074435171 (leaf 5427618187297 2 0) (leaf 5428166099203 4 0)) (branch 5679602231353 1 0 (branch 5471952078577 3 0 (branch 5447006910607 2 2807 (leaf 5446347710407 2 229) .x) (branch 5588834276737 4 5961 (branch 5517195813979 1 0 .x (leaf 5576370107929 2 0)) (branch 5645367215743 6 0 (tip ⟨5629941383167,6,[45039531065335,720632497045374],0⟩) .x))) (.n ⟨5861915754367,7,[46895326034935],0⟩ (branch 5748322938889 2 0 (tip ⟨5747220119551,10,[735644175302524],229⟩) (.n ⟨5755251236797,1,[46042009894375],0⟩ .x (leaf 5824778969353 1 0))) (branch 5862957298753 9 1641 (leaf 5862954240067 1 0) .x)))) (branch 6134587305859 6 1397443284187 (branch 5908754586529 13 64148707 .x (branch 5909147942869 3 52066679 (leaf 5908789635127 8 0) (branch 5937140346259 5 3321 .x (leaf 5959671322027 4 0)))) (branch 6185776266889 2 0 (branch 6182891154049 3 0 (.n ⟨6138354860329,9,[196427355530524,3142837688488447],5719243⟩ .x (leaf 6138530977867 2 255)) (tip ⟨6182891157409,3,[49463129259268],0⟩)) (branch 6723494489521 3 4933 (branch 6186900389821 2 0 (leaf 6186649896463 1 0) (leaf 6327049481089 9 129092819)) (tip ⟨6723500120551,11,[215152003857630],454869749⟩))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab647 : GoodTree := GoodTree.mk (branch 7589297625667 5 0 (.n ⟨7069460330311,17,[56555682642484,3619563689119230],7456239⟩ (.n ⟨7022384606851,2,[56179076854807],0⟩ (branch 6952340088961 1 0 (.n ⟨6797365605001,6,[54378924840007],708725057⟩ (tip ⟨6732438289921,1,[53859506319364],0⟩) (branch 6807460376743 1 0 .x (leaf 6810690594649 3 0))) (branch 7014230177191 3 0 (leaf 6952885005169 5 7661) (branch 7021378329961 3 0 .x (leaf 7022261805049 1 0)))) (branch 7039523493361 1 0 (leaf 7022794939777 6 7848527) (tip ⟨7068208220581,6,[226182663058590],0⟩))) (branch 7328283668479 7 912201 (branch 7086729591169 5 0 (.n ⟨7071650066221,3,[226292802119068],743⟩ .x (leaf 7077548983807 6 597)) (branch 7088561041921 2 0 .x (branch 7179017292529 3 9847373 .x (leaf 7179037831921 3 0)))) (branch 7351880449591 3 229 (leaf 7328292144631 1 0) (branch 7377402413113 4 0 .x (leaf 7476662212711 4 3950587))))) (.n ⟨8530689951631,7,[68245519613047,1091928313808764],0⟩ (branch 8300207033977 10 135677939170848875 .x (.n ⟨8517960082459,6,[68143680659671],0⟩ (branch 8313950836759 2 227689 .x (tip ⟨8404596919399,4,[67236775355190],0⟩)) (branch 8519067627649 4 0 (tip ⟨8518983749761,1,[68151869998087],0⟩) (leaf 8519621031937 1 0)))) (branch 8794949812513 3 0 (branch 8794916266537 2 8027857 (leaf 8794415165467 2 495) (leaf 8794937500003 5 0)) (branch 8794951649443 5 0 .x (leaf 8796067856383 11 4707))))) (by decide +kernel)

private def tab645 : GoodTree := GoodTree.join ⟨6724311723583,6,[],2559⟩ tab646 tab647 (by decide +kernel)

private def tab641 : GoodTree := GoodTree.join ⟨5385437495677,11,[],1405⟩ tab642 tab645 (by decide +kernel)

private def tab631 : GoodTree := GoodTree.join ⟨3126847231741,12,[],0⟩ tab632 tab641 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab651 : GoodTree := GoodTree.mk (branch 10444045287457 1 0 (branch 9311202902527 17 199464042323 (branch 9207268239457 10 35347921 (branch 9202991357953 3 0 (branch 8993274932953 2 0 .x (leaf 9136363469929 2 0)) (leaf 9206948729983 12 453)) (branch 9309784096771 2 0 (branch 9208337432509 1 0 (tip ⟨9207277027261,1,[73658216218084],0⟩) (leaf 9292161740569 4 349)) (leaf 9311202378241 4 1010897))) (branch 9511205076889 3 2233988858198895 (branch 9422008231003 7 1907 .x (leaf 9423716378623 7 0)) (branch 10302085136113 2 0 (branch 9513993136831 4 0 .x (tip ⟨10050184603177,5,[1286423629206654],3291⟩)) (branch 10374493498657 7 47326543 (leaf 10374463816993 7 920097210605) (leaf 10426907615233 1 0))))) (branch 11287355029507 1 0 (.n ⟨10980083887111,10,[1405450737550207],329⟩ (branch 10856582350849 1 0 (leaf 10856341569457 2 0) (tip ⟨10909207568257,1,[87273660546055],0⟩)) (branch 10995106840447 11 0 (leaf 10982209904641 1 12380273) .x)) (branch 11723831508733 8 0 (branch 11403740334079 10 12541725688149 .x (tip ⟨11712229801471,9,[374791353647068],1088947354191041⟩)) (branch 11727408201601 9 881 (.n ⟨11724010710199,6,[1500673370905470],0⟩ .x (leaf 11725175324641 1 3533)) (branch 11767427828353 5 0 (leaf 11739496140121 2 0) (leaf 11817568699009 5 0)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab652 : GoodTree := GoodTree.mk (branch 14257257181417 3 7451721 (.n ⟨14026838581033,7,[7181741353488895],0⟩ (.n ⟨13364078368183,7,[427650507781854],0⟩ (branch 11826225739297 1 0 (leaf 11826225733963 4 29297) (branch 11872405263001 1 0 .x (leaf 11879437664329 2 0))) (branch 13594731210001 5 31051 (leaf 13448543687767 2 881) (branch 13605911081887 1 0 (leaf 13602481713409 3 0) (leaf 13621488772921 2 1247)))) (.n ⟨14138920660621,9,[113111365284967,7239127378237948],0⟩ (branch 14028571148287 12 0 .x (leaf 14042832821761 1 2119)) (branch 14155026660769 3 0 (leaf 14154429890593 7 373) .x))) (branch 16733159671807 12 231 (branch 14801649026209 2 4585 (branch 14494999573693 2 0 (branch 14361955221841 2 4041 .x (leaf 14494917496291 2 5420251)) (branch 14656595278753 5 0 (branch 14588205986749 4 6120697 .x (leaf 14639196692359 5 229)) (leaf 14696032064899 4 744629103))) (branch 14967031228087 8 261718453869 (leaf 14819298365449 7 455) (branch 15028592631529 1 0 .x (leaf 16637966371963 1 0)))) (branch 17226839097187 2 0 (.n ⟨17061379903261,13,[8735426510469631],1053919994343151⟩ (branch 17033864949019 3 0 .x (leaf 17037951250819 2 455)) .x) (branch 17454609760129 4 88325385081 (branch 17452582056031 3 667351 (leaf 17446254252481 1 3827141) (leaf 17454580105471 3 201600925655)) (branch 17517527559967 7 91513819 (leaf 17515355504641 5 637) .x))))) (by decide +kernel)

private def tab650 : GoodTree := GoodTree.join ⟨11817602509441,12,[],4209028057⟩ tab651 tab652 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab655 : GoodTree := GoodTree.mk (branch 17592013553929 5 7356745 (branch 17589988227073 2 0 (branch 17589798978907 5 67312940269 (tip ⟨17588930746369,3,[562845783883807],0⟩) (leaf 17589987184801 1 0)) (leaf 17590038552577 9 60155)) (branch 19951236158281 7 3029 (branch 18414431113609 1 533611 (branch 18272731568737 3 627 (leaf 17670606272377 1 107743) (branch 18316695515101 1 0 .x (leaf 18404859166723 1 0))) (branch 18847467536383 9 30055 (branch 18439133458201 3 7885 .x (tip ⟨18847467536257,2,[150779740290055],0⟩)) .x)) (.n ⟨20877890954083,6,[668092510530654],0⟩ (branch 20553071597953 4 0 (leaf 20533060294273 1 0) (tip ⟨20676150051451,1,[165409200411607],0⟩)) (.n ⟨20890680557569,7,[668501777842207],589⟩ .x (leaf 21713207154817 1 355))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab656 : GoodTree := GoodTree.mk (branch 28277841321241 13 49431397 (branch 23636433630763 1 0 (branch 22578844381411 2 20736587 (.n ⟨21987531425791,6,[175900251406324,2814404022501244],0⟩ (leaf 21987531417601 1 0) (leaf 22302757596697 4 0)) (branch 23424281282737 3 0 (leaf 22940256115201 2 757) (leaf 23632319864833 4 0))) (branch 28086089924611 1 5680329 (branch 24743105257021 2 0 (leaf 24184780480771 1 0) (.n ⟨25311112678177,7,[3239822422806654],0⟩ .x (tip ⟨26929965036031,8,[3447035524611967],64143715⟩))) (branch 28089621929983 8 365 (branch 28086193021057 1 0 .x (leaf 28087804469251 2 0)) (leaf 28158110719549 1 0)))) (branch 28312423890943 11 371 (.n ⟨28310195922049,3,[905926269505564],365⟩ (branch 28308752308981 2 0 .x (leaf 28308806303641 1 0)) (tip ⟨28310276918401,3,[226482215347204],1529⟩)) (branch 28984747067677 1 28573651 (branch 28526333209951 6 383 .x (leaf 28581847653763 1 0)) (branch 29826489046129 5 81107 .x (branch 29903055151861 2 341 .x (leaf 29934100105729 2 0)))))) (by decide +kernel)

private def tab654 : GoodTree := GoodTree.join ⟨21815768113441,4,[],6781⟩ tab655 tab656 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab657 : GoodTree := GoodTree.mk (branch 35184094183423 10 0 (branch 35029562746111 5 143103 (branch 33515777278729 6 0 (branch 33464237671201 1 1501 (branch 33464155087009 2 0 (leaf 33270881938849 1 0) .x) (branch 33511430323447 3 0 .x (leaf 33515681389321 5 30035))) (branch 34899331172773 5 1217 (branch 34071672917641 2 1519 .x (leaf 34892784307081 2 27389)) .x)) (.n ⟨35179957592419,9,[281439660739351,18012138287318527],375879⟩ (branch 35177929621507 3 0 (branch 35177827944451 3 0 (leaf 35088936743041 1 273881) (leaf 35177828976643 1 0)) .x) (leaf 35184036020737 1 0))) (.n ⟨37991745585151,10,[4862943434899324],1511⟩ (branch 37244588468641 10 9453823 (branch 35904375516673 2 0 .x (branch 36545251190593 1 0 .x (leaf 36832342346089 1 39385539))) .x) (branch 41832945557017 13 209151833121571051 (branch 41775705762673 8 0 (tip ⟨39468911172181,1,[315751289377447],0⟩) (tip ⟨41776300687489,6,[1336841621999647],96172999⟩)) (branch 44956731683881 2 0 (branch 43430609682463 8 241 .x (leaf 43975062851581 5 231260864961)) (branch 45436828120633 1 0 .x (leaf 46900967397343 2 0)))))) (by decide +kernel)

private def tab653 : GoodTree := GoodTree.join ⟨33256065990529,8,[],0⟩ tab654 tab657 (by decide +kernel)

private def tab649 : GoodTree := GoodTree.join ⟨17588825891683,6,[],0⟩ tab650 tab653 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab660 : GoodTree := GoodTree.mk (.n ⟨67035452736001,10,[8580537950208127],0⟩ (branch 55697568684913 7 0 (.n ⟨49106838882631,11,[25142701507907068],233278325333⟩ (branch 47261754572803 2 0 .x (leaf 47264594659969 1 0)) (branch 53877229326847 6 5390963 (.n ⟨49462984615549,1,[395703876924388],0⟩ .x (leaf 49656432192853 1 0)) .x)) (branch 56316221055583 3 331 (branch 56114284593151 6 7543 (leaf 56113821497599 1 0) (branch 56178205772929 1 0 .x (tip ⟨56178768737257,1,[449430149898054],0⟩))) (branch 58785216803743 5 0 (leaf 57331367925121 1 0) (branch 59389641924187 3 0 (leaf 58785216853921 1 85310583) .x)))) (branch 70695101013193 5 438999 (.n ⟨69266043279889,1,[554128346239111],0⟩ (leaf 67035580596223 9 0) (branch 70368206127103 8 108993 (branch 70070243389567 8 0 (branch 69806204108803 1 0 .x (leaf 69818436895231 6 1015)) (branch 70359915184837 8 5416305 .x (leaf 70368004933123 1 0))) (leaf 70368542818303 13 3368801))) (branch 75508678186177 1 47101 (branch 73899829094071 3 6363 (branch 73081338746947 1 0 (leaf 71330766981121 1 0) (branch 73090539767809 1 0 .x (leaf 73665131543041 4 6112247))) (tip ⟨74489765263489,4,[595918122107911],229⟩)) (branch 86845480245247 14 823964648293 (branch 79059695735941 4 0 (branch 75974170766719 3 0 .x (leaf 76069828238077 2 0)) (.n ⟨82741916853121,1,[661935334824967],0⟩ .x (leaf 83562081682663 1 0))) (leaf 87427750944283 1 0))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab661 : GoodTree := GoodTree.mk (branch 167124448313377 4 3427 (branch 100077245259007 9 0 (branch 93697838411767 8 2119 (.n ⟨89923858947487,9,[184164063124453375],403026329421⟩ .x (leaf 93685866120787 1 0)) (branch 93790635129313 9 452977389 .x (.n ⟨96745072099327,7,[773960576794614,12383369228713855],0⟩ .x (leaf 98214035622529 2 0)))) (branch 133864483463167 8 0 (.n ⟨112227682743703,4,[3591285847798495],0⟩ (branch 100077436106881 1 0 .x (leaf 107908822167319 2 18758643)) (branch 115959339970171 4 979 .x (leaf 116535346233301 2 0))) (branch 139611305628877 1 425569 (branch 134465814921553 6 0 .x (branch 136322048134171 1 0 .x (leaf 137814441703651 1 0))) (.n ⟨139620731052031,12,[17871453574659964,71485814298639868],0⟩ .x (leaf 147814460622583 3 0))))) (.n ⟨215439850545151,6,[1723518804361204],0⟩ (branch 179849138211481 7 5566177 (branch 172365232177279 6 782691 .x (leaf 179847717894487 3 0)) (branch 193489590618913 4 0 (leaf 183888418355833 1 0) (branch 193490144198653 12 365 .x (leaf 215177975154169 2 0)))) (branch 233354823139453 6 0 (branch 231574141075327 5 0 (leaf 224672043689833 1 0) .x) (branch 242972047121929 3 0 (leaf 240457456282369 4 0) (leaf 242972742272521 3 323))))) (by decide +kernel)

private def tab659 : GoodTree := GoodTree.join ⟨89359080510463,10,[],603⟩ tab660 tab661 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab663 : GoodTree := GoodTree.mk (branch 367774444190689 3 0 (branch 301558905403081 3 0 (branch 297903935051389 5 0 (branch 281474439839743 7 0 (branch 268931467244593 1 0 (leaf 267730554748927 5 9894397) (tip ⟨275578948087939,3,[2204631584703511],2275⟩)) (branch 281529422672089 2 0 .x (tip ⟨295628921245039,5,[37840501919364988],0⟩))) .x) (branch 330988051333633 5 0 (leaf 303933964575049 4 114147) (branch 351362684387551 8 2943 (branch 334451767375837 3 0 .x (leaf 344185790037889 2 0)) .x))) (branch 472703694867073 6 0 (branch 397109598431107 5 591 (branch 375275770655809 6 2379 .x (branch 378160293890047 12 5587831 (tip ⟨376559130581863,7,[192798274857913855],1099⟩) .x)) (branch 430355950307851 9 4859671375773683 .x (.n ⟨430879701090301,6,[3447037608722404],337099⟩ .x (tip ⟨450529768443841,2,[3604238147550727],0⟩)))) (branch 562879086198817 5 329 (branch 494132150066431 5 11870459 (branch 475780640782129 2 0 .x (leaf 478944998774497 2 0)) (tip ⟨558550841556991,9,[4468406732455924],497055685⟩)) (branch 562944433201441 5 0 (leaf 562879086460927 7 603) .x)))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab665 : GoodTree := GoodTree.mk (branch 750411832489183 1 0 (branch 689335999446529 5 16247747 (branch 589318904860681 3 0 (branch 579074986300087 2 0 (tip ⟨573143535250309,1,[4585148282002470],0⟩) .x) (leaf 663962360245537 1 1099)) (branch 703681524404233 4 680590587 (tip ⟨702719840185351,1,[5621758721482804],0⟩) .x)) (.n ⟨1207921240354849,3,[38653479691355164],0⟩ (branch 1075890532841959 3 5513370859 (branch 904890613798921 4 0 (tip ⟨897821461949497,7,[114921147129535615],0⟩) (tip ⟨905995782455329,3,[28991865038570527],0⟩)) (branch 1125897758834689 1 589 (leaf 1125751731273727 1 106444907) (leaf 1182522768620929 7 5042807409585357))) (branch 1473341645654113 3 255 (branch 1470902916634237 3 0 (leaf 1427550747754009 3 0) .x) (branch 1795642923898867 2 0 .x (.n ⟨1894625593872481,3,[15157004750979847],0⟩ .x (leaf 1900812965967049 1 222065)))))) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def tab666 : GoodTree := GoodTree.mk (branch 5354617031297689 2 1271 (branch 4256759367860221 8 52040191070709 (branch 2357061776050459 1 0 (branch 2141848649910271 9 262269432020455 (leaf 2141570819858719 3 0) (branch 2180859973632001 1 0 .x (tip ⟨2183856627617407,8,[279533648335028095],0⟩))) (branch 3591285847797607 4 2243 (branch 2814747618312193 2 0 .x (leaf 3001842725310721 1 0)) (leaf 3619590129469441 2 0))) (branch 4714668591415561 3 0 (branch 4468379961294721 3 121549903705 (leaf 4467863393664991 6 1545192523) (branch 4483784031501721 1 479 .x (leaf 4483939632615559 1 0))) (branch 4862933869700419 3 1241 (leaf 4824951689314177 3 29765) (leaf 5347300853023057 1 0)))) (branch 17871453574659967 6 371 (.n ⟨8513518735720321,2,[68108149885762564],0⟩ (branch 5755172422097767 3 0 (.n ⟨5515687429672801,1,[44125499437382407],0⟩ .x (leaf 5598764506058359 2 0)) (leaf 8513502497472127 3 0)) (branch 11029375991146369 3 880457 (branch 8566348775104999 1 0 .x (leaf 8935726802534659 1 0)) (branch 12709810147893889 2 0 .x (leaf 13927969319947273 1 0)))) (branch 38903240197701433 5 0 (branch 24406286816271103 4 0 .x (leaf 29869417361844481 1 48247)) (branch 67995296022339097 1 0 (leaf 51239549572606081 4 5747925) (.n ⟨184164063124452889,1,[1473312504995623108],0⟩ (leaf 155612960790789223 1 0) (leaf 477910677789594241 1 2887264221)))))) (by decide +kernel)

private def tab664 : GoodTree := GoodTree.join ⟨2128379683930111,7,[17027037471440887],46832828557305⟩ tab665 tab666 (by decide +kernel)

private def tab662 : GoodTree := GoodTree.join ⟨563256119510527,6,[],0⟩ tab663 tab664 (by decide +kernel)

private def tab658 : GoodTree := GoodTree.join ⟨265998745746301,5,[],3785053⟩ tab659 tab662 (by decide +kernel)

private def tab648 : GoodTree := GoodTree.join ⟨47261664444541,7,[],41691⟩ tab649 tab658 (by decide +kernel)

private def tab630 : GoodTree := GoodTree.join ⟨8809224953143,1,[],0⟩ tab631 tab648 (by decide +kernel)

private def tab596 : GoodTree := GoodTree.join ⟨1436805029887,8,[],627⟩ tab597 tab630 (by decide +kernel)

private def tab554 : GoodTree := GoodTree.join ⟨276110502919,15,[2208884023351,2261897239912447],226839774837⟩ tab555 tab596 (by decide +kernel)

private def tab492 : GoodTree := GoodTree.join ⟨81594261523,3,[],757⟩ tab493 tab554 (by decide +kernel)

private def tab408 : GoodTree := GoodTree.join ⟨17842462537,5,[],0⟩ tab409 tab492 (by decide +kernel)

private def tab322 : GoodTree := GoodTree.join ⟨2909996491,11,[93119887708,372479550847],489⟩ tab323 tab408 (by decide +kernel)

private def tab186 : GoodTree := GoodTree.join ⟨541360009,10,[],0⟩ tab187 tab322 (by decide +kernel)

private def tab74 : GoodTree := GoodTree.join ⟨35122807,20,[],19815642644987⟩ tab75 tab186 (by decide +kernel)

private def tab0 : GoodTree := GoodTree.join ⟨1040257,28,[545394262014],64440055⟩ tab1 tab74 (by decide +kernel)

private def pool (w : ℕ) : RowData := tab0.tree.seek w

private theorem pool_valid (w : ℕ) : (pool w).valid = true := tab0.tree.seek_valid w tab0.valid
private theorem root_implies_leaf (dead : Dead 5 15 [5,11,13,17]) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1.H2 := by
  intro P primes included ha below near
  obtain ⟨a,ledger⟩ := ha
  let Q := P \ fixed
  obtain ⟨div,strict,close⟩ := cancel_fixed P included a ledger below near
  have absent : ∀ q ∈ fixed, q ∉ Q := fun q hq h => (Finset.mem_sdiff.mp h).2 hq
  have ps : ∀ q ∈ Q, q.Prime ∧ 3 < q := fun q hq => primes q (Finset.mem_sdiff.mp hq).1
  apply dead Q
  refine ⟨ps, ?_, by decide, ?_, absent, ?_, ⟨a,div⟩, strict, ?_⟩
  · intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide
  · intro q h
    apply absent q
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> decide
  · intro q hq
    obtain ⟨hp,gt⟩ := ps q hq
    have ne : q ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)
    omega
  · change 2^64*36465*(∏ q ∈ Q,q) ≤ (2^64+1)*32768*∏ q ∈ Q,(q+1)
    change 2^256*36465*(∏ q ∈ Q,q) ≤ (2^256+1)*32768*∏ q ∈ Q,(q+1) at close
    change 32768*(∏ q ∈ Q,(q+1)) < 36465*∏ q ∈ Q,q at strict
    omega
private structure Seal where
  N : ℕ
  t : ℕ
  O : List ℕ
  dead : Dead N t O

private def cached (cs : List Seal) (N t : ℕ) (O : List ℕ) : Bool :=
  cs.any (fun c => c.N == N && c.t == t && c.O == O)

private theorem cached_sound (cs : List Seal) (N t : ℕ) (O : List ℕ) :
    cached cs N t O = true → Dead N t O := by
  intro yes
  obtain ⟨c,_,h⟩ := List.any_eq_true.mp yes
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hn,ht⟩,ho⟩ := h
  simpa only [←hn,←ht,←ho] using c.dead

private def pack {N t : ℕ} {O : List ℕ} (h : Dead N t O) : Seal := ⟨N,t,O,h⟩

private theorem replay {N t : ℕ} {O : List ℕ} (cs : List Seal)
    (yes : ordered pool (cached cs) 42 N t O = true) : Dead N t O :=
  ordered_sound pool pool_valid (cached cs) (cached_sound cs) 42 N t O yes

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done0 : Dead 524288 80 [524287,2503,43,13,61,127,541,131071] := replay [] (by decide +kernel)
private def seal0 := pack done0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done1 : Dead 542 41 [541,127,61,13,43,313] := replay [seal0] (by decide +kernel)
private def seal1 := pack done1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done2 : Dead 8192 56 [8191,313,43,13,127,271,487] := replay [] (by decide +kernel)
private def seal2 := pack done2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done3 : Dead 8192 69 [8191,1951,271,79,127,823,5503] := replay [] (by decide +kernel)
private def seal3 := pack done3

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done4 : Dead 10112 62 [10111,541,127,43,61,103,8191] := replay [] (by decide +kernel)
private def seal4 := pack done4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done5 : Dead 8192 55 [8191,103,61,43,79,127,541] := replay [seal4] (by decide +kernel)
private def seal5 := pack done5

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done6 : Dead 272 41 [271,103,61,43,79,127] := replay [seal3,seal5] (by decide +kernel)
private def seal6 := pack done6

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done7 : Dead 272 35 [271,103,61,43,157] := replay [] (by decide +kernel)
private def seal7 := pack done7

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done8 : Dead 131072 81 [131071,8191,487,103,43,67,127,40903] := replay [] (by decide +kernel)
private def seal8 := pack done8

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done9 : Dead 34304 70 [34303,5113,127,43,103,487,8191] := replay [] (by decide +kernel)
private def seal9 := pack done9

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done10 : Dead 2558 47 [2557,487,103,43,67,127] := replay [seal8,seal9] (by decide +kernel)
private def seal10 := pack done10

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done11 : Dead 860 40 [859,127,67,103,487] := replay [] (by decide +kernel)
private def seal11 := pack done11

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done12 : Dead 8192 54 [8191,487,5,43,67,127,823] := replay [] (by decide +kernel)
private def seal12 := pack done12

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done13 : Dead 1048448 104 [1048447,131071,5503,487,5,67,127,823,524287] := replay [] (by decide +kernel)
private def seal13 := pack done13

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done14 : Dead 131072 78 [131071,5503,487,5,67,127,823,8191] := replay [seal13] (by decide +kernel)
private def seal14 := pack done14

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done15 : Dead 488 38 [487,103,5,43,67,127] := replay [seal10,seal11,seal12,seal14] (by decide +kernel)
private def seal15 := pack done15

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done16 : Dead 8192 54 [8191,127,67,43,13,79,1951] := replay [] (by decide +kernel)
private def seal16 := pack done16

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done17 : Dead 2144 41 [2143,79,61,13,43,127] := replay [] (by decide +kernel)
private def seal17 := pack done17

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done18 : Dead 128 36 [127,67,43,13,61,79] := replay [seal16,seal17] (by decide +kernel)
private def seal18 := pack done18

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done19 : Dead 8192 64 [8191,2143,127,43,103,157,3967] := replay [] (by decide +kernel)
private def seal19 := pack done19

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done20 : Dead 2144 44 [2143,127,43,31,103,157] := replay [seal19] (by decide +kernel)
private def seal20 := pack done20

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done21 : Dead 44 22 [43,5,13,17,31] := replay [seal1,seal2,seal6,seal7,seal15,seal18,seal20] (by decide +kernel)
private def seal21 := pack done21

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done22 : Dead 2144 36 [2143,19,13,11,31,127] := replay [] (by decide +kernel)
private def seal22 := pack done22

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done23 : Dead 34304 69 [34303,127,11,19,1663,7933,16381] := replay [] (by decide +kernel)
private def seal23 := pack done23

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done24 : Dead 524288 92 [524287,8191,1663,19,11,31,127,2143,131071] := replay [] (by decide +kernel)
private def seal24 := pack done24

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done25 : Dead 8192 56 [8191,1663,19,11,31,127,2143] := replay [seal24] (by decide +kernel)
private def seal25 := pack done25

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done26 : Dead 8192 49 [8191,127,11,13,19,67,991] := replay [] (by decide +kernel)
private def seal26 := pack done26

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done27 : Dead 572 29 [571,67,31,151] := replay [] (by decide +kernel)
private def seal27 := pack done27

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done28 : Dead 26162 56 [26161,1213,271,11,31,8191] := replay [] (by decide +kernel)
private def seal28 := pack done28

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done29 : Dead 131072 73 [131071,127,31,11,103,271,1213,16381] := replay [] (by decide +kernel)
private def seal29 := pack done29

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done30 : Dead 262112 90 [262111,13183,7933,19,11,127,4327,131071] := replay [] (by decide +kernel)
private def seal30 := pack done30

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done31 : Dead 8192 61 [8191,4327,127,11,19,103,7933] := replay [seal30] (by decide +kernel)
private def seal31 := pack done31

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done32 : Dead 272 36 [271,103,19,11,31,127] := replay [seal28,seal29,seal31] (by decide +kernel)
private def seal32 := pack done32

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done33 : Dead 8192 48 [8191,487,13,11,271,607] := replay [] (by decide +kernel)
private def seal33 := pack done33

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done34 : Dead 131072 71 [131071,8191,11,13,61,4327,19423] := replay [] (by decide +kernel)
private def seal34 := pack done34

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done35 : Dead 608 33 [607,11,13,61,541] := replay [seal34] (by decide +kernel)
private def seal35 := pack done35

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done36 : Dead 62 23 [61,19,17,13,11] := replay [seal33,seal35] (by decide +kernel)
private def seal36 := pack done36

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done37 : Dead 32 22 [31,11,13,17,19] := replay [seal22,seal23,seal25,seal26,seal27,seal32,seal36] (by decide +kernel)
private def seal37 := pack done37

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done38 : Dead 20 17 [19,17,13,11] := replay [seal37] (by decide +kernel)
private def seal38 := pack done38

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem done39 : Dead 5 15 [5,11,13,17] := replay [seal21,seal38] (by decide +kernel)
private def seal39 := pack done39

private theorem no_solution : Dead 5 15 [5,11,13,17] := seal39.dead

end SixFactorGap

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R3_H1_R1_H1_R1.H2 :=
  SixFactorGap.root_implies_leaf SixFactorGap.no_solution
