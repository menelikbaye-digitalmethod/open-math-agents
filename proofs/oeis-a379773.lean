import OMAStatements.S_oeis_a379773
import Mathlib

namespace W379
open OMA.S_oeis_a379773

def h (x : ℕ) : ℕ := min x (x/2+1)

def F (M : Multiset ℕ) : ℕ :=
  (M.prod + (M.map (fun x => h x - 1)).prod) - (M.map (fun x => x - 1)).prod - (M.map h).prod

def ex (k : ℕ) : Multiset ℕ := k.primeFactors.val.map k.factorization

lemma pi_all (s : Finset ℕ) (t : ℕ → Finset ℕ) (Q : ℕ → ℕ → Prop) [∀ p a, Decidable (Q p a)] :
    (s.pi t).filter (fun f => ∀ p (hp : p ∈ s), Q p (f p hp)) = s.pi (fun p => (t p).filter (Q p)) := by
  ext f
  simp only [Finset.mem_filter, Finset.mem_pi]
  exact ⟨fun h p hp => ⟨h.1 p hp, h.2 p hp⟩, fun h => ⟨fun p hp => (h p hp).1, fun p hp => (h p hp).2⟩⟩

lemma incl {α} [DecidableEq α] (S : Finset α) (A B : α → Prop) [DecidablePred A] [DecidablePred B] :
    (S.filter (fun a => ¬ A a ∧ ¬ B a)).card + (S.filter A).card + (S.filter B).card
      = S.card + (S.filter (fun a => A a ∧ B a)).card := by
  simp only [Finset.card_filter, Finset.card_eq_sum_ones S, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases hA : A a <;> by_cases hB : B a <;> simp [hA, hB]

lemma pi_count (s : Finset ℕ) (x : ℕ → ℕ) (hx : ∀ p ∈ s, 1 ≤ x p) :
    ((s.pi (fun p => Finset.range (x p))).filter (fun f =>
      (∃ p, ∃ hp : p ∈ s, f p hp = 0) ∧ (∃ p, ∃ hp : p ∈ s, x p < 2 * f p hp))).card
    = F (s.val.map x) := by
  have key := incl (s.pi (fun p => Finset.range (x p)))
    (fun f => ∀ p (hp : p ∈ s), f p hp ≠ 0) (fun f => ∀ p (hp : p ∈ s), 2 * f p hp ≤ x p)
  have e1 : ((s.pi (fun p => Finset.range (x p))).filter (fun f =>
      (∃ p, ∃ hp : p ∈ s, f p hp = 0) ∧ (∃ p, ∃ hp : p ∈ s, x p < 2 * f p hp)))
      = (s.pi (fun p => Finset.range (x p))).filter (fun f =>
      ¬ (∀ p (hp : p ∈ s), f p hp ≠ 0) ∧ ¬ (∀ p (hp : p ∈ s), 2 * f p hp ≤ x p)) := by
    apply Finset.filter_congr
    intro f _
    simp only [not_forall, not_not, not_le]
  have e2 : (s.pi (fun p => Finset.range (x p))).filter (fun f =>
      (∀ p (hp : p ∈ s), f p hp ≠ 0) ∧ (∀ p (hp : p ∈ s), 2 * f p hp ≤ x p))
      = (s.pi (fun p => Finset.range (x p))).filter (fun f =>
      ∀ p (hp : p ∈ s), f p hp ≠ 0 ∧ 2 * f p hp ≤ x p) := by
    apply Finset.filter_congr
    intro f _
    exact ⟨fun h p hp => ⟨h.1 p hp, h.2 p hp⟩, fun h => ⟨fun p hp => (h p hp).1, fun p hp => (h p hp).2⟩⟩
  rw [← e1, e2, pi_all s _ (fun _ a => a ≠ 0), pi_all s _ (fun p a => 2 * a ≤ x p),
    pi_all s _ (fun p a => a ≠ 0 ∧ 2 * a ≤ x p)] at key
  simp only [Finset.card_pi, Finset.card_range] at key
  have c1 : ∀ p ∈ s, ((Finset.range (x p)).filter (fun a => a ≠ 0)).card = x p - 1 := by
    intro p hp
    have : (Finset.range (x p)).filter (fun a => a ≠ 0) = Finset.Ico 1 (x p) := by
      ext a; simp; omega
    rw [this, Nat.card_Ico]
  have c2 : ∀ p ∈ s, ((Finset.range (x p)).filter (fun a => 2 * a ≤ x p)).card = h (x p) := by
    intro p hp
    have := hx p hp
    have : (Finset.range (x p)).filter (fun a => 2 * a ≤ x p) = Finset.range (h (x p)) := by
      ext a; simp [h]; omega
    rw [this, Finset.card_range]
  have c3 : ∀ p ∈ s, ((Finset.range (x p)).filter (fun a => a ≠ 0 ∧ 2 * a ≤ x p)).card = h (x p) - 1 := by
    intro p hp
    have := hx p hp
    have : (Finset.range (x p)).filter (fun a => a ≠ 0 ∧ 2 * a ≤ x p) = Finset.Ico 1 (h (x p)) := by
      ext a; simp [h]; omega
    rw [this, Nat.card_Ico]
  rw [Finset.prod_congr rfl c1, Finset.prod_congr rfl c2, Finset.prod_congr rfl c3] at key
  unfold F
  simp only [Multiset.map_map, Function.comp_def, Finset.prod_map_val]
  omega

lemma rad_dvd_iff {d m : ℕ} (hm : m ≠ 0) : rad d ∣ m ↔ ∀ p ∈ d.primeFactors, p ∣ m := by
  unfold rad
  constructor
  · intro h p hp
    exact (Finset.dvd_prod_of_mem _ hp).trans h
  · intro h
    exact Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) h

lemma count_eq (k : ℕ) (hk : k ≠ 0) : count k = F (ex k) := by
  set P : ℕ → Prop := fun d => Nat.gcd d (k / d) ≠ 1 ∧ Nat.gcd d (k / d) ≠ d ∧
    Nat.gcd d (k / d) ≠ k / d with hP
  set A : ℕ → Prop := fun d => rad d ∣ k / d with hA
  set B : ℕ → Prop := fun d => rad (k / d) ∣ d with hB
  set T := k.divisors.filter (fun d => P d ∧ A d ∧ ¬ B d) with hT
  have dd : ∀ d ∈ k.divisors, k / (k / d) = d := fun d hd =>
    Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hk
  have md : ∀ d ∈ k.divisors, k / d ∈ k.divisors := fun d hd =>
    Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hk⟩
  have Ps : ∀ d ∈ k.divisors, (P (k/d) ↔ P d) ∧ (A (k/d) ↔ B d) ∧ (B (k/d) ↔ A d) := by
    intro d hd
    simp only [hP, hA, hB, dd d hd, Nat.gcd_comm (k/d) d]
    tauto
  have step1 : count k = T.card := by
    unfold count
    have : (k.divisors.filter (fun d => d < k / d ∧ Nat.gcd d (k / d) ≠ 1 ∧ Nat.gcd d (k / d) ≠ d ∧
      Nat.gcd d (k / d) ≠ k / d ∧
      ((rad d ∣ k / d ∧ ¬ rad (k / d) ∣ d) ∨ (rad (k / d) ∣ d ∧ ¬ rad d ∣ k / d))))
      = k.divisors.filter (fun d => d < k / d ∧ P d ∧ ((A d ∧ ¬ B d) ∨ (B d ∧ ¬ A d))) := by
      apply Finset.filter_congr
      intro d _
      simp only [hP, hA, hB, and_assoc]
    rw [this]
    refine Finset.card_bij' (fun d _ => if A d then d else k / d)
      (fun d _ => if d < k / d then d else k / d) ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter] at hd
      obtain ⟨hd, _, hp, hab⟩ := hd
      rw [hT]
      split_ifs with ha
      · rw [Finset.mem_filter]
        exact ⟨hd, hp, ha, by tauto⟩
      · rw [Finset.mem_filter]
        have := Ps d hd
        exact ⟨md d hd, this.1.2 hp, this.2.1.2 (by tauto), by rw [this.2.2]; exact ha⟩
    · intro d hd
      rw [hT, Finset.mem_filter] at hd
      obtain ⟨hd, hp, ha, hb⟩ := hd
      have hne : d ≠ k / d := by
        intro e
        apply hp.2.1
        rw [← e, Nat.gcd_self]
      rw [Finset.mem_filter]
      split_ifs with hl
      · exact ⟨hd, hl, hp, Or.inl ⟨ha, hb⟩⟩
      · have := Ps d hd
        refine ⟨md d hd, ?_, this.1.2 hp, Or.inr ?_⟩
        · rw [dd d hd]; omega
        · rw [this.2.1, this.2.2]; exact ⟨ha, hb⟩
    · intro d hd
      rw [Finset.mem_filter] at hd
      obtain ⟨hd, hl, hp, hab⟩ := hd
      by_cases ha : A d
      · simp only [if_pos ha, if_pos hl]
      · simp only [if_neg ha, dd d hd]
        rw [if_neg (by omega)]
    · intro d hd
      rw [hT, Finset.mem_filter] at hd
      obtain ⟨hd, hp, ha, hb⟩ := hd
      by_cases hl : d < k / d
      · simp only [if_pos hl, if_pos ha]
      · have hn : ¬ A (k/d) := by rw [(Ps d hd).2.1]; exact hb
        simp only [if_neg hl, if_neg hn, dd d hd]
  rw [step1]
  unfold ex
  rw [← pi_count k.primeFactors k.factorization]
  swap
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hk (Nat.dvd_of_mem_primeFactors hp)
  -- facts on divisors
  have facts : ∀ d ∈ k.divisors, d ≠ 0 ∧ k / d ≠ 0 ∧ (∀ p, d.factorization p ≤ k.factorization p) ∧
      (∀ p, (k/d).factorization p = k.factorization p - d.factorization p) := by
    intro d hd
    have h1 := Nat.dvd_of_mem_divisors hd
    have h0 : d ≠ 0 := fun e => hk (by subst e; exact zero_dvd_iff.1 h1)
    refine ⟨h0, ?_, fun p => (Nat.factorization_le_iff_dvd h0 hk).2 h1 p, fun p => ?_⟩
    · exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) h1) (Nat.pos_of_ne_zero h0)).ne'
    · rw [Nat.factorization_div h1]; rfl
  have memf : ∀ n p : ℕ, n ≠ 0 → p.Prime → (p ∣ n ↔ 0 < n.factorization p) := by
    intro n p hn hp
    exact ⟨fun h => hp.factorization_pos_of_dvd hn h, fun h => Nat.dvd_of_factorization_pos h.ne'⟩
  have Aiff : ∀ d ∈ k.divisors, (A d ↔ ∀ p ∈ k.primeFactors, d.factorization p < k.factorization p) := by
    intro d hd
    obtain ⟨h0, h1, hle, hq⟩ := facts d hd
    simp only [hA]
    rw [rad_dvd_iff h1]
    constructor
    · intro H p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      have kp := (memf k p hk pp).1 (Nat.dvd_of_mem_primeFactors hp)
      by_cases hd0 : d.factorization p = 0
      · omega
      · have := H p (Nat.mem_primeFactors.2 ⟨pp, (memf d p h0 pp).2 (by omega), h0⟩)
        have := (memf _ p h1 pp).1 this
        rw [hq] at this; omega
    · intro H p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      have : p ∈ k.primeFactors := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hk hp
      have := H p this
      rw [memf _ p h1 pp, hq]; omega
  have zero_out : ∀ d ∈ k.divisors, ∀ p, p ∉ k.primeFactors → d.factorization p = 0 := by
    intro d hd p hp
    have := (facts d hd).2.2.1 p
    have : k.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp
    omega
  refine Finset.card_bij (fun d _ => fun p _ => d.factorization p) ?_ ?_ ?_
  · intro d hd
    rw [hT, Finset.mem_filter] at hd
    obtain ⟨hd, hp, ha, hb⟩ := hd
    obtain ⟨h0, h1, hle, hq⟩ := facts d hd
    have ha' := (Aiff d hd).1 ha
    rw [Finset.mem_filter, Finset.mem_pi]
    refine ⟨fun p hp => Finset.mem_range.2 (ha' p hp), ?_, ?_⟩
    · by_contra hc
      apply hb
      simp only [hB]
      rw [rad_dvd_iff h0]
      intro p hp'
      have pp := Nat.prime_of_mem_primeFactors hp'
      have : p ∈ k.primeFactors := Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)) hk hp'
      rw [memf d p h0 pp]
      by_contra h
      exact hc ⟨p, this, by show d.factorization p = 0; omega⟩
    · by_contra hc
      apply hp.2.1
      apply Nat.gcd_eq_left
      rw [← Nat.factorization_le_iff_dvd h0 h1]
      intro p
      rw [hq]
      by_cases hpk : p ∈ k.primeFactors
      · by_contra h
        exact hc ⟨p, hpk, by show k.factorization p < 2 * d.factorization p; omega⟩
      · rw [zero_out d hd p hpk]; omega
  · intro d hd e he hde
    rw [hT, Finset.mem_filter] at hd he
    apply Nat.eq_of_factorization_eq (facts d hd.1).1 (facts e he.1).1
    intro p
    by_cases hpk : p ∈ k.primeFactors
    · exact congrFun (congrFun hde p) hpk
    · rw [zero_out d hd.1 p hpk, zero_out e he.1 p hpk]
  · intro f hf
    rw [Finset.mem_filter, Finset.mem_pi] at hf
    obtain ⟨hf, ⟨p0, hp0, z⟩, ⟨p1, hp1, big⟩⟩ := hf
    let g : ℕ →₀ ℕ := Finsupp.onFinset k.primeFactors
      (fun p => if hp : p ∈ k.primeFactors then f p hp else 0)
      (fun p hp => by
        by_contra h
        exact hp (dif_neg h))
    have gv : ∀ p (hp : p ∈ k.primeFactors), g p = f p hp := fun p hp => by
      simp only [g, Finsupp.onFinset_apply, dif_pos hp]
    have gp : ∀ p ∈ g.support, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finsupp.support_onFinset_subset hp)
    set d := g.prod (fun p e => p ^ e) with hd
    have fd : d.factorization = g := Nat.prod_pow_factorization_eq_self gp
    have d0 : d ≠ 0 := by
      rw [hd]
      exact Finset.prod_ne_zero_iff.2 (fun p hp => pow_ne_zero _ (gp p hp).ne_zero)
    have dk : d ∣ k := by
      rw [← Nat.factorization_le_iff_dvd d0 hk, fd]
      intro p
      by_cases hp : p ∈ k.primeFactors
      · rw [gv p hp]; exact (Finset.mem_range.1 (hf p hp)).le
      · have : g p = 0 := by simp only [g, Finsupp.onFinset_apply, dif_neg hp]
        omega
    have dm : d ∈ k.divisors := Nat.mem_divisors.2 ⟨dk, hk⟩
    obtain ⟨h0, h1, hle, hq⟩ := facts d dm
    have dv : ∀ p (hp : p ∈ k.primeFactors), d.factorization p = f p hp := fun p hp => by
      rw [fd, gv p hp]
    have f1 := dv p1 hp1
    have f0 := dv p0 hp0
    have l1 := Finset.mem_range.1 (hf p1 hp1)
    have pp0 := Nat.prime_of_mem_primeFactors hp0
    have pp1 := Nat.prime_of_mem_primeFactors hp1
    have k0 := (memf k p0 hk pp0).1 (Nat.dvd_of_mem_primeFactors hp0)
    refine ⟨d, ?_, ?_⟩
    swap
    · funext p hp
      exact dv p hp
    rw [hT, Finset.mem_filter]
    refine ⟨dm, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro h
      have a : p1 ∣ d := (memf d p1 h0 pp1).2 (by omega)
      have b : p1 ∣ k / d := (memf _ p1 h1 pp1).2 (by rw [hq]; omega)
      have := Nat.dvd_gcd a b
      rw [h] at this
      exact pp1.not_dvd_one this
    · intro h
      have : d ∣ k / d := by have := Nat.gcd_dvd_right d (k/d); rwa [h] at this
      have := (Nat.factorization_le_iff_dvd h0 h1).2 this p1
      rw [hq] at this; omega
    · intro h
      have : k / d ∣ d := by have := Nat.gcd_dvd_left d (k/d); rwa [h] at this
      have := (Nat.factorization_le_iff_dvd h1 h0).2 this p0
      rw [hq] at this; omega
    · exact (Aiff d dm).2 (fun p hp => by rw [dv p hp]; exact Finset.mem_range.1 (hf p hp))
    · intro h
      simp only [hB] at h
      rw [rad_dvd_iff h0] at h
      have : p0 ∈ (k/d).primeFactors :=
        Nat.mem_primeFactors.2 ⟨pp0, (memf _ p0 h1 pp0).2 (by rw [hq]; omega), h1⟩
      have := (memf d p0 h0 pp0).1 (h p0 this)
      omega

def v (ps es : List ℕ) : ℕ := (List.zipWith (· ^ ·) ps es).prod

lemma v_cons (p x : ℕ) (ps es) : v (p::ps) (x::es) = p^x * v ps es := by simp [v]

lemma ins (a : ℕ) (l : List ℕ) : ∀ ps : List ℕ, ps.Pairwise (· ≤ ·) → (∀ p ∈ ps, 1 ≤ p) → l.length < ps.length →
    v ps (l.orderedInsert (· ≥ ·) a) ≤ v ps (a :: l) := by
  induction l with
  | nil => intros; simp
  | cons b l ih =>
    intro ps hs h1 hl
    match ps, hl with
    | p :: q :: ps, hl =>
      rw [List.orderedInsert_cons]
      split_ifs with hab
      · exact le_rfl
      · have hpq : p ≤ q := (List.pairwise_cons.1 hs).1 q (by simp)
        have := ih (q::ps) (List.pairwise_cons.1 hs).2 (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
          (by simpa using hl)
        rw [v_cons]
        refine (Nat.mul_le_mul_left _ this).trans ?_
        simp only [v_cons, ← mul_assoc]
        apply Nat.mul_le_mul_right
        obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
        rw [pow_add, pow_add, mul_right_comm, ← mul_assoc (p^a)]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpq _)
    | [_], hl => simp at hl
    | [], hl => simp at hl

lemma srt (l : List ℕ) : ∀ ps : List ℕ, ps.Pairwise (· ≤ ·) → (∀ p ∈ ps, 1 ≤ p) → l.length ≤ ps.length →
    v ps (l.insertionSort (· ≥ ·)) ≤ v ps l := by
  induction l with
  | nil => intros; simp
  | cons a l ih =>
    intro ps hs h1 hl
    rw [List.insertionSort_cons]
    refine (ins a _ ps hs h1 (by rw [List.length_insertionSort]; simpa using hl)).trans ?_
    match ps, hl with
    | p :: ps, hl =>
      rw [v_cons, v_cons]
      apply Nat.mul_le_mul_left
      exact ih ps (List.pairwise_cons.1 hs).2 (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
        (by simpa using hl)
    | [], hl => simp at hl

def Good : ℕ → List ℕ → Prop
  | _, [] => True
  | lo, p :: ps => (∀ q : ℕ, q.Prime → lo ≤ q → p ≤ q) ∧ Good (p+1) ps

lemma dom : ∀ (Q : List ℕ) (lo : ℕ) (qs f : List ℕ), Good lo Q → qs.Pairwise (· < ·) →
    (∀ q ∈ qs, q.Prime ∧ lo ≤ q) → qs.length = f.length → v Q f ≤ v qs f := by
  intro Q
  induction Q with
  | nil =>
    intro lo qs f _ _ hq _
    simp only [v, List.zipWith_nil_left, List.prod_nil]
    apply Nat.pos_of_ne_zero
    intro h
    rw [List.prod_eq_zero_iff, List.mem_iff_getElem] at h
    obtain ⟨i, hi, e⟩ := h
    rw [List.getElem_zipWith] at e
    exact pow_ne_zero _ (hq _ (List.getElem_mem _)).1.ne_zero e
  | cons p Q ih =>
    intro lo qs f hg hs hq hl
    match qs, f, hl with
    | [], [], _ => simp [v]
    | q :: qs, x :: f, hl =>
      rw [v_cons, v_cons]
      have h1 := hq q (by simp)
      have hpq := hg.1 q h1.1 h1.2
      refine Nat.mul_le_mul (Nat.pow_le_pow_left hpq _) (ih (p+1) qs f hg.2 (List.pairwise_cons.1 hs).2 ?_ (by simpa using hl))
      intro r hr
      have := (List.pairwise_cons.1 hs).1 r hr
      exact ⟨(hq r (List.mem_cons_of_mem _ hr)).1, by omega⟩

def Q : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37]

lemma goodQ : Good 0 Q := by
  simp only [Q, Good, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro q hq hl
    have := hq.two_le
    by_contra hc
    rw [not_le] at hc
    interval_cases q <;> norm_num at hq

def N : ℕ := 293388480000

def go (T : ℕ → List ℕ → Bool) : List ℕ → ℕ → ℕ → List ℕ → Bool
  | [], _, n, e => T n e
  | p :: ps, b, n, e => T n e && (List.range b).all (fun i =>
      if n * p^(i+1) ≤ N then go T ps (i+1) (n * p^(i+1)) (e ++ [i+1]) else true)

lemma go_spec (T) : ∀ (ps : List ℕ) (b n : ℕ) (e l : List ℕ), go T ps b n e = true →
    (∀ p ∈ ps, 1 ≤ p) → l.length ≤ ps.length → l.Pairwise (· ≥ ·) → (∀ x ∈ l, 1 ≤ x ∧ x ≤ b) →
    n * v ps l ≤ N → T (n * v ps l) (e ++ l) = true := by
  intro ps
  induction ps with
  | nil =>
    intro b n e l h _ hl _ _ _
    have : l = [] := List.length_eq_zero_iff.1 (by simpa using hl)
    subst this
    simpa [go, v] using h
  | cons p ps ih =>
    intro b n e l h h1 hl hs hx hN
    simp only [go, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    match l, hl, hs, hx, hN with
    | [], _, _, _, _ => simpa [v] using h.1
    | x :: l, hl, hs, hx, hN =>
      have hx1 := hx x (by simp)
      obtain ⟨i, rfl⟩ : ∃ i, x = i + 1 := ⟨x - 1, by omega⟩
      have h2 := h.2 i (by omega)
      rw [v_cons, ← mul_assoc] at hN ⊢
      have hv : 1 ≤ v ps l := by
        apply Nat.pos_of_ne_zero
        intro h0
        unfold v at h0
        rw [List.prod_eq_zero_iff, List.mem_iff_getElem] at h0
        obtain ⟨j, hj, e⟩ := h0
        rw [List.getElem_zipWith] at e
        have := h1 _ (List.mem_cons_of_mem p (List.getElem_mem (l := ps) (n := j) (by simp at hj; omega)))
        exact pow_ne_zero _ (by omega) e
      rw [if_pos ((Nat.le_mul_of_pos_right _ hv).trans hN)] at h2
      have := ih (i+1) _ _ l h2 (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) (by simpa using hl)
        (List.pairwise_cons.1 hs).2 (fun y hy => ⟨(hx y (List.mem_cons_of_mem _ hy)).1,
          (List.pairwise_cons.1 hs).1 y hy⟩) hN
      simpa using this

def recs : List (ℕ × List ℕ × ℕ) := [
  (24, [3, 1], 1),
  (96, [5, 1], 2),
  (384, [7, 1], 3),
  (1080, [3, 3, 1], 5),
  (2160, [4, 3, 1], 6),
  (4320, [5, 3, 1], 9),
  (8640, [6, 3, 1], 10),
  (12960, [5, 4, 1], 11),
  (17280, [7, 3, 1], 13),
  (34560, [8, 3, 1], 14),
  (38880, [5, 5, 1], 16),
  (69120, [9, 3, 1], 17),
  (77760, [6, 5, 1], 18),
  (108000, [5, 3, 3], 19),
  (155520, [7, 5, 1], 23),
  (311040, [8, 5, 1], 25),
  (432000, [7, 3, 3], 26),
  (622080, [9, 5, 1], 30),
  (756000, [5, 3, 3, 1], 33),
  (1512000, [6, 3, 3, 1], 38),
  (2268000, [5, 4, 3, 1], 42),
  (3024000, [7, 3, 3, 1], 47),
  (4536000, [6, 4, 3, 1], 48),
  (5292000, [5, 3, 3, 2], 52),
  (6804000, [5, 5, 3, 1], 57),
  (9072000, [7, 4, 3, 1], 60),
  (12096000, [9, 3, 3, 1], 61),
  (13608000, [6, 5, 3, 1], 66),
  (21168000, [7, 3, 3, 2], 73),
  (27216000, [7, 5, 3, 1], 81),
  (47628000, [5, 5, 3, 2], 86),
  (54432000, [8, 5, 3, 1], 90),
  (74088000, [6, 3, 3, 3], 93),
  (81648000, [7, 6, 3, 1], 94),
  (95256000, [6, 5, 3, 2], 98),
  (108864000, [9, 5, 3, 1], 105),
  (148176000, [7, 3, 3, 3], 112),
  (190512000, [7, 5, 3, 2], 120),
  (296352000, [8, 3, 3, 3], 124),
  (333396000, [5, 5, 3, 3], 129),
  (381024000, [8, 5, 3, 2], 132),
  (444528000, [7, 4, 3, 3], 138),
  (592704000, [9, 3, 3, 3], 143),
  (666792000, [6, 5, 3, 3], 148),
  (762048000, [9, 5, 3, 2], 154),
  (1185408000, [10, 3, 3, 3], 155),
  (1333584000, [7, 5, 3, 3], 177),
  (2667168000, [8, 5, 3, 3], 196),
  (4000752000, [7, 6, 3, 3], 203),
  (4889808000, [7, 4, 3, 3, 1], 204),
  (5334336000, [9, 5, 3, 3], 225),
  (9779616000, [8, 4, 3, 3, 1], 228),
  (10668672000, [10, 5, 3, 3], 244),
  (14669424000, [7, 5, 3, 3, 1], 267),
  (17929296000, [7, 3, 3, 3, 2], 269),
  (21337344000, [11, 5, 3, 3], 273),
  (23051952000, [7, 5, 3, 2, 2], 282),
  (29338848000, [8, 5, 3, 3, 1], 300),
  (40340916000, [5, 5, 3, 3, 2], 318),
  (53787888000, [7, 4, 3, 3, 2], 342),
  (58677696000, [9, 5, 3, 3, 1], 345),
  (71717184000, [9, 3, 3, 3, 2], 346),
  (73347120000, [7, 5, 4, 3, 1], 348),
  (80681832000, [6, 5, 3, 3, 2], 370),
  (107575776000, [8, 4, 3, 3, 2], 380),
  (146694240000, [8, 5, 4, 3, 1], 390),
  (161363664000, [7, 5, 3, 3, 2], 444),
  (293388480000, [9, 5, 4, 3, 1], 450)]

def T (n : ℕ) (e : List ℕ) : Bool :=
  if 2 ≤ e.length ∧ 3 ≤ e.headI then
    recs.all (fun r => decide (r.1 ≤ n) || decide (F (e : Multiset ℕ) < r.2.2))
  else true

set_option maxRecDepth 100000 in
lemma checked : go T Q 40 1 [] = true := by decide +kernel

def okr (r : ℕ × List ℕ × ℕ) : Bool :=
  decide (r.1 = v Q r.2.1 ∧ r.2.1.length ≤ Q.length ∧ 2 ≤ r.2.1.length ∧ 3 ≤ r.2.1.headI ∧
    (∀ x ∈ r.2.1, 0 < x) ∧ F (r.2.1 : Multiset ℕ) = r.2.2 ∧ 0 < r.2.2 ∧ r.1 ≤ N)

set_option maxRecDepth 100000 in
lemma okrecs : recs.all okr = true := by decide +kernel

lemma vfac : ∀ (ps es : List ℕ), ps.Nodup → (∀ p ∈ ps, p.Prime) → es.length ≤ ps.length → (∀ x ∈ es, 0 < x) →
    v ps es ≠ 0 ∧ (v ps es).primeFactors ⊆ ps.toFinset ∧ ex (v ps es) = (es : Multiset ℕ) := by
  intro ps es
  induction es generalizing ps with
  | nil => intros; simp [v, ex]
  | cons x es ih =>
    intro hn hp hl hx
    match ps, hl with
    | [], hl => simp at hl
    | p :: ps, hl =>
      obtain ⟨h0, hs, he⟩ := ih ps (List.nodup_cons.1 hn).2 (fun q hq => hp q (List.mem_cons_of_mem _ hq))
        (by simpa using hl) (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      have pp := hp p (by simp)
      have xp := hx x (by simp)
      have hpn : p ∉ (v ps es).primeFactors := fun h =>
        (List.nodup_cons.1 hn).1 (List.mem_toFinset.1 (hs h))
      have px : p^x ≠ 0 := pow_ne_zero _ pp.ne_zero
      have pf : (p^x * v ps es).primeFactors = insert p (v ps es).primeFactors := by
        rw [Nat.primeFactors_mul px h0, Nat.primeFactors_prime_pow xp.ne' pp, Finset.insert_eq]
      have fz : (v ps es).factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hpn
      have fa : ∀ q, (p^x * v ps es).factorization q
          = (if p = q then x else 0) + (v ps es).factorization q := by
        intro q
        rw [Nat.factorization_mul px h0, Finsupp.add_apply, pp.factorization_pow, Finsupp.single_apply]
      rw [v_cons]
      refine ⟨mul_ne_zero px h0, ?_, ?_⟩
      · rw [pf, List.toFinset_cons]
        exact Finset.insert_subset_insert _ hs
      · unfold ex at he ⊢
        rw [pf, Finset.insert_val_of_notMem hpn, Multiset.map_cons, fa p, if_pos rfl, fz, add_zero,
          ← Multiset.cons_coe, ← he]
        congr 1
        apply Multiset.map_congr rfl
        intro q hq
        have : p ≠ q := fun e => hpn (e ▸ hq)
        rw [fa q, if_neg this, zero_add]

lemma Qnodup : Q.Nodup := by decide
lemma Qprime : ∀ p ∈ Q, p.Prime := by
  intro p hp
  simp only [Q, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
lemma Qsorted : Q.Pairwise (· ≤ ·) := by decide
lemma Qpos : ∀ p ∈ Q, 1 ≤ p := by decide

lemma rec_ok (r) (hr : r ∈ recs) : IsRecord r.1 := by
  have h := List.all_eq_true.1 okrecs r hr
  unfold okr at h
  obtain ⟨hv, hl, h2, h3, hpos, hF, hc, hN⟩ := of_decide_eq_true h
  obtain ⟨v0, _, he⟩ := vfac Q r.2.1 Qnodup Qprime hl hpos
  rw [← hv] at v0 he
  have cnt : count r.1 = r.2.2 := by rw [count_eq _ v0, he, hF]
  refine ⟨⟨?_, 2, by norm_num, ?_⟩, ?_⟩
  · rw [isPrimePow_iff_card_primeFactors_eq_one]
    have := congrArg Multiset.card he
    simp only [ex, Multiset.card_map, Finset.card_val, Multiset.coe_card] at this
    omega
  · rw [hv]
    match hh : r.2.1, h2, h3 with
    | x :: l, _, h3 =>
      rw [show Q = 2 :: Q.tail from rfl, v_cons]
      exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by simpa using h3)) _
    | [], h2, _ => simp at h2
  · intro j hj hA
    rw [cnt]
    by_cases j0 : j = 0
    · subst j0
      simpa [count] using hc
    set qs := j.primeFactors.sort (· ≤ ·) with hqs
    set f := qs.map j.factorization with hf
    have qn : qs.Nodup := Finset.sort_nodup _ _
    have qm : ∀ q, q ∈ qs ↔ q ∈ j.primeFactors := fun q => Finset.mem_sort _
    have qlt : qs.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
    have hfm : (f : Multiset ℕ) = ex j := by
      rw [hf, ← Multiset.map_coe, hqs, Finset.sort_eq]; rfl
    have fpos : ∀ x ∈ f, 0 < x := by
      intro x hx
      rw [hf, List.mem_map] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      rw [qm] at hq
      exact (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd j0 (Nat.dvd_of_mem_primeFactors hq)
    have hj' : v qs f = j := by
      have : v qs f = ∏ p ∈ j.primeFactors, p ^ j.factorization p := by
        have e : v qs f = (qs.map (fun p => p ^ j.factorization p)).prod := by
          unfold v
          rw [hf, List.zipWith_map_right, List.zipWith_self]
        rw [e, ← List.prod_toFinset _ qn, hqs, Finset.sort_toFinset]
      rw [this]
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self j0]
      rw [Finsupp.prod, Nat.support_factorization]
    have d1 : v Q f ≤ j := hj' ▸ dom Q 0 qs f goodQ qlt
      (fun q hq => ⟨Nat.prime_of_mem_primeFactors ((qm q).1 hq), Nat.zero_le _⟩) (by simp [hf])
    have flen : f.length ≤ Q.length := by
      by_contra hc'
      have : Q.prod ≤ v Q f := by
        have key : ∀ (a b : List ℕ), a.length ≤ b.length → (∀ p ∈ a, 1 ≤ p) → (∀ x ∈ b, 0 < x) →
            a.prod ≤ v a b := by
          intro a
          induction a with
          | nil => intros; simp [v]
          | cons p a ih =>
            intro b hl h1 h2
            match b, hl with
            | y :: b, hl =>
              rw [v_cons, List.prod_cons]
              exact Nat.mul_le_mul (Nat.le_self_pow (h2 y (by simp)).ne' _)
                (ih b (by simpa using hl) (fun q hq => h1 q (List.mem_cons_of_mem _ hq))
                  (fun z hz => h2 z (List.mem_cons_of_mem _ hz)))
            | [], hl => simp at hl
        exact key Q f (by omega) Qpos fpos
      have : N < Q.prod := by decide
      omega
    set g := f.insertionSort (· ≥ ·) with hg
    have gperm : g.Perm f := List.perm_insertionSort _ _
    have gs : g.Pairwise (· ≥ ·) := List.pairwise_insertionSort _ _
    have gle : v Q g ≤ j := (srt f Q Qsorted Qpos flen).trans d1
    have glen : g.length ≤ Q.length := by rw [gperm.length_eq]; exact flen
    have gpos : ∀ x ∈ g, 0 < x := fun x hx => fpos x (gperm.mem_iff.1 hx)
    have gN : v Q g ≤ N := by omega
    have gx : ∀ x ∈ g, 1 ≤ x ∧ x ≤ 40 := by
      intro x hx
      refine ⟨gpos x hx, ?_⟩
      have gv := (vfac Q g Qnodup Qprime glen gpos).1
      have : 2^x ≤ v Q g := by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
        have hiQ : i < Q.length := by omega
        have m : Q[i] ^ g[i] ∈ List.zipWith (· ^ ·) Q g := by
          rw [List.mem_iff_getElem]
          exact ⟨i, by simp; omega, by simp⟩
        exact (Nat.pow_le_pow_left (Qprime _ (List.getElem_mem _)).two_le _).trans
          (Nat.le_of_dvd (Nat.pos_of_ne_zero gv) (List.dvd_prod m))
      by_contra h40
      have : 2^40 ≤ 2^x := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : N < 2^40 := by decide
      omega
    have res := go_spec T Q 40 1 [] g checked Qpos glen gs gx (by omega)
    rw [one_mul, List.nil_append] at res
    have glen2 : 2 ≤ g.length := by
      rw [gperm.length_eq, hf, List.length_map, hqs, Finset.length_sort]
      have a : j.primeFactors.card ≠ 1 := fun e => hA.1 (isPrimePow_iff_card_primeFactors_eq_one.2 e)
      have b : j.primeFactors.card ≠ 0 := by
        intro e
        rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at e
        rcases e with e | e
        · exact j0 e
        obtain ⟨m, m1, md⟩ := hA.2
        rw [e, Nat.dvd_one] at md
        have := Nat.pow_lt_pow_left m1 (n := 3) (by norm_num)
        omega
      omega
    have ghead : 3 ≤ g.headI := by
      obtain ⟨m, m1, md⟩ := hA.2
      obtain ⟨p, pp, pm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
      have p3 : p^3 ∣ j := (pow_dvd_pow_of_dvd pm 3).trans md
      have hf3 : 3 ≤ j.factorization p := (pp.pow_dvd_iff_le_factorization j0).1 p3
      have : j.factorization p ∈ g := by
        rw [gperm.mem_iff, hf, List.mem_map]
        exact ⟨p, (qm p).2 (Nat.mem_primeFactors.2 ⟨pp, (dvd_pow_self p (by norm_num)).trans p3, j0⟩), rfl⟩
      match hgg : g, this with
      | y :: l, this =>
        rcases List.mem_cons.1 this with e | e
        · simp; omega
        · have gs' : (y :: l).Pairwise (· ≥ ·) := gs
          have := (List.pairwise_cons.1 gs').1 _ e
          simp; omega
    unfold T at res
    rw [if_pos ⟨glen2, ghead⟩] at res
    have := List.all_eq_true.1 res r hr
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at this
    rcases this with h | h
    · omega
    · rwa [count_eq j j0, ← hfm, ← Multiset.coe_eq_coe.2 gperm]

lemma zero_rec : IsRecord 0 :=
  ⟨⟨not_isPrimePow_zero, 2, by norm_num, dvd_zero _⟩, fun j hj => absurd hj (Nat.not_lt_zero _)⟩

end W379

open OMA.S_oeis_a379773 W379 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a379773.main) := by
  intro H
  classical
  have mem : ∃ r ∈ recs, r.1 = N ∧ r.2.1 = [9,5,4,3,1] := by decide +kernel
  obtain ⟨r, hr, rN, re⟩ := mem
  have recN : IsRecord N := rN ▸ rec_ok r hr
  set L := (recs.map Prod.fst).filter (fun k => decide (k < N)) with hL
  have Ln : (0 :: L).Nodup := by decide +kernel
  have Ll : 67 ≤ (0 :: L).length := by decide +kernel
  have cnt : 67 ≤ Nat.count IsRecord N := by
    rw [Nat.count_eq_card_filter_range]
    refine Ll.trans ?_
    rw [← List.toFinset_card_of_nodup Ln]
    apply Finset.card_le_card
    intro k hk
    rw [List.mem_toFinset, List.mem_cons] at hk
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hk with rfl | hk
    · exact ⟨by decide, zero_rec⟩
    · rw [hL, List.mem_filter, List.mem_map] at hk
      obtain ⟨⟨s, hs, rfl⟩, h⟩ := hk
      exact ⟨of_decide_eq_true h, rec_ok s hs⟩
  have h := H (Nat.count IsRecord N + 1) (by omega)
  have : a (Nat.count IsRecord N + 1) = N := by
    unfold a
    rw [Nat.add_sub_cancel]
    exact Nat.nth_count recN
  rw [this] at h
  have d11 := h.2.2 11 (by norm_num) (by decide +kernel)
  exact absurd d11 (by decide +kernel)
