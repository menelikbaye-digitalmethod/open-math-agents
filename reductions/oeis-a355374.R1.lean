import OMAStatements.S_oeis_a355374

/-!
The greedy permutation conjecture follows from two independent prime counting
estimates. We prove H1 from Mathlib’s Chebyshev bound. H2 is a consequence of Theorem 1.1 of
Drmota, Mauduit and Rivat, *Primes with an average sum of digits*, Compositio
Math. 145 (2009), DOI 10.1112/S0010437X08003898. At base 2 and x = 4^k the
theorem gives a relative frequency asymptotic to 1/√(πk) for digit sum k.

To force infinitely many visits to weight one, assume instead there is a
last such visit. A large weight k then has the unused legal successor 2^k,
so the weight cannot increase while above a fixed cutoff. A recurrent small
class r supplies every prime power p^r. Its different departures give
different low-weight returns. H1 supplies more departures below 2^L than
there are low-weight returns below the same bound.

Once every prime occurs, H1 and H2 give more than 2^k visits to each large
weight k. Every eligible value at most 2^k must occur. Large binary shifts
of a fixed odd value have steadily increasing divisor counts and unchanged
weight, yielding recurrence of each prescribed positive weight. The
least-unused rule then exhausts each divisor-count class.
-/

namespace OMA.R_oeis_a355374_R1

open OMA.S_oeis_a355374

/-- A lower bound on the unrestricted count of primes up to 4^k. -/
def H1 : Prop := ∃ K : ℕ, ∀ k ≥ K,
  (2*k+1)*2^k < ((Finset.Icc 1 (4^k)).filter Nat.Prime).card

/-- A weak central digit-sum estimate relative to the number of primes up to 4^k. -/
def H2 : Prop := ∃ K : ℕ, ∀ k ≥ K,
  ((Finset.Icc 1 (4^k)).filter Nat.Prime).card ≤
    (2*k+1)*((Finset.Icc 1 (4^k)).filter (fun p => Nat.Prime p ∧ (Nat.digits 2 p).sum = k)).card

lemma many_central_primes (h₁ : H1) (h₂ : H2) :
    ∃ K : ℕ, ∀ k ≥ K, ∃ F : Finset ℕ, 2^k < F.card ∧
      ∀ p ∈ F, Nat.Prime p ∧ (Nat.digits 2 p).sum = k := by
  obtain ⟨A,hA⟩ := h₁
  obtain ⟨B,hB⟩ := h₂
  refine ⟨max A B, ?_⟩
  intro k hk
  refine ⟨_, Nat.lt_of_mul_lt_mul_left ((hA k ((le_max_left A B).trans hk)).trans_le
    (hB k ((le_max_right A B).trans hk))), ?_⟩
  intro p hp
  exact (Finset.mem_filter.mp hp).2

lemma binary_weight_pos {b : ℕ} (hb : 0 < b) : 0 < (Nat.digits 2 b).sum := by
  have hne := Nat.digits_ne_nil_iff_ne_zero (b := 2) |>.mpr hb.ne'
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hb.ne'))
    (List.le_sum_of_mem (List.getLast_mem hne))

lemma next_spec (l : List ℕ) (hl : 0 < l.headD 0) :
    0 < OMA.S_oeis_a355374.next l ∧ OMA.S_oeis_a355374.next l ∉ l ∧
      (OMA.S_oeis_a355374.next l).properDivisors.card = (Nat.digits 2 (l.headD 0)).sum := by
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ l ∧ m.properDivisors.card = (Nat.digits 2 (l.headD 0)).sum})
  let w := (Nat.digits 2 (l.headD 0)).sum
  have hw : 0 < w := binary_weight_pos hl
  obtain ⟨p, hpbound, hp⟩ := Nat.exists_infinite_primes (l.sum+1)
  refine ⟨p^w, Nat.pow_pos hp.pos, ?_, ?_⟩
  · intro hmem
    have hs : p ^ w ≤ l.sum := List.le_sum_of_mem hmem
    have hpow : p ≤ p ^ w := by simpa using (Nat.pow_le_pow_right hp.pos (show 1 ≤ w from hw))
    omega
  · simp [Nat.properDivisors_prime_pow hp, w]

lemma terms_length (n : ℕ) : (terms n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

lemma a_succ_head (n : ℕ) : a (n+1) = (terms n).headD 0 := by
  unfold a
  simp only [Nat.add_sub_cancel]
  rw [List.getD_eq_getElem _ _ (by simp [terms_length]), List.getElem_reverse]
  have hi : (terms (n+1)).length - 1 - n = 1 := by rw [terms_length]; omega
  cases n with
  | zero => rfl
  | succ n => simp [terms_length, terms] at *

lemma a_succ_succ (n : ℕ) : a (n+2) = OMA.S_oeis_a355374.next (terms n) := by
  rw [a_succ_head (n+1)]; rfl

lemma terms_head_pos (n : ℕ) : 0 < (terms n).headD 0 := by
  induction n with
  | zero => decide
  | succ n ih => exact (next_spec _ ih).1

lemma a_succ_pos (n : ℕ) : 0 < a (n+1) := by rw [a_succ_head]; exact terms_head_pos n

lemma mem_terms_iff (v n : ℕ) : v ∈ terms n ↔ ∃ i ≤ n, v = a (i+1) := by
  induction n with
  | zero => simp [terms, show a 1 = 1 from rfl]
  | succ n ih =>
    rw [terms, List.mem_cons, ← a_succ_succ, ih]
    constructor
    · rintro (h | ⟨i,hi,h⟩)
      · exact ⟨n+1, le_rfl, h⟩
      · exact ⟨i, hi.trans (Nat.le_succ _), h⟩
    · rintro ⟨i, hi, rfl⟩
      rcases (Nat.le_succ_iff.mp hi) with hi | hi
      · exact Or.inr ⟨_, hi, rfl⟩
      · exact Or.inl (by rw [hi])

lemma a_mem_terms (i n : ℕ) (hi : i ≤ n) : a (i+1) ∈ terms n := (mem_terms_iff _ _).mpr ⟨i,hi,rfl⟩

lemma a_injOn : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  have hd (i j : ℕ) (hij : i < j) : a (i+1) ≠ a (j+1) := by
    cases j with
    | zero => omega
    | succ j =>
      rw [a_succ_succ]
      intro he
      exact (next_spec _ (terms_head_pos j)).2.1 (he ▸ a_mem_terms i j (by omega))
  intro k hk l hl he
  change 1 ≤ k at hk
  change 1 ≤ l at hl
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hd _ _ h he)
  · rw [h]
  · exact False.elim (hd _ _ h he.symm)

lemma a_greedy_le (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hnew : ∀ i, 0 < i → i ≤ n → a i ≠ m)
    (hmatch : m.properDivisors.card = (Nat.digits 2 (a n)).sum) : a (n+1) ≤ m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [a_succ_succ]
  apply Nat.sInf_le
  refine ⟨hm, ?_, ?_⟩
  · intro h
    obtain ⟨i, hi, he⟩ := (mem_terms_iff _ _).mp h
    exact hnew _ (by omega) (by omega) he.symm
  · simpa only [a_succ_head] using hmatch

lemma a_divisor_count (n : ℕ) : (a (n+2)).properDivisors.card = (Nat.digits 2 (a (n+1))).sum := by
  rw [a_succ_succ, a_succ_head]
  exact (next_spec _ (terms_head_pos n)).2.2

theorem greedy_exhaustion (a weight typ : ℕ → ℕ)
    (hinj : Set.InjOn a {i : ℕ | 1 ≤ i})
    (hmin : ∀ n m : ℕ, 0 < n → 0 < m → (∀ i, 0 < i → i ≤ n → a i ≠ m) →
        typ m = weight (a n) → a (n+1) ≤ m)
    (m : ℕ) (hm : 0 < m)
    (frequent : ∀ B : ℕ, ∃ n ≥ B, weight (a n) = typ m) :
    ∃ i : ℕ, 0 < i ∧ a i = m := by
  by_contra! hmiss
  have hf : Function.Injective (fun i : ℕ => a (i+1)) := by
    intro i j hij
    exact Nat.succ.inj (hinj (Nat.succ_pos i) (Nat.succ_pos j) hij)
  obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp
    ((Filter.tendsto_atTop.mp hf.nat_tendsto_atTop) (m+1))
  obtain ⟨n,hn,he⟩ := frequent (b+1)
  have hl := hmin n m (by omega) hm (fun i hi _ => hmiss i hi) he.symm
  have hup := hb n (by omega)
  omega

lemma finite_visits_force_value (m : ℕ) (hm : 0 < m) (F : Finset ℕ) (hcard : m < F.card)
    (hw : ∀ v ∈ F, (Nat.digits 2 v).sum = m.properDivisors.card)
    (hv : ∀ v ∈ F, ∃ i : ℕ, 0 < i ∧ a i = v) : ∃ i : ℕ, 0 < i ∧ a i = m := by
  classical
  by_contra! habsent
  let idx (v : ℕ) := if h : v ∈ F then (hv v h).choose else 1
  have hidx (v : ℕ) (h : v ∈ F) : 0 < idx v ∧ a (idx v) = v := by
    simpa only [idx, dif_pos h] using (hv v h).choose_spec
  let f (v : ℕ) := a (idx v + 1)
  have hmaps : Set.MapsTo f F (Finset.Icc 1 m) := by
    intro v hvF
    obtain ⟨hi, he⟩ := hidx v hvF
    apply Finset.mem_Icc.mpr
    refine ⟨a_succ_pos _, a_greedy_le (idx v) m hi hm (fun i hpos _ => habsent i hpos) ?_⟩
    rw [he, hw v hvF]
  have hinj : Set.InjOn f F := by
    intro v hv w hw heq
    have hidxeq := a_injOn (show (idx v+1) ∈ {i : ℕ | 1 ≤ i} by simp)
      (show (idx w+1) ∈ {i : ℕ | 1 ≤ i} by simp) heq
    have eqv : idx v = idx w := by omega
    exact (hidx v hv).2.symm.trans ((congrArg a eqv).trans (hidx w hw).2)
  have hle := Finset.card_le_card_of_injOn f hmaps hinj
  simp only [Nat.card_Icc] at hle
  omega

lemma recurring_prime_power_departures (r : ℕ)
    (hr : ∀ N, ∃ n ≥ N, (Nat.digits 2 (a (n+1))).sum = r)
    (p : ℕ) (hp : p.Prime) :
    ∃ n, (Nat.digits 2 (a (n+1))).sum = r ∧ a (n+2) = p^r := by
  obtain ⟨n, _, hn⟩ := hr 0
  have hrpos : 0 < r := hn ▸ (binary_weight_pos (a_succ_pos n))
  have htyp : (p^r).properDivisors.card = r := by simp [Nat.properDivisors_prime_pow hp]
  obtain ⟨i,hi,he⟩ := greedy_exhaustion a (fun x => (Nat.digits 2 x).sum)
    (fun x => x.properDivisors.card) a_injOn a_greedy_le (p^r) (Nat.pow_pos hp.pos)
    (by
      intro N
      obtain ⟨j,hj,hj'⟩ := hr N
      exact ⟨j+1, by omega, hj'.trans htyp.symm⟩)
  have hgt : 1 < p^r := one_lt_pow' hp.one_lt hrpos.ne'
  have hi2 : 2 ≤ i := by
    by_contra! hh
    have ho : i = 1 := by omega
    rw [ho, show a 1 = 1 from rfl] at he
    omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi2
  have hi' : i = j + 2 := by omega
  rw [hi'] at he
  exact ⟨j, (a_divisor_count j).symm.trans ((congrArg (fun x : ℕ => x.properDivisors.card) he).trans htyp), he⟩

lemma weight_two_pow (L : ℕ) : (Nat.digits 2 (2^L)).sum = 1 := by
  have h := Nat.digits_base_pow_mul (b := 2) (k := L) (m := 1) (by decide) (by decide)
  simp only [mul_one] at h
  rw [h, List.sum_append_nat]
  simp

lemma weight_le_of_le_two_pow (x L : ℕ) (hpos : 0 < L) (hbound : x ≤ 2^L) :
    (Nat.digits 2 x).sum ≤ L := by
  rcases hbound.lt_or_eq with h | rfl
  · have hl : (Nat.digits 2 x).length ≤ L := (Nat.digits_length_le_iff (by decide : 1 < 2) x).mpr h
    have aux (s : List ℕ) (hs : ∀ a ∈ s, a < 2) : s.sum ≤ s.length := by
      induction s with
      | nil => simp
      | cons a t ih =>
        have h₁ := hs a (by simp)
        have h₂ := ih (fun b hb => hs b (by simp [hb]))
        simp only [List.sum_cons, List.length_cons]
        omega
    exact (aux _ (fun _ hd => Nat.digits_lt_base (by decide) hd)).trans hl
  · rw [weight_two_pow]
    omega

lemma cutoff_if_weight_one_finite
    (h : ∃ N, ∀ i ≥ N, (Nat.digits 2 (a (i+1))).sum ≠ 1) :
    ∃ B, ∀ i, B < (Nat.digits 2 (a (i+1))).sum →
      a (i+2) ≤ 2 ^ (Nat.digits 2 (a (i+1))).sum := by
  obtain ⟨N,hN⟩ := h
  let B := ∑ j ∈ Finset.range N, a (j+1)
  refine ⟨B, ?_⟩
  intro i hi
  let k := (Nat.digits 2 (a (i+1))).sum
  apply a_greedy_le (i+1) (2^k) (by omega) (by positivity)
  · intro j hj _ he
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    by_cases ht : t < N
    · have hB : a (t+1) ≤ B := Finset.single_le_sum (f := fun j => a (j+1))
        (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr ht)
      have hk : B < k := hi
      have hE : a (t+1) = 2^k := he
      exact (not_lt_of_ge hB) (hE ▸ hk.trans k.lt_two_pow_self)
    · apply hN t (by omega)
      rw [he, weight_two_pow]
  · simp [k, Nat.properDivisors_prime_pow Nat.prime_two]

namespace BucketWalk

theorem eventual_avoid_range (v : ℕ → ℕ)
    (h : ∀ r, ∃ N, ∀ n ≥ N, v n ≠ r) (B : ℕ) : ∃ N, ∀ n ≥ N, B < v n := by
  induction B with
  | zero =>
    obtain ⟨N, hN⟩ := h 0
    exact ⟨N, fun n hn => Nat.pos_of_ne_zero (hN n hn)⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := h (B + 1)
    refine ⟨max N M, fun n hn => ?_⟩
    have := hN n ((le_max_left ..).trans hn)
    have := hM n ((le_max_right ..).trans hn)
    omega

theorem recurrent_of_descent_above (v : ℕ → ℕ) (B : ℕ)
    (h : ∀ n, B < v n → v (n + 1) ≤ v n) : ∃ r, ∀ N, ∃ n ≥ N, v n = r := by
  by_contra! hnone
  obtain ⟨N, hN⟩ := eventual_avoid_range v hnone B
  have hdown (t : ℕ) : v (N+t) ≤ v N := by
    induction t with
    | zero => simp
    | succ t ih => exact (h (N+t) (hN _ (Nat.le_add_right ..))).trans ih
  obtain ⟨M, hM⟩ := eventual_avoid_range v hnone (v N)
  exact (hM (N+M) (Nat.le_add_left ..)).not_ge (hdown M)

theorem return_spec (v : ℕ → ℕ) (B : ℕ) (h : ∀ N, ∃ j ≥ N, v j ≤ B) (n : ℕ) :
    n < (Nat.find (h (n+1))) ∧ v ((Nat.find (h (n+1)))) ≤ B := Nat.find_spec (h (n+1))

theorem return_injective_on_small (v : ℕ → ℕ) (B : ℕ) (h : ∀ N, ∃ j ≥ N, v j ≤ B) :
    Set.InjOn (fun n => Nat.find (h (n+1))) {n | v n ≤ B} := by
  have hlt {i j : ℕ} (hij : i < j) (hj : v j ≤ B) :
      (Nat.find (h (i+1))) < (Nat.find (h (j+1))) :=
    lt_of_le_of_lt (Nat.find_min' (h (i+1)) ⟨hij, hj⟩) (return_spec v B h j).1
  intro i hi j hj he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (ne_of_lt (hlt hij hj) he).elim
  · exact hij
  · exact (ne_of_lt (hlt hij hi) he.symm).elim

theorem return_value_bounded (f w : ℕ → ℕ) (B : ℕ)
    (h : ∀ N, ∃ j ≥ N, w (f j) ≤ B)
    (hcap : ∀ n, B < w (f n) → f (n+1) ≤ 2 ^ w (f n))
    (hweight : ∀ x L, 0 < L → x ≤ 2 ^ L → w x ≤ L)
    (n L : ℕ) (hL : 0 < L) (hfirst : f (n+1) ≤ 2^L) :
    f ((Nat.find (h (n+1)))) ≤ 2^L := by
  let R := (Nat.find (h (n+1)))
  have hR : n < R := (return_spec (w ∘ f) B h n).1
  have hbound : ∀ t, n + 1 + t ≤ R → f (n+1+t) ≤ 2^L := by
    intro t
    induction t with
    | zero => simpa using fun _ : n+1 ≤ R => hfirst
    | succ t ih =>
      intro ht
      have hlt : n + 1 + t < R := by omega
      have hbig : B < w (f (n+1+t)) := by
        by_contra! hn
        have hle : R ≤ n+1+t := Nat.find_min' (h (n+1)) ⟨by omega, hn⟩
        omega
      exact (hcap _ hbig).trans (Nat.pow_le_pow_right (by decide) (hweight _ _ hL (ih hlt.le)))
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hR
  change f R ≤ _
  rw [ht]
  exact hbound t ht.ge

theorem weight_one_frequent (f w : ℕ → ℕ)
    (hinj : Function.Injective f) (hpositive : ∀ n, 0 < w (f n))
    (hweight : ∀ x L, 0 < L → x ≤ 2^L → w x ≤ L)
    (hcut : (∃ N, ∀ n ≥ N, w (f n) ≠ 1) →
      ∃ B, ∀ n, B < w (f n) → f (n+1) ≤ 2 ^ w (f n))
    (hdepart : ∀ r, (∀ N, ∃ n ≥ N, w (f n) = r) →
      ∀ p : ℕ, p.Prime → ∃ n, w (f n) = r ∧ f (n+1) = p^r)
    (hcount : ∀ r B : ℕ, 0 < r → ∃ L : ℕ, 0 < L ∧
        ((Finset.range (2^L+1)).filter (fun x => w x ≤ B)).card <
        ((Finset.range (2^L+1)).filter (fun p => p.Prime ∧ p^r ≤ 2^L)).card) :
    ∀ N, ∃ n ≥ N, w (f n) = 1 := by
  classical
  by_contra! hnone
  obtain ⟨B,hB⟩ := hcut hnone
  have hdescent (n : ℕ) (hn : B < w (f n)) : w (f (n+1)) ≤ w (f n) :=
    hweight _ _ (hpositive n) (hB n hn)
  obtain ⟨r,hr⟩ := recurrent_of_descent_above (w ∘ f) B hdescent
  obtain ⟨n,_,he⟩ := hr 0
  have hrpos : 0 < r := he ▸ hpositive n
  have hrle : r ≤ B := by
    by_contra! hrB
    obtain ⟨p,hp,hpprime⟩ := Nat.exists_infinite_primes (2^r+1)
    obtain ⟨n, hn, hnext⟩ := hdepart r hr p hpprime
    have hpow : p ≤ p^r := by simpa using Nat.pow_le_pow_right hpprime.pos hrpos
    have hb := hB n (hn ▸ hrB)
    rw [hnext,hn] at hb
    omega
  have hlow (N : ℕ) : ∃ j ≥ N, w (f j) ≤ B := by
    obtain ⟨j,hj,he⟩ := hr N
    exact ⟨j,hj,(show w (f j) = r from he).le.trans hrle⟩
  obtain ⟨L,hL,hcard⟩ := hcount r B hrpos
  let P := (Finset.range (2^L+1)).filter (fun p => p.Prime ∧ p^r ≤ 2^L)
  let A := (Finset.range (2^L+1)).filter (fun x => w x ≤ B)
  let start (p : ℕ) := if hp : p.Prime then (hdepart r hr p hp).choose else 0
  have hstart (p : ℕ) (hp : p.Prime) :
      w (f (start p)) = r ∧ f (start p+1) = p^r := by
    simpa only [start, dif_pos hp] using (hdepart r hr p hp).choose_spec
  let g (p : ℕ) := f ((Nat.find (hlow (start p+1))))
  have hm : Set.MapsTo g P A := by
    intro p hp
    have ⟨hpprime,hbound⟩ := (Finset.mem_filter.mp hp).2
    have he := return_value_bounded f w B hlow hB hweight (start p) L hL
      (by rw [(hstart p hpprime).2]; exact hbound)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le he),
      (return_spec (w ∘ f) B hlow (start p)).2⟩
  have hi : Set.InjOn g P := by
    intro p hp q hq he
    have hpp := (Finset.mem_filter.mp hp).2.1
    have hqp := (Finset.mem_filter.mp hq).2.1
    have hs := return_injective_on_small (w ∘ f) B hlow
      (show w (f (start p)) ≤ B by rw [(hstart p hpp).1]; exact hrle)
      (show w (f (start q)) ≤ B by rw [(hstart q hqp).1]; exact hrle) (hinj he)
    have hx : p^r = q^r := (hstart p hpp).2.symm.trans
      ((congrArg (fun i => f (i+1)) hs).trans (hstart q hqp).2)
    exact Nat.pow_left_injective hrpos.ne' hx
  exact hcard.not_ge (Finset.card_le_card_of_injOn g hm hi)

end BucketWalk

lemma weight_one_recurs_of_prime_count
    (hcount : ∀ r B : ℕ, 0 < r → ∃ L : ℕ, 0 < L ∧
        ((Finset.range (2^L+1)).filter (fun x => (Nat.digits 2 x).sum ≤ B)).card <
        ((Finset.range (2^L+1)).filter (fun p => p.Prime ∧ p^r ≤ 2^L)).card) :
    ∀ N, ∃ n ≥ N, (Nat.digits 2 (a n)).sum = 1 := by
  have hinj : Function.Injective (fun n => a (n+1)) := by
    intro i j he
    exact Nat.succ.inj (a_injOn (Nat.succ_pos i) (Nat.succ_pos j) he)
  intro N
  obtain ⟨n,hn,hw⟩ := BucketWalk.weight_one_frequent (fun n => a (n+1))
    (fun x => (Nat.digits 2 x).sum) hinj (fun n => binary_weight_pos (a_succ_pos n))
    weight_le_of_le_two_pow cutoff_if_weight_one_finite recurring_prime_power_departures hcount N
  exact ⟨n+1,by omega,hw⟩

open scoped Pointwise

theorem binary_weight_eq_bitIndices_length (n : ℕ) :
    (Nat.digits 2 n).sum = n.bitIndices.length := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    cases b
    · by_cases hn : n=0
      · subst n; simp
      have h := Nat.digits_add 2 (by decide) 0 n (by decide) (Or.inr hn)
      simpa [Nat.bit_false, zero_add, ih] using congrArg List.sum h
    · have h := Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide))
      simpa [Nat.bit_true, Nat.add_comm 1 (2*n), ih, Nat.add_comm 1 _] using congrArg List.sum h

theorem sparse_binary_card (L B : ℕ) :
    ((Finset.range (2^L+1)).filter (fun x => (Nat.digits 2 x).sum ≤ B)).card ≤ (L+2)^B := by
  classical
  let S := insert 0 ((Finset.range (L+1)).image (fun i => 2^i : ℕ → ℕ))
  have hz : 0 ∈ S := Finset.mem_insert_self ..
  have hRep (K : ℕ) (l : List ℕ) (hl : l.length ≤ K) (hS : ∀ x ∈ l, x ∈ S) : l.sum ∈ K • S := by
    induction K generalizing l with
    | zero =>
      have : l = [] := List.length_eq_zero_iff.mp (by omega)
      simp [this]
    | succ K ih =>
      cases l with
      | nil => exact Finset.zero_mem_nsmul hz
      | cons x l =>
        rw [List.sum_cons, Nat.add_comm x l.sum, succ_nsmul]
        exact Finset.add_mem_add (ih l (by simpa using hl) (fun y hy => hS y (by simp [hy])))
          (hS x (by simp))
  have hsub : (Finset.range (2^L+1)).filter (fun x => (Nat.digits 2 x).sum ≤ B) ⊆ B • S := by
    intro x hx
    obtain ⟨hL,hB⟩ := Finset.mem_filter.mp hx
    have hxbound : x ≤ 2^L := by simpa using hL
    rw [← Nat.sum_map_two_pow_bitIndices x]
    apply hRep
    · simpa [binary_weight_eq_bitIndices_length] using hB
    · intro y hy
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
      exact Finset.mem_insert_of_mem <| Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
          ((Nat.two_pow_le_of_mem_bitIndices hi).trans hxbound))), rfl⟩
  calc
    _ ≤ (B • S).card := Finset.card_le_card hsub
    _ ≤ S.card^B := Finset.card_nsmul_le
    _ ≤ _ := by
      apply Nat.pow_le_pow_left
      calc S.card ≤ ((Finset.range (L+1)).image (fun i => 2^i : ℕ → ℕ)).card + 1 := Finset.card_insert_le ..
           _ ≤ _ := by have h := Finset.card_image_le (s := Finset.range (L+1)) (f := fun i => 2^i); simpa using Nat.add_le_add_right h 1

theorem polynomial_lt_two_pow (C B : ℕ) (hC : 0 < C) :
    ∀ᶠ k : ℕ in Filter.atTop, C^B * k^B < 2^k := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt B (by norm_num : 1 < (2:ℝ))
  have hcR : 0 < (C : ℝ)^B := by positivity
  filter_upwards [hlim.eventually_lt_const (show (0:ℝ) < (1/(C:ℝ)^B) by positivity)] with k hk
  change (k:ℝ)^B / 2^k < 1/(C:ℝ)^B at hk
  have h := (div_lt_div_iff₀ (show (0:ℝ) < 2^k by positivity) hcR).mp hk
  rw [one_mul, mul_comm] at h
  exact_mod_cast h

theorem prime_powers_outnumber_sparse_binary
    (hpi : ∃ K : ℕ, ∀ k ≥ K,
      (2*k+1)*2^k < ((Finset.Icc 1 (4^k)).filter Nat.Prime).card)
    (r B : ℕ) (hr : 0 < r) :
    ∃ L : ℕ, 0 < L ∧
      ((Finset.range (2^L+1)).filter (fun m => (Nat.digits 2 m).sum ≤ B)).card <
      ((Finset.range (2^L+1)).filter (fun p => Nat.Prime p ∧ p^r ≤ 2^L)).card := by
  obtain ⟨K,hK⟩ := hpi
  let C := 2*r+2
  obtain ⟨k,hkE,hkK,hk1⟩ := ((polynomial_lt_two_pow C B (by dsimp [C]; omega)).and
    ((Filter.eventually_ge_atTop K).and (Filter.eventually_ge_atTop 1))).exists
  let L := 2*k*r
  have hL : 0 < L := by dsimp [L]; positivity
  have hbase : L+2 ≤ C*k := by dsimp [L,C]; nlinarith
  have hpoly : (L+2)^B < 2^k := by
    exact (Nat.pow_le_pow_left hbase B).trans_lt ((mul_pow C k B) ▸ hkE)
  have hpk : (4^k)^r = 2^L := by change ((2^2)^k)^r=_; rw [← pow_mul, ← pow_mul, ← Nat.mul_assoc]
  have hpL : 4^k ≤ 2^L := hpk ▸ Nat.le_self_pow hr.ne' (4^k)
  have hsub : ((Finset.Icc 1 (4^k)).filter Nat.Prime) ⊆
      (Finset.range (2^L+1)).filter (fun p => Nat.Prime p ∧ p^r ≤ 2^L) := by
    intro p hp
    obtain ⟨hpI,hpr⟩ := Finset.mem_filter.mp hp
    have hpb := (Finset.mem_Icc.mp hpI).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hpb.trans hpL)),
      hpr, (Nat.pow_le_pow_left hpb r).trans hpk.le⟩
  refine ⟨L,hL,(sparse_binary_card L B).trans_lt (hpoly.trans_le ?_)⟩
  calc
    2^k ≤ (2*k+1)*2^k := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ _ := (hK k hkK).le.trans (Finset.card_le_card hsub)


theorem dyadic_primeCounting_bound (t : ℕ) (ht : 0 < t) :
    2^t ≤ (t+1) + t * Nat.primeCounting (2^t) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hX : (1:ℝ) ≤ 2^t := one_le_pow₀ (by norm_num)
  have hlog : Real.log ((2:ℝ)^t+1) ≤ (t+1)*Real.log 2 := by
    calc
      _ ≤ Real.log ((2:ℝ)^(t+1)) := Real.log_le_log (by positivity) (by rw [pow_succ]; linarith)
      _ = _ := by rw [Real.log_pow]; push_cast; rfl
  have hh := Chebyshev.pi_ge (2^t)
  push_cast at hh
  rw [Real.log_pow] at hh
  have hpos : 0 < (t:ℝ)*Real.log 2 := mul_pos (by exact_mod_cast ht) h2
  have hb := (div_le_iff₀ hpos).mp hh
  have hmain : (2:ℝ)^t ≤ ((t:ℝ)+1) + t * (Nat.primeCounting (2^t) : ℝ) := by
    apply (le_of_mul_le_mul_right _ h2)
    nlinarith
  exact_mod_cast hmain

theorem eventual_prime_count_for_greedy :
    ∃ K : ℕ, ∀ k ≥ K,
      (2*k+1)*2^k < ((Finset.Icc 1 (4^k)).filter Nat.Prime).card := by
  apply Filter.eventually_atTop.mp
  filter_upwards [polynomial_lt_two_pow 3 2 (by decide), Filter.eventually_ge_atTop 1] with k hk hk1
  have hcount (z : ℕ) : Nat.primeCounting z = ((Finset.Icc 1 z).filter Nat.Prime).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hp,hp'⟩
      exact ⟨⟨hp'.pos, by omega⟩,hp'⟩
    · rintro ⟨⟨_,hp⟩,hp'⟩; exact ⟨by omega,hp'⟩
  rw [← hcount]
  have ht := dyadic_primeCounting_bound (2*k) (by omega)
  rw [pow_mul, show (2:ℕ)^2 = 4 by decide] at ht
  by_contra! h
  let u := (2:ℕ)^k
  have hu : 0 < u := by dsimp [u]; positivity
  have hu1 : 1 ≤ u := hu
  have hbound : (2*k+1)^2 < u := by
    have he : 2*k+1 ≤ 3*k := by omega
    exact (Nat.pow_le_pow_left he 2).trans_lt ((mul_pow (3:ℕ) k 2) ▸ hk)
  have hcomp :
      2*k+1 + (2*k)*Nat.primeCounting (4^k) < u^2 := by
    calc
      _ ≤ (2*k+1)*u + 2*k*((2*k+1)*u) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ hu) (Nat.mul_le_mul_left _ h)
      _ = (2*k+1)^2*u := by ring
      _ < u*u := Nat.mul_lt_mul_of_pos_right hbound hu
      _ = u^2 := (pow_two _).symm
  have he : u^2 = 4^k := by dsimp [u]; rw [← pow_mul, Nat.mul_comm k 2, pow_mul]; rfl
  omega


/-- The Chebyshev step is closed in the kernel. -/
theorem prime_count_estimate : H1 := eventual_prime_count_for_greedy

/-- Powers of two recur arbitrarily late among the terms. -/
theorem unbounded_weight_one : ∀ N, ∃ n ≥ N, (Nat.digits 2 (a n)).sum = 1 :=
  weight_one_recurs_of_prime_count (prime_powers_outnumber_sparse_binary prime_count_estimate)

/-- In particular, the greedy walk visits every ordinary prime. -/
theorem every_prime_occurs (p : ℕ) (hp : p.Prime) : ∃ i : ℕ, 0 < i ∧ a i = p := by
  apply greedy_exhaustion a (fun x => (Nat.digits 2 x).sum) (fun x => x.properDivisors.card)
    a_injOn a_greedy_le p hp.pos
  simpa [hp.properDivisors] using unbounded_weight_one

lemma odd_with_weight (u : ℕ) : ∃ b : ℕ, 0 < b ∧ Odd b ∧
    (Nat.digits 2 b).sum = u+1 ∧ (0 < u → 1 < b) := by
  induction u with
  | zero => exact ⟨1, by decide, by decide, by decide, by omega⟩
  | succ u ih =>
    obtain ⟨b,hb,_,hw,_⟩ := ih
    refine ⟨1+2*b, by omega, ⟨b,by omega⟩, ?_, by omega⟩
    rw [Nat.digits_add 2 (by decide) 1 b (by decide) (.inl (by decide)), List.sum_cons, hw]
    omega

lemma shifted_odd_weights (b t : ℕ) (hb : 1 < b) (ho : Odd b) (ht : b ≤ t) :
    let v := 2^t*b
    (Nat.digits 2 v).sum = (Nat.digits 2 b).sum ∧
      b+t ≤ v.properDivisors.card ∧ v ≤ 2^v.properDivisors.card := by
  let v := 2^t*b
  have hb0 : 0 < b := by omega
  have hv : 0 < v := by dsimp [v]; positivity
  have hcop : (2^t).Coprime b := (Nat.coprime_two_left.mpr ho).pow_left t
  have hcard : v.properDivisors.card + 1 = (t+1)*b.divisors.card := by
    rw [← Finset.card_insert_of_notMem Nat.self_notMem_properDivisors,
      Nat.insert_self_properDivisors hv.ne', show v = 2^t*b from rfl, hcop.card_divisors_mul]
    simp [Nat.divisors_prime_pow Nat.prime_two]
  have hd : 2 ≤ b.divisors.card := by
    have hle : ({1,b} : Finset ℕ) ⊆ b.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [hb0.ne']
    simpa [show (1:ℕ) ≠ b by omega] using Finset.card_le_card hle
  have hbig := Nat.mul_le_mul_left (t+1) hd
  have hkt : b+t ≤ v.properDivisors.card := by omega
  change (Nat.digits 2 v).sum = _ ∧ _ ∧ _
  refine ⟨?_, hkt, ?_⟩
  · simp [v, Nat.digits_base_pow_mul (by decide : 1 < 2) hb0]
  · calc
      v ≤ 2^t*2^b := Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self)
      _ = 2^(b+t) := by rw [pow_add, mul_comm]
      _ ≤ 2^v.properDivisors.card := Nat.pow_le_pow_right (by decide) hkt

lemma all_weights_of_central_primes
    (hones : ∀ B : ℕ, ∃ i ≥ B, (Nat.digits 2 (a i)).sum = 1)
    (hcentral : ∃ K : ℕ, ∀ k ≥ K, ∃ F : Finset ℕ, 2^k < F.card ∧
      ∀ p ∈ F, Nat.Prime p ∧ (Nat.digits 2 p).sum = k)
    (u : ℕ) (hu : 0 < u) (B : ℕ) : ∃ n ≥ B, (Nat.digits 2 (a n)).sum = u := by
  classical
  by_cases h1 : u = 1
  · simpa [h1] using hones B
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  obtain ⟨b,hb,ho,hw,hb'⟩ := odd_with_weight j
  have hb2 : 1 < b := hb' (by omega)
  obtain ⟨K,hK⟩ := hcentral
  let M := ∑ i ∈ Finset.range B, a i
  let t := M+b+K
  let v := 2^t*b
  obtain ⟨hvwt,hkl,hvsmall⟩ := shifted_odd_weights b t hb2 ho (by dsimp [t]; omega)
  change (Nat.digits 2 v).sum = _ at hvwt
  change b+t ≤ v.properDivisors.card at hkl
  change v ≤ 2^v.properDivisors.card at hvsmall
  obtain ⟨F,hF,hp⟩ := hK v.properDivisors.card (by dsimp [t] at hkl; omega)
  have hpr (p : ℕ) (hp : p.Prime) : ∃ i : ℕ, 0 < i ∧ a i = p := by
    apply greedy_exhaustion a (fun m => (Nat.digits 2 m).sum) (fun m => m.properDivisors.card)
      a_injOn a_greedy_le p hp.pos
    simpa [hp.properDivisors] using hones
  have hv0 : 0 < v := by dsimp [v]; positivity
  obtain ⟨n,hn,he⟩ := finite_visits_force_value v hv0 F (hvsmall.trans_lt hF)
    (fun p h => (hp p h).2) (fun p h => hpr p (hp p h).1)
  refine ⟨n, ?_, by rw [he, hvwt, hw]⟩
  by_contra! h
  have hm : a n ≤ M := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h)
  have hpow : t < 2^t := Nat.lt_two_pow_self
  have hvbig : 2^t ≤ v := Nat.le_mul_of_pos_right _ hb
  have hMt : M ≤ t := by dsimp [t]; omega
  omega

lemma permutation_of_recurrent_weights
    (h : ∀ u : ℕ, 0 < u → ∀ B, ∃ n ≥ B, (Nat.digits 2 (a n)).sum = u) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨?_, a_injOn, ?_⟩
  · intro n hn
    change 1 ≤ n at hn
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact a_succ_pos i
  · intro m hm
    change 1 ≤ m at hm
    by_cases ho : m = 1
    · subst m
      exact ⟨1,by decide,rfl⟩
    have hd : 0 < m.properDivisors.card :=
      Finset.card_pos.mpr ⟨1,Nat.one_mem_properDivisors_iff_one_lt.mpr (by omega)⟩
    obtain ⟨i,hi,he⟩ := greedy_exhaustion a (fun x => (Nat.digits 2 x).sum)
      (fun x => x.properDivisors.card) a_injOn a_greedy_le m hm (h _ hd)
    exact ⟨i,hi,he⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355374.main := by
  intro hpr hdigit
  apply permutation_of_recurrent_weights
  apply all_weights_of_central_primes _ (many_central_primes hpr hdigit)
  exact weight_one_recurs_of_prime_count (prime_powers_outnumber_sparse_binary hpr)

/-- The remaining formalization is the central digit-sum input alone. -/
theorem permutation_of_digit_estimate (hd : H2) : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} :=
  main prime_count_estimate hd

end OMA.R_oeis_a355374_R1
