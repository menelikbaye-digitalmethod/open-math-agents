import OMAStatements.S_mo_443850

/-!
# Short roots of a quadratic congruence

P.-S. Park also asked whether the smoothness condition alone always has a
witness (MathOverflow 443850). For every prime p at least 31 we prove this
unconditionally in `exists_smooth_sum`. The modulus 5m gives a factorization
into three factors 5, m and b, all strictly below p. Using prime m leaves
two possible collisions and the square divisors of b to sieve.

Source: https://mathoverflow.net/questions/443850. Robert Israel reported a
numerical check of the original question through three million.
Credit: @UlteriorAI.
-/

namespace OMA.R_mo_443850_R1

open Finset

/-- Every split prime in the indicated interval supplies a short root. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → 31 ≤ p → m.Prime → m % 4 = 1 →
    p < 4 * m → 2 * m < p → ∃ a ≤ 2 * m, 5 * m ∣ p ^ 2 + a ^ 2

/-- Sieve the cofactors for divisibility by 5 and by prime squares. Two
additional pairs are allowed for coincidences between m and the cofactor.
The small primes below 524 have direct certificates. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 524 ≤ p →
    let M := (range p).filter fun m => m.Prime ∧ m % 4 = 1 ∧ p < 4*m ∧ 2*m < p
    let A := (M ×ˢ range p).filter fun x =>
      x.2 ≤ 2*x.1 ∧ 5*x.1 ∣ p^2 + x.2^2
    let hits := fun x : ℕ × ℕ =>
      let b := (p^2 + x.2^2) / (5*x.1)
      (if 5 ∣ b then 1 else 0) + ((range (b.sqrt + 1)).filter fun q =>
        q.Prime ∧ q^2 ∣ b).card
    2 + ∑ x ∈ A, hits x < M.card

private lemma four_shifts :
    ∀ P M R : ZMod 5, P ≠ 0 → M ≠ 0 → ∃ i : Fin 4,
      P ^ 2 + (R + (i.val : ZMod 5) * M - 2 * M) ^ 2 = 0 := by
  decide

private lemma abs_square_dvd (p n : ℕ) (z : ℤ)
    (h : (p : ZMod n) ^ 2 + (z : ZMod n) ^ 2 = 0) :
    n ∣ p ^ 2 + z.natAbs ^ 2 := by
  have hz : (n : ℤ) ∣ (p : ℤ) ^ 2 + z ^ 2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa only [Int.cast_add, Int.cast_pow, Int.cast_natCast] using h
  rw [← Int.natAbs_pow_two z] at hz
  exact_mod_cast hz

/-- Four consecutive lifts of a root modulo m give a root modulo 5m of
absolute value at most 2m. -/
lemma short_root (p m s : ℕ) (hm : 0 < m) (hp5 : ¬ 5 ∣ p) (hm5 : ¬ 5 ∣ m)
    (hs : m ∣ s ^ 2 + 1) :
    ∃ a ≤ 2 * m, 5 * m ∣ p ^ 2 + a ^ 2 := by
  let r := (p * s) % m
  have hr : r < m := Nat.mod_lt _ hm
  obtain ⟨i, hi⟩ := four_shifts p m r
    (fun h => hp5 ((ZMod.natCast_eq_zero_iff _ _).mp h))
    (fun h => hm5 ((ZMod.natCast_eq_zero_iff _ _).mp h))
  let z : ℤ := (r : ℤ) + (i.val : ℤ) * m - 2 * m
  have ha : z.natAbs ≤ 2 * m := by
    have hlow : 0 ≤ (i.val : ℤ) * m := by positivity
    have hhigh : (i.val : ℤ) * m ≤ 3 * m :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show i.val ≤ 3 by omega)) (by positivity)
    have hr' : (r : ℤ) < m := by exact_mod_cast hr
    change z.natAbs ≤ 2 * m
    have hz : |z| ≤ (2 * m : ℤ) := abs_le.mpr (by dsimp [z]; constructor <;> omega)
    rw [← Int.natCast_natAbs] at hz
    exact_mod_cast hz
  refine ⟨z.natAbs, ha, ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr hm5
    ).mul_dvd_of_dvd_of_dvd (abs_square_dvd p 5 z ?_) (abs_square_dvd p m z ?_)⟩
  · simpa only [z, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat] using hi
  · have hroot := (ZMod.natCast_eq_zero_iff _ _).mpr hs
    push_cast at hroot
    have hrm : (r : ZMod m) = (p : ZMod m) * s := by
      rw [show (r : ZMod m) = ((p * s : ℕ) : ZMod m) from ZMod.natCast_mod _ _, Nat.cast_mul]
    have hzm : (z : ZMod m) = (p : ZMod m) * s := by
      simp [z, hrm]
    rw [hzm]
    linear_combination (p : ZMod m) ^ 2 * hroot

/-- The interval forces the remaining cofactor below p. -/
lemma cofactor_bounds {p m a : ℕ} (hl : p < 4 * m) (hu : 2 * m < p)
    (ha : a ≤ 2 * m) (hd : 5 * m ∣ p ^ 2 + a ^ 2) :
    ∃ b, p ^ 2 + a ^ 2 = 5 * m * b ∧ 0 < b ∧ b < p := by
  obtain ⟨b, hb⟩ := hd
  have hs : a ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left ha 2
  have hprod := Nat.mul_lt_mul_of_pos_left hl (show 0 < p - m by omega)
  have hlt : p ^ 2 + a ^ 2 < 5 * m * p := by
    zify [show m ≤ p by omega] at hprod hs ⊢
    nlinarith
  refine ⟨b, hb, ?_, ?_⟩
  · by_contra! h
    have : b = 0 := by omega
    simp [this] at hb
    omega
  · rw [hb] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt

private lemma small_prime_factors {p m a b : ℕ} (hp : 5 < p) (hm : m < p)
    (hb : 0 < b) (hbp : b < p) (hn : p ^ 2 + a ^ 2 = 5 * m * b) (hmpos : 0 < m) :
    ∀ q : ℕ, q.Prime → q ∣ p ^ 2 + a ^ 2 → q < p := by
  intro q hq hd
  rw [hn] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · exact (Nat.le_of_dvd (by decide) h).trans_lt hp
    · exact (Nat.le_of_dvd hmpos h).trans_lt hm
  · exact (Nat.le_of_dvd hb h).trans_lt hbp

private lemma five_not_dvd {p : ℕ} (hp : p.Prime) (hlt : 5 < p) : ¬ 5 ∣ p :=
  fun h => (ne_of_lt hlt) ((Nat.dvd_prime_two_le hp (by decide)).mp h)

/-- The root-supply hypothesis holds for every split prime in the interval. -/
theorem split_prime_supplies_root : H1 := by
  intro p m hp hp31 hm hmod hl _
  let _ : Fact m.Prime := ⟨hm⟩
  obtain ⟨s, hs⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := m)).mpr (by omega : m % 4 ≠ 3)
  apply short_root p m s.val hm.pos (five_not_dvd hp (by omega)) (five_not_dvd hm (by omega))
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, ZMod.natCast_zmod_val, pow_two, ← hs]
  simp

private lemma modulus_for_large_p {p : ℕ} (hp : 500 ≤ p) :
    ∃ m s : ℕ, p < 4*m ∧ 2*m < p ∧ ¬ 5 ∣ m ∧ m ∣ s^2 + 1 := by
  by_cases hsmall : p < 900
  · exact ⟨226, 15, by omega, by omega, by decide, by decide⟩
  let t := (p / 100).sqrt
  have ht : 3 ≤ t := Nat.le_sqrt'.mpr (by omega)
  have hlo : t ^ 2 ≤ p / 100 := Nat.sqrt_le' _
  have hhi : p / 100 < (t + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have hbase : 100 * t ^ 2 ≤ p := by omega
  have hnext : p < 100 * (t + 1) ^ 2 := by omega
  refine ⟨(5*(t+1))^2 + 1, 5*(t+1), ?_, ?_, ?_, dvd_rfl⟩
  · nlinarith
  · nlinarith [Nat.mul_le_mul_right t ht]
  · rw [show (5*(t+1))^2 + 1 = 5 * (5*(t+1)^2) + 1 by ring]
    omega

private lemma many_zero_scores {α : Type*} (s : Finset α) (w : α → ℕ)
    (h : 2 + ∑ x ∈ s, w x < s.card) : 2 < (s.filter fun x => w x = 0).card := by
  let B := s.filter fun x => ¬w x = 0
  have hbound : B.card ≤ ∑ x ∈ s, w x := calc
    B.card = ∑ _x ∈ B, 1 := by simp
    _ ≤ ∑ x ∈ B, w x := Finset.sum_le_sum fun x hx =>
      Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x ∈ s, w x := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (by intros; positivity)
  have hcard := Finset.card_filter_add_card_filter_not (s := s) (fun x => w x = 0)
  dsimp only [B] at hbound
  omega

private lemma squarefree_from_zero_hits {m b : ℕ} (hm : m.Prime) (hm5 : 5 < m)
    (hb : 0 < b) (hmb : ¬m ∣ b)
    (h : (if 5 ∣ b then 1 else 0) +
      ((range (b.sqrt + 1)).filter fun q => q.Prime ∧ q^2 ∣ b).card = 0) :
    Squarefree (5 * m * b) := by
  have hp5 : Nat.Prime 5 := by decide
  have h5b : ¬5 ∣ b := by intro h5; simp [h5] at h
  have hzero : ((range (b.sqrt + 1)).filter fun q => q.Prime ∧ q^2 ∣ b) = ∅ := by
    apply Finset.card_eq_zero.mp
    simpa [h5b] using h
  have hbfree : Squarefree b := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q hq hdiv
    have hq2 : q^2 ∣ b := by simpa [pow_two] using hdiv
    have hbound := Nat.le_sqrt'.mpr (Nat.le_of_dvd hb hq2)
    exact (Finset.filter_eq_empty_iff.mp hzero (Finset.mem_range.mpr (by omega))) ⟨hq, hq2⟩
  have hcop := Nat.coprime_mul_iff_left.mpr
    ⟨hp5.coprime_iff_not_dvd.mpr h5b, hm.coprime_iff_not_dvd.mpr hmb⟩
  exact (Nat.squarefree_mul hcop).mpr ⟨(Nat.squarefree_mul
    (hp5.coprime_iff_not_dvd.mpr (five_not_dvd hm hm5))).mpr
    ⟨hp5.squarefree, hm.squarefree⟩, hbfree⟩

/-- Inside the short interval, at most one pair lies on a fixed conic
`p^2 + a^2 = d*m^2`. The two possible signs of a square root modulo p^2
are distinguished by the bounds on the cross products. -/
lemma conic_unique {p d m n a c : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : 0 < n) (ha : 0 < a) (ha' : a < p) (hc' : c < p)
    (hm' : 2*m < p) (hn' : 2*n < p)
    (e₁ : p^2 + a^2 = d*m^2) (e₂ : p^2 + c^2 = d*n^2) :
    m = n ∧ a = c := by
  let X : ℤ := (a : ℤ) * n
  let Y : ℤ := (c : ℤ) * m
  have hX : 0 < X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have half {u v : ℕ} (hu : u < p) (hv : 2*v < p) : 2 * (u*v) < p^2 := by
    calc
      2 * (u*v) = u * (2*v) := by ring
      _ ≤ p * (2*v) := Nat.mul_le_mul_right _ hu.le
      _ < p*p := Nat.mul_lt_mul_of_pos_left hv hp.pos
      _ = p^2 := by ring
  have hX' : 2*X < (p : ℤ)^2 := by dsimp [X]; exact_mod_cast half ha' hn'
  have hY' : 2*Y < (p : ℤ)^2 := by dsimp [Y]; exact_mod_cast half hc' hm'
  have hsum : X + Y < (p : ℤ)^2 := by omega
  have hpX : ¬ (p : ℤ) ∣ 2*X := by
    have hh : ¬ p ∣ 2*(a*n) := by
      rw [hp.dvd_mul, hp.dvd_mul]
      exact not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide) hp2,
        not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt ha ha', Nat.not_dvd_of_pos_of_lt hn (by omega)⟩⟩
    dsimp [X]
    exact_mod_cast hh
  have e₁' : (p : ℤ)^2 + (a : ℤ)^2 = (d : ℤ)*m^2 := by exact_mod_cast e₁
  have e₂' : (p : ℤ)^2 + (c : ℤ)^2 = (d : ℤ)*n^2 := by exact_mod_cast e₂
  have eqn : (X-Y)*(X+Y) = (p : ℤ)^2*((m : ℤ)^2-(n : ℤ)^2) := by
    dsimp [X, Y]
    linear_combination (n : ℤ)^2 * e₁' - (m : ℤ)^2 * e₂'
  have hdvd : (p : ℤ)^2 ∣ (X-Y)*(X+Y) := ⟨_, eqn⟩
  have hpZ := Nat.prime_iff_prime_int.mp hp
  have hnot : ¬ (p : ℤ) ∣ X+Y := by
    intro hs
    have hdiff : ¬ (p : ℤ) ∣ X-Y := by
      intro hd
      apply hpX
      rw [show 2*X = (X-Y) + (X+Y) by ring]
      exact dvd_add hd hs
    have h := hpZ.pow_dvd_of_dvd_mul_left 2 hdiff hdvd
    have := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) hsum h
    omega
  have hd := hpZ.pow_dvd_of_dvd_mul_right 2 hnot hdvd
  have he : X-Y = 0 := by
    by_cases hsign : 0 ≤ X-Y
    · exact Int.eq_zero_of_dvd_of_nonneg_of_lt hsign (by omega) hd
    · have := Int.eq_zero_of_dvd_of_nonneg_of_lt (show 0 ≤ -(X-Y) by omega)
        (show -(X-Y) < (p : ℤ)^2 by omega) (dvd_neg.mpr hd)
      omega
  have hpsq : (p : ℤ)^2 ≠ 0 := by positivity
  rw [he, zero_mul, eq_comm, mul_eq_zero] at eqn
  have hmn : m^2 = n^2 := by exact_mod_cast sub_eq_zero.mp (eqn.resolve_left hpsq)
  have hmn' : m = n := Nat.pow_left_injective (by decide : 2 ≠ 0) hmn
  subst n
  have hac : a^2 = c^2 := by omega
  exact ⟨rfl, Nat.pow_left_injective (by decide : 2 ≠ 0) hac⟩

private lemma three_not_dvd_norm {p a : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    ¬ 3 ∣ p^2 + a^2 := by
  have h3 : ¬3 ∣ p := fun h => hp3.ne ((Nat.dvd_prime_two_le hp (by decide)).mp h)
  have no_root : ∀ u v : ZMod 3, u ≠ 0 → u^2 + v^2 ≠ 0 := by decide
  intro hd
  apply no_root p a (fun hz => h3 ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  simpa only [Nat.cast_add, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ _).mpr hd

private lemma collision_conic {p m a b : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hl : p < 4*m) (hb : 0 < b) (hu : b < p) (hm : m ∣ b)
    (he : p^2 + a^2 = 5*m*b) :
    p^2 + a^2 = 5*m^2 ∨ p^2 + a^2 = 10*m^2 := by
  obtain ⟨k, rfl⟩ := hm
  have hk : k < 4 := Nat.lt_of_mul_lt_mul_left
    (show m*k < m*4 by omega)
  have hk0 : k ≠ 0 := by rintro rfl; simp at hb
  interval_cases k
  · contradiction
  · left; simpa [pow_two, mul_assoc] using he
  · right; rw [he]; ring
  · exact False.elim (three_not_dvd_norm hp hp3
      ⟨5*m^2, by rw [he]; ring⟩)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
/-- A witness and its complete factorization for each prime below the sieve cutoff. -/
lemma small_cases {p : ℕ} (hp : p.Prime) (hlo : 31 ≤ p) (hhi : p < 524) :
    ∃ a : ℕ, a < p ∧ Squarefree (p ^ 2 + a ^ 2) ∧
      ∀ q : ℕ, q.Prime → q ∣ p ^ 2 + a ^ 2 → q < p := by
  let table : List (ℕ × ℕ × List ℕ) :=
    [(31, 5, [2, 17, 29]), (37, 29, [2, 5, 13, 17]), (41, 23, [2, 5, 13, 17]),
     (43, 6, [5, 13, 29]), (47, 1, [2, 5, 13, 17]), (53, 15, [2, 37, 41]),
     (59, 2, [5, 17, 41]), (61, 7, [2, 5, 13, 29]), (67, 4, [5, 17, 53]),
     (71, 12, [5, 17, 61]), (73, 1, [2, 5, 13, 41]), (79, 7, [2, 5, 17, 37]),
     (83, 1, [2, 5, 13, 53]), (89, 3, [2, 5, 13, 61]), (97, 5, [2, 53, 89]),
     (101, 9, [2, 53, 97]), (103, 11, [2, 5, 29, 37]), (107, 11, [2, 5, 13, 89]),
     (109, 3, [2, 5, 29, 41]), (113, 7, [2, 13, 17, 29]), (127, 2, [13, 17, 73]),
     (131, 3, [2, 5, 17, 101]), (137, 21, [2, 5, 17, 113]), (139, 9, [2, 89, 109]),
     (149, 8, [5, 61, 73]), (151, 5, [2, 101, 113]), (157, 18, [13, 17, 113]),
     (163, 3, [2, 97, 137]), (167, 3, [2, 13, 29, 37]), (173, 1, [2, 5, 41, 73]),
     (179, 2, [5, 13, 17, 29]), (181, 3, [2, 5, 29, 113]), (191, 1, [2, 17, 29, 37]),
     (193, 11, [2, 5, 37, 101]), (197, 10, [13, 41, 73]), (199, 13, [2, 5, 41, 97]),
     (211, 1, [2, 113, 197]), (223, 8, [17, 29, 101]), (227, 5, [2, 149, 173]),
     (229, 7, [2, 5, 29, 181]), (233, 1, [2, 5, 61, 89]), (239, 3, [2, 5, 29, 197]),
     (241, 3, [2, 5, 37, 157]), (251, 4, [29, 41, 53]), (257, 4, [5, 73, 181]),
     (263, 4, [5, 101, 137]), (269, 20, [13, 29, 193]), (271, 4, [17, 29, 149]),
     (277, 3, [2, 17, 37, 61]), (281, 3, [2, 5, 53, 149]), (283, 2, [13, 61, 101]),
     (293, 6, [5, 89, 193]), (307, 6, [5, 109, 173]), (311, 17, [2, 5, 89, 109]),
     (313, 1, [2, 5, 97, 101]), (317, 9, [2, 5, 89, 113]), (331, 7, [2, 5, 97, 113]),
     (337, 1, [2, 5, 41, 277]), (347, 6, [5, 13, 17, 109]), (349, 15, [2, 17, 37, 97]),
     (353, 6, [5, 97, 257]), (359, 2, [5, 149, 173]), (367, 5, [2, 193, 349]),
     (373, 7, [2, 13, 53, 101]), (379, 12, [5, 149, 193]), (383, 4, [5, 13, 37, 61]),
     (389, 8, [5, 13, 17, 137]), (397, 5, [2, 269, 293]), (401, 1, [2, 37, 41, 53]),
     (409, 9, [2, 13, 41, 157]), (419, 2, [5, 13, 37, 73]), (421, 1, [2, 13, 17, 401]),
     (431, 1, [2, 293, 317]), (433, 2, [17, 41, 269]), (439, 10, [29, 61, 109]),
     (443, 11, [2, 5, 73, 269]), (449, 6, [17, 29, 409]), (457, 3, [2, 13, 29, 277]),
     (461, 3, [2, 5, 53, 401]), (463, 1, [2, 5, 13, 17, 97]), (467, 1, [2, 5, 113, 193]),
     (479, 2, [5, 109, 421]), (487, 4, [5, 13, 41, 89]), (491, 9, [2, 17, 41, 173]),
     (499, 1, [2, 13, 61, 157]), (503, 6, [5, 13, 17, 229]), (509, 1, [2, 281, 461]),
     (521, 5, [2, 13, 53, 197]), (523, 2, [13, 53, 397])]
  have covers : ∀ t : Fin 524, t.val.Prime → 31 ≤ t.val →
      ∃ c ∈ table, c.1 = t.val := by
    dsimp only [table]
    decide
  have valid : ∀ c ∈ table, c.2.1 < c.1 ∧ c.2.2.prod = c.1 ^ 2 + c.2.1 ^ 2 ∧
      c.2.2.Nodup ∧ ∀ q ∈ c.2.2, q.Prime ∧ q < c.1 := by
    dsimp only [table]
    decide
  obtain ⟨⟨u, a, f⟩, hc, he⟩ := covers ⟨p, hhi⟩ hp hlo
  change u = p at he
  subst u
  obtain ⟨ha, hn, hf, hq⟩ := valid _ hc
  have hperm := Nat.primeFactorsList_unique hn (fun q h => (hq q h).1)
  have hpos : p ^ 2 + a ^ 2 ≠ 0 := by positivity
  refine ⟨a, ha, (Nat.squarefree_iff_nodup_primeFactorsList hpos).mpr
    (hperm.nodup_iff.mp hf), fun q hprime hd => ?_⟩
  exact (hq q (hperm.mem_iff.mpr ((Nat.mem_primeFactorsList hpos).mpr ⟨hprime, hd⟩))).2

/-- A family of candidate pairs on the two collision conics has size at most two. -/
lemma collision_bound {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (S : Finset (ℕ × ℕ))
    (hb : ∀ x ∈ S, 0 < x.1 ∧ 0 < x.2 ∧ x.2 < p ∧ 2*x.1 < p)
    (he : ∀ x ∈ S, p^2 + x.2^2 = 5*x.1^2 ∨ p^2 + x.2^2 = 10*x.1^2) :
    S.card ≤ 2 := by
  let d (x : ℕ × ℕ) := if p^2 + x.2^2 = 5*x.1^2 then 5 else 10
  have hd (x : ℕ × ℕ) (hx : x ∈ S) : p^2 + x.2^2 = d x * x.1^2 := by
    dsimp only [d]
    split_ifs with h
    · exact h
    · exact (he x hx).resolve_left h
  refine (Finset.card_le_card_of_injOn (t := {5, 10}) d ?_ ?_).trans Finset.card_le_two
  · intro x _
    by_cases h : p^2 + x.2^2 = 5*x.1^2 <;> simp [d, h]
  · intro x hx y hy hxy
    obtain ⟨_, ha, hap, hmp⟩ := hb x hx
    obtain ⟨hn, _, hcp, hnp⟩ := hb y hy
    have e := hd x hx
    rw [hxy] at e
    obtain ⟨hm, hc⟩ := conic_unique hp hp2 hn ha hap hcp hmp hnp e (hd y hy)
    exact Prod.ext hm hc

/-- The source's question with the squarefreeness condition omitted. -/
theorem exists_smooth_sum {p : ℕ} (hp : p.Prime) (hlo : 31 ≤ p) :
    ∃ a : ℕ, a < p ∧ ∀ q : ℕ, q.Prime → q ∣ p^2 + a^2 → q < p := by
  by_cases hsmall : p < 524
  · obtain ⟨a, ha, _, hq⟩ := small_cases hp hlo hsmall
    exact ⟨a, ha, hq⟩
  obtain ⟨m, s, hl, hu, hm5, hs⟩ := modulus_for_large_p (by omega : 500 ≤ p)
  obtain ⟨a, ha, hd⟩ := short_root p m s (by omega) (five_not_dvd hp (by omega)) hm5 hs
  obtain ⟨b, he, hb, hbp⟩ := cofactor_bounds hl hu ha hd
  exact ⟨a, ha.trans_lt hu, small_prime_factors (by omega) (by omega) hb hbp he (by omega)⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_443850.main := by
  intro h₁ h₂ p hp hlo
  by_cases hsmall : p < 524
  · exact small_cases hp hlo hsmall
  let M := (range p).filter fun m => m.Prime ∧ m % 4 = 1 ∧ p < 4*m ∧ 2*m < p
  let A := (M ×ˢ range p).filter fun x => x.2 ≤ 2*x.1 ∧ 5*x.1 ∣ p^2 + x.2^2
  let co (x : ℕ × ℕ) := (p^2 + x.2^2) / (5*x.1)
  let hits (x : ℕ × ℕ) := (if 5 ∣ co x then 1 else 0) +
    ((range ((co x).sqrt + 1)).filter fun q => q.Prime ∧ q^2 ∣ co x).card
  let Z := A.filter fun x => hits x = 0
  have hcount : 2 + ∑ x ∈ A, hits x < M.card := h₂ p hp (by omega)
  have hsupply : M.card ≤ A.card := by
    apply Finset.card_le_card_of_surjOn Prod.fst
    intro m hm
    obtain ⟨_, hmprime, hmod, hl, hu⟩ := Finset.mem_filter.mp (show m ∈ M from hm)
    obtain ⟨a, ha, hd⟩ := h₁ p m hp hlo hmprime hmod hl hu
    exact ⟨(m, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hm, Finset.mem_range.mpr (ha.trans_lt hu)⟩, ha, hd⟩, rfl⟩
  have hzsize : 2 < Z.card := many_zero_scores A hits (hcount.trans_le hsupply)
  have data_at (x : ℕ × ℕ) (hx : x ∈ A) :
      x.1.Prime ∧ p < 4*x.1 ∧ 2*x.1 < p ∧ 0 < x.2 ∧ x.2 < p ∧
      p^2 + x.2^2 = 5*x.1*co x ∧ 0 < co x ∧ co x < p := by
    obtain ⟨hprod, ha, hd⟩ := Finset.mem_filter.mp hx
    obtain ⟨hm, hap⟩ := Finset.mem_product.mp hprod
    obtain ⟨_, hprime, _, hl, hu⟩ := Finset.mem_filter.mp hm
    have hapos : 0 < x.2 := by
      by_contra! h
      have hx0 : x.2 = 0 := by omega
      have h5 : 5 ∣ p^2 := by simpa [hx0] using (dvd_mul_right 5 x.1).trans hd
      exact five_not_dvd hp (by omega) ((show Nat.Prime 5 by decide).dvd_of_dvd_pow h5)
    obtain ⟨b, he, hb, hbp⟩ := cofactor_bounds hl hu ha hd
    have hco : co x = b := by
      dsimp only [co]
      rw [he, Nat.mul_div_cancel_left _ (by omega : 0 < 5*x.1)]
    exact hco ▸ ⟨hprime, hl, hu, hapos, Finset.mem_range.mp hap, he, hb, hbp⟩
  by_contra hnone
  apply (not_le_of_gt hzsize)
  apply collision_bound hp (by omega)
  · intro x hx
    obtain ⟨hm, _, hu, ha, hap, _⟩ := data_at x (Finset.mem_filter.mp hx).1
    exact ⟨hm.pos, ha, hap, hu⟩
  · intro x hx
    obtain ⟨hxA, hz⟩ := Finset.mem_filter.mp hx
    obtain ⟨hm, hl, hu, _, hap, he, hb, hbp⟩ := data_at x hxA
    by_cases hmb : x.1 ∣ co x
    · exact collision_conic hp (by omega) hl hb hbp hmb he
    · have hsf := squarefree_from_zero_hits hm (by omega) hb hmb hz
      exact (hnone ⟨x.2, hap, he ▸ hsf, small_prime_factors (by omega)
        (by omega) hb hbp he hm.pos⟩).elim

end OMA.R_mo_443850_R1
