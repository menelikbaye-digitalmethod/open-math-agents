import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1
/- References:
S. W. Graham, Unitary perfect numbers with squarefree odd part, 1989, https://www.fq.math.ca/Scanned/27-4/graham.pdf
Repository proof Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H1.R2.H3.R1.H1.lean, path product and chain estimates.
Repository reduction PR 95383, Seven607 certificate, Mersenne estimate, and smooth reciprocal bound, https://github.com/lefttosolve2/open-math-agents/pull/95383
-/

/-! The simple-prime product bound for the 49 repeated-prime sets in the 607 branch. -/

namespace OMA.Seven607Product
open Finset

private theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

private theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

private theorem two_pow_of_no_odd_prime {M : ℕ} (h : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ M) :
    ∃ k, M = 2 ^ k := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd M with hk | ⟨p, hp, hpd, hodd⟩
  · exact hk
  · refine absurd hpd (h p hp ?_)
    rintro rfl
    exact absurd hodd (by decide)

private def core : Finset ℕ := {3, 5, 7, 19, 31, 223, 607}

private def fixed : Finset ℕ :=
  {65537, 4365089, 58689313, 38899171806337, 731762088686190817,
    7941317009635833532183463618657}

private def cases0 : List ℕ := [5749, 5839, 5851, 6037]

private def cases1 : List ℕ := [6079, 6121, 6151, 6211]

private def cases2 : List ℕ := [6217, 6229, 6271, 6277]

private def cases3 : List ℕ := [6301, 6361, 6379, 6421]

private def cases4 : List ℕ := [6427, 6547, 6691, 6709]

private def cases5 : List ℕ := [6841, 6961, 6967, 7219]

private def cases6 : List ℕ := [7297, 7369, 7411, 7507]

private def cases7 : List ℕ := [7537, 7561, 7621, 7639]

private def cases8 : List ℕ := [7681, 7687, 7867, 7951]

private def cases9 : List ℕ := [8017, 8167, 8191, 8209]

private def cases10 : List ℕ := [8329, 8527, 8539, 8629]

private def cases11 : List ℕ := [8941, 9091, 9109, 9319]

private def cases12 : List ℕ := [10321]

private def cases : List ℕ :=
  cases0 ++ cases1 ++ cases2 ++ cases3 ++ cases4 ++ cases5 ++ cases6 ++ cases7 ++ cases8 ++ cases9 ++ cases10 ++ cases11 ++ cases12

private structure Context (S P : Finset ℕ) : Prop where
  large : ∀ z ∈ S, 5749 ≤ z
  seed : core ⊆ P
  absent : 3967 ∉ P
  members : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ∉ S ∧ (q < 2100 → q ∈ core)
  closed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → ∀ q ∈ P, c ∣ q + 1 → c ∈ P
  unique : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → ∀ q ∈ P, ∀ r ∈ P,
    c ∣ q + 1 → c ∣ r + 1 → q = r
  square : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → ∀ q ∈ P, ¬ c * c ∣ q + 1

private def children (S : Finset ℕ) (q : ℕ) : Finset ℕ :=
  (q + 1).primeFactors.filter (fun d => d ≠ 2 ∧ d ∉ S)

private def child (S : Finset ℕ) (q : ℕ) : ℕ :=
  if h : (children S q).Nonempty then (children S q).max' h else 1

private theorem children_spec {S : Finset ℕ} {q d : ℕ} :
    d ∈ children S q ↔ d.Prime ∧ d ≠ 2 ∧ d ∉ S ∧ d ∣ q + 1 := by
  simp only [children, mem_filter, Nat.mem_primeFactors]
  tauto

private theorem child_spec {S P : Finset ℕ} (C : Context S P)
    {q : ℕ} (hq : q ∈ P) :
    (child S q ∈ P → (child S q).Prime ∧ child S q ≠ 2 ∧
      child S q ∉ S ∧ child S q ∣ q + 1) ∧
    (∀ d ∈ children S q, d ≤ child S q) ∧
    (child S q ∉ P → ∀ d : ℕ, d.Prime → d ≠ 2 → d ∣ q + 1 → d ∈ S) := by
  by_cases h : (children S q).Nonempty
  · rw [child, dif_pos h]
    have hs := children_spec.mp (max'_mem _ h)
    exact ⟨fun _ => hs, fun d hd => le_max' _ _ hd,
      fun hn => False.elim (hn (C.closed _ hs.1 hs.2.1 hs.2.2.1 q hq hs.2.2.2))⟩
  · rw [child, dif_neg h]
    exact ⟨fun hp => (Nat.not_prime_one (C.members _ hp).1).elim,
      fun d hd => (h ⟨d, hd⟩).elim,
      fun _ d hp h2 hd => by
        by_contra hn
        exact h ⟨d, children_spec.mpr ⟨hp, h2, hn, hd⟩⟩⟩

private theorem forced {S P : Finset ℕ} (C : Context S P) {q c : ℕ}
    (hq : q ∈ P) (hc : c ∣ q + 1) :
    (c = 3 → q = 5) ∧ (c = 5 → q = 19) ∧
      (c = 7 → q = 223) ∧ (c = 19 → q = 607) := by
  have apply_one (d r : ℕ) (hp : d.Prime) (h2 : d ≠ 2) (hl : d < 5749)
      (hr : r ∈ core) (hd : d ∣ r + 1) (he : c = d) : q = r := by
    apply C.unique d hp h2 (fun hm => (not_lt_of_ge (C.large d hm)) hl)
      q hq r (C.seed hr) (he ▸ hc) hd
  exact ⟨apply_one 3 5 (by decide) (by decide) (by decide) (by decide) (by decide),
    apply_one 5 19 (by decide) (by decide) (by decide) (by decide) (by decide),
    apply_one 7 223 (by decide) (by decide) (by decide) (by decide) (by decide),
    apply_one 19 607 (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private theorem big_of_child {S P : Finset ℕ} (C : Context S P)
    {q c : ℕ} (hq : q ∈ P) (hc : c.Prime) (hb : 31 ≤ c) (hd : 2 * c ∣ q + 1) :
    2100 ≤ q := by
  by_contra! hlow
  have hm := (C.members q hq).2.2.2 hlow
  have hge := Nat.le_of_dvd (Nat.succ_pos q) hd
  simp only [core, mem_insert, mem_singleton] at hm
  have hs : q = 223 ∨ q = 607 := by omega
  have hdiv := (dvd_mul_left c 2).trans hd
  rcases hs with rfl | rfl
  · change c ∣ 2 ^ 5 * 7 at hdiv
    rcases hc.dvd_mul.mp hdiv with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)
      omega
    · have he := Nat.le_of_dvd (by decide : 0 < 7) h
      omega
  · change c ∣ 2 ^ 5 * 19 at hdiv
    rcases hc.dvd_mul.mp hdiv with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)
      omega
    · have he := Nat.le_of_dvd (by decide : 0 < 19) h
      omega

-- Strip the factor twice the largest admissible divisor. The remaining odd part
-- is either 1 or 31 throughout a certified quotient window.
private theorem quotient_shape {S P : Finset ℕ} (C : Context S P)
    {q c k : ℕ} (hq : q ∈ P) (hchild : child S q = c)
    (hcP : c ∈ P) (hc31 : 31 ≤ c) (hk : k < 5749)
    (hsize : c ≤ 223 ∨ k < 223) (he : q + 1 = 2 * c * k) :
    (∃ j, k = 2 ^ j) ∨ (c ≠ 31 ∧ ∃ j, k = 31 * 2 ^ j) := by
  have hcs := (child_spec C hq).1 (hchild.symm ▸ hcP)
  rw [hchild] at hcs
  have hd : 2 * c ∣ q + 1 := ⟨k, he⟩
  have hbig := big_of_child C hq hcs.1 hc31 hd
  have hk0 : 0 < k := by
    by_contra! hn
    have hz : k = 0 := by omega
    rw [hz, mul_zero] at he
    omega
  have only31 (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrk : r ∣ k) :
      r = 31 ∧ r ≠ c := by
    have rle := Nat.le_of_dvd hk0 hrk
    have rn : r ∉ S := fun h => by have := C.large r h; omega
    have rd : r ∣ q + 1 := he ▸ hrk.trans (dvd_mul_left k (2 * c))
    have rm := C.closed r hr hr2 rn q hq rd
    have rmax := (child_spec C hq).2.1 r (children_spec.mpr ⟨hr, hr2, rn, rd⟩)
    rw [hchild] at rmax
    have rnc : r ≠ c := by
      intro h
      subst r
      apply C.square c hr hr2 rn q hq
      have ds := Nat.mul_dvd_mul_left c hrk
      rw [he, show 2 * c * k = 2 * (c * k) by ring]
      exact ds.trans (dvd_mul_left _ _)
    obtain ⟨a, b, d, e⟩ := forced C hq rd
    have rs : r < 223 := by rcases hsize with h | h <;> omega
    have rc := (C.members r rm).2.2.2 (by omega)
    simp only [core, mem_insert, mem_singleton] at rc
    exact ⟨by omega, rnc⟩
  by_cases h31 : 31 ∣ k
  · have cne := (only31 31 (by decide) (by decide) h31).2
    obtain ⟨l, hl⟩ := h31
    have hpure : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ l := by
      intro r hr hr2 hrl
      have h : r ∣ k := hl ▸ hrl.trans (dvd_mul_left l 31)
      obtain ⟨rfl, _⟩ := only31 r hr hr2 h
      apply C.square 31 (by decide) (by decide)
        (fun hs => by have := C.large 31 hs; omega) q hq
      rw [he, hl]
      exact (Nat.mul_dvd_mul_left 31 hrl).trans (dvd_mul_left _ _)
    obtain ⟨j, rfl⟩ := two_pow_of_no_odd_prime hpure
    exact Or.inr ⟨cne.symm, j, hl⟩
  · exact Or.inl (two_pow_of_no_odd_prime fun r hr hr2 h =>
      h31 ((only31 r hr hr2 h).1 ▸ h))

-- Entries store the continuation excess in units of 10⁻¹² and the quotient limit.
-- The two lists are indexed by the exponent of 2. Nonzero entries are proper
-- divisors witnessing compositeness. A zero entry asks for a direct bound.
private structure Row where
  child : ℕ
  budget : ℕ
  limit : ℕ
  pure : List ℕ
  with31 : List ℕ

private def rows0 : List Row := [
  ⟨3, 265313327454, 0, [], []⟩,
  ⟨5, 54427772878, 0, [], []⟩,
  ⟨7, 4485262709, 0, [], []⟩,
  ⟨19, 1706384234, 0, [], []⟩,
  ⟨31, 16677817, 1934, [0, 0, 0, 0, 0, 0, 0, 3, 59, 3, 0], []⟩]

private def rows1 : List Row := [
  ⟨223, 953500, 4702, [0, 0, 0, 3, 5, 3, 17, 3, 5, 3, 13, 3, 5], [5, 3, 29, 3, 5, 3, 7, 3]⟩,
  ⟨607, 58840838, 28, [0, 3, 5, 3, 0], []⟩,
  ⟨8191, 61985568, 1, [0], []⟩,
  ⟨11497, 50287387, 1, [0], []⟩,
  ⟨11677, 2071902, 41, [11, 3, 5, 3, 37, 3], [0]⟩]

private def rows2 : List Row := [
  ⟨11701, 11573220, 7, [7, 3, 0], []⟩,
  ⟨12073, 1294212, 64, [5, 3, 59, 3, 5, 3, 0], [5, 3]⟩,
  ⟨12157, 3427394, 24, [41, 3, 5, 3, 0], []⟩,
  ⟨12241, 41797999, 1, [0], []⟩,
  ⟨12301, 11085698, 7, [73, 3, 0], []⟩]

private def rows3 : List Row := [
  ⟨12421, 61300243, 1, [0], []⟩,
  ⟨12433, 946250, 84, [5, 3, 7, 3, 5, 3, 1013], [5, 3]⟩,
  ⟨12457, 1942170, 41, [7, 3, 5, 3, 157, 3], [0]⟩,
  ⟨12541, 3322448, 24, [7, 3, 41, 3, 0], []⟩,
  ⟨12553, 1244724, 64, [5, 3, 233, 3, 5, 3, 0], [5, 3]⟩]

private def rows4 : List Row := [
  ⟨12601, 1239983, 64, [11, 3, 7, 3, 269, 3, 0], [13, 3]⟩,
  ⟨12721, 1901864, 41, [13, 3, 149, 3, 7, 3], [0]⟩,
  ⟨12757, 3266192, 24, [31, 3, 5, 3, 0], []⟩,
  ⟨12841, 2512121, 31, [61, 3, 43, 3, 67], [0]⟩,
  ⟨12853, 1215671, 64, [5, 3, 7, 3, 5, 3, 0], [5, 3]⟩]

private def rows5 : List Row := [
  ⟨13093, 11337295, 6, [5, 3, 0], []⟩,
  ⟨13381, 945987, 78, [7, 3, 167, 3, 23, 3, 7], [13, 3]⟩,
  ⟨13417, 42857917, 1, [0], []⟩,
  ⟨13681, 64875200, 1, [0], []⟩,
  ⟨13921, 945185, 75, [11, 3, 17, 3, 13, 3, 71], [229, 3]⟩]

private def rows6 : List Row := [
  ⟨13933, 1121440, 64, [5, 3, 11, 3, 5, 3, 0], [5, 3]⟩,
  ⟨14437, 2886112, 24, [13, 3, 5, 3, 0], []⟩,
  ⟨14593, 951751, 71, [5, 3, 11, 3, 5, 3, 409], [5, 3]⟩,
  ⟨14737, 39018963, 1, [0], []⟩,
  ⟨14821, 51660791, 1, [0], []⟩]

private def rows7 : List Row := [
  ⟨15013, 9251328, 7, [5, 3, 0], []⟩,
  ⟨15073, 947770, 69, [5, 3, 37, 3, 5, 3, 13], [5, 3]⟩,
  ⟨15121, 34134426, 1, [0], []⟩,
  ⟨15241, 950907, 68, [11, 3, 13, 3, 7, 3, 127], [179, 3]⟩,
  ⟨15277, 37639698, 1, [0], []⟩]

private def rows8 : List Row := [
  ⟨15361, 9041739, 7, [31, 3, 0], []⟩,
  ⟨15373, 942742, 68, [5, 3, 7, 3, 5, 3, 337], [5, 3]⟩,
  ⟨15733, 8827949, 7, [5, 3, 0], []⟩,
  ⟨15901, 12774519, 4, [7, 3, 0], []⟩,
  ⟨16033, 945022, 65, [5, 3, 47, 3, 5, 3, 17], [5, 3]⟩]

private def rows9 : List Row := [
  ⟨16333, 956654, 63, [5, 3, 13, 3, 5, 3], [5, 3]⟩,
  ⟨16381, 939176, 64, [181, 3, 7, 3, 19, 3, 233], [683, 3]⟩,
  ⟨16417, 31408979, 1, [0], []⟩,
  ⟨16657, 952935, 62, [7, 3, 5, 3, 433, 3], [13, 3]⟩,
  ⟨17053, 945819, 61, [5, 3, 7, 3, 5, 3], [5]⟩]

private def rows10 : List Row := [
  ⟨17077, 1888981, 31, [7, 3, 5, 3, 367], [0]⟩,
  ⟨17257, 29909283, 1, [0], []⟩,
  ⟨17881, 947888, 58, [11, 3, 53, 3, 409, 3], [17]⟩,
  ⟨18181, 1774277, 31, [13, 3, 37, 3, 7], [0]⟩,
  ⟨18217, 28394142, 1, [0], []⟩]

private def rows11 : List Row := [
  ⟨18637, 27754239, 1, [0], []⟩,
  ⟨19423, 7355106, 7, [5, 3, 0], []⟩,
  ⟨20641, 37268517, 1, [0], []⟩,
  ⟨22993, 6795594, 6, [5, 3, 0], []⟩,
  ⟨24481, 949955, 42, [11, 3, 151, 3, 7, 3], [83]⟩]

private def rows12 : List Row := [
  ⟨24841, 21043367, 1, [0], []⟩,
  ⟨26833, 5590164, 6, [5, 3, 0], []⟩,
  ⟨27361, 28325792, 1, [0], []⟩,
  ⟨29473, 5089431, 6, [5, 3, 0], []⟩,
  ⟨29641, 17923132, 1, [0], []⟩]

private def rows13 : List Row := [
  ⟨30241, 1066701, 31, [31, 3, 7, 3, 239], [0]⟩,
  ⟨30553, 4909527, 6, [5, 3, 0], []⟩,
  ⟨32833, 951788, 31, [5, 3, 31, 3, 5], [5]⟩,
  ⟨34513, 934666, 30, [5, 3, 43, 3, 5], []⟩,
  ⟨36433, 946472, 28, [5, 3, 383, 3, 5], []⟩]

private def rows14 : List Row := [
  ⟨37273, 925142, 28, [5, 3, 37, 3, 5], []⟩,
  ⟨37633, 949017, 27, [5, 3, 7, 3, 5], []⟩,
  ⟨41281, 13043981, 1, [0], []⟩,
  ⟨46807, 928885, 22, [13, 3, 5, 3, 167], []⟩,
  ⟨49207, 1270147, 15, [7, 3, 5, 3], []⟩]

private def rows15 : List Row := [
  ⟨49681, 914929, 21, [67, 3, 53, 3, 7], []⟩,
  ⟨49831, 15887286, 1, [0], []⟩,
  ⟨51031, 10688805, 1, [0], []⟩,
  ⟨53527, 10275295, 1, [0], []⟩,
  ⟨54721, 10051088, 1, [0], []⟩]

private def rows16 : List Row := [
  ⟨54727, 10049985, 1, [0], []⟩,
  ⟨57751, 1082234, 16, [19, 3, 7, 3, 0], []⟩,
  ⟨59281, 1054302, 16, [53, 3, 41, 3, 0], []⟩,
  ⟨63487, 926546, 16, [7, 3, 5, 3, 1051], []⟩,
  ⟨63607, 924798, 16, [23, 3, 5, 3, 13], []⟩]

private def rows17 : List Row := [
  ⟨68311, 8234467, 1, [0], []⟩,
  ⟨69031, 905392, 15, [7, 3, 29, 3], []⟩,
  ⟨71527, 7864226, 1, [0], []⟩,
  ⟨72727, 916671, 14, [7, 3, 5, 3], []⟩,
  ⟨72871, 914860, 14, [17, 3, 7, 3], []⟩]

private def rows18 : List Row := [
  ⟨74551, 10898700, 1, [0], []⟩,
  ⟨82561, 931713, 12, [11, 3, 37, 3], []⟩,
  ⟨82567, 7569668, 1, [0], []⟩,
  ⟨93607, 890248, 11, [13, 3, 5, 3], []⟩,
  ⟨97927, 928337, 10, [7, 3, 5, 3], []⟩]

private def rows19 : List Row := [
  ⟨98407, 923809, 10, [97, 3, 5, 3], []⟩,
  ⟨99367, 5870529, 1, [0], []⟩,
  ⟨99661, 5853211, 1, [0], []⟩,
  ⟨102061, 890734, 10, [43, 3, 7, 3], []⟩,
  ⟨104743, 1790100, 5, [5, 3, 0], []⟩]

private def rows20 : List Row := [
  ⟨107053, 934118, 9, [5, 3, 859, 3], []⟩,
  ⟨109441, 913736, 9, [13, 3, 263, 3], []⟩,
  ⟨109453, 913635, 9, [5, 3, 7, 3], []⟩,
  ⟨120103, 925133, 8, [5, 3, 17, 3], []⟩,
  ⟨122887, 904174, 8, [11, 3, 5, 3], []⟩]

private def rows21 : List Row := [
  ⟨125863, 882795, 8, [5, 3, 181, 3], []⟩,
  ⟨127207, 4913277, 1, [0], []⟩,
  ⟨131071, 847718, 8, [11, 3, 13, 3], []⟩,
  ⟨136621, 914941, 7, [17, 3, 31], []⟩,
  ⟨143053, 873803, 7, [5, 3, 7], []⟩]

private def rows22 : List Row := [
  ⟨149101, 4191808, 1, [0], []⟩,
  ⟨155383, 919389, 6, [5, 3, 89], []⟩,
  ⟨165133, 1513934, 4, [5, 3, 0], []⟩,
  ⟨183943, 1359119, 4, [5, 3, 0], []⟩,
  ⟨193183, 862741, 5, [5, 3, 43], []⟩]

private def rows23 : List Row := [
  ⟨194527, 856780, 5, [7, 3, 5], []⟩,
  ⟨196831, 1270127, 4, [19, 3, 0], []⟩,
  ⟨198733, 838647, 5, [5, 3, 11], []⟩,
  ⟨198943, 837762, 5, [5, 3, 599], []⟩,
  ⟨199321, 836173, 5, [271, 3, 13], []⟩]

private def rows24 : List Row := [
  ⟨200671, 3322199, 1, [0], []⟩,
  ⟨205663, 810388, 5, [5, 3, 11], []⟩,
  ⟨214663, 931694, 4, [5, 3, 7], []⟩,
  ⟨218887, 913715, 4, [7, 3, 5], []⟩,
  ⟨235783, 848239, 4, [5, 3, 19], []⟩]

private def rows25 : List Row := [
  ⟨237151, 843346, 4, [59, 3, 13], []⟩,
  ⟨241183, 829247, 4, [5, 3, 73], []⟩,
  ⟨241951, 826615, 4, [11, 3, 127], []⟩,
  ⟨243871, 2733694, 1, [0], []⟩,
  ⟨244423, 818255, 4, [5, 3, 29], []⟩]

private def rows26 : List Row := [
  ⟨245983, 813065, 4, [5, 3, 227], []⟩,
  ⟨253951, 2625186, 1, [0], []⟩,
  ⟨254413, 982656, 3, [5, 3], []⟩,
  ⟨262111, 2543459, 1, [0], []⟩,
  ⟨262147, 953665, 3, [7, 3], []⟩]

private def rows27 : List Row := [
  ⟨272863, 916212, 3, [5, 3], []⟩,
  ⟨298201, 838362, 3, [13, 3], []⟩,
  ⟨330247, 2271033, 1, [0], []⟩,
  ⟨330271, 756955, 3, [7, 3], []⟩,
  ⟨389023, 856849, 2, [5, 3], []⟩]

private def rows28 : List Row := [
  ⟨391711, 1914681, 1, [0], []⟩,
  ⟨401311, 830612, 2, [17, 3], []⟩,
  ⟨401341, 830550, 2, [11, 3], []⟩,
  ⟨408223, 816548, 2, [5, 3], []⟩,
  ⟨461983, 721528, 2, [5, 3], []⟩]

private def rows29 : List Row := [
  ⟨487741, 683424, 2, [13, 3], []⟩,
  ⟨507901, 656297, 2, [17, 3], []⟩,
  ⟨524221, 635865, 2, [17, 3], []⟩,
  ⟨524287, 1430517, 1, [0], []⟩,
  ⟨602143, 830369, 1, [5], []⟩]

private def rows30 : List Row := [
  ⟨660493, 757011, 1, [5], []⟩,
  ⟨723973, 690634, 1, [5], []⟩,
  ⟨735871, 679468, 1, [17], []⟩,
  ⟨770101, 649266, 1, [13], []⟩,
  ⟨772333, 647390, 1, [5], []⟩]

private def rows31 : List Row := [
  ⟨777541, 643054, 1, [11], []⟩,
  ⟨778111, 642583, 1, [79], []⟩,
  ⟨783421, 638227, 1, [29], []⟩,
  ⟨783487, 638174, 1, [373], []⟩,
  ⟨788701, 633955, 1, [7], []⟩]

private def rows32 : List Row := [
  ⟨795007, 628926, 1, [23], []⟩,
  ⟨797311, 627109, 1, [7], []⟩,
  ⟨837943, 596700, 1, [5], []⟩,
  ⟨924031, 541108, 1, [67], []⟩,
  ⟨937501, 533334, 1, [971], []⟩]

private def rows33 : List Row := [
  ⟨943231, 530094, 1, [523], []⟩,
  ⟨977791, 511357, 1, [499], []⟩,
  ⟨1048573, 476839, 1, [5], []⟩]

private def rows : List Row :=
  rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7 ++ rows8 ++ rows9 ++ rows10 ++ rows11 ++ rows12 ++ rows13 ++ rows14 ++ rows15 ++ rows16 ++ rows17 ++ rows18 ++ rows19 ++ rows20 ++ rows21 ++ rows22 ++ rows23 ++ rows24 ++ rows25 ++ rows26 ++ rows27 ++ rows28 ++ rows29 ++ rows30 ++ rows31 ++ rows32 ++ rows33

private def factor (q : ℕ) : ℚ := 1 + 1 / (q : ℚ)

private def weight (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

private def continuation (n : ℕ) : ℚ := 1 + (n : ℚ) / 1000000000000

private def beta (q : ℕ) : ℚ :=
  if q = 127 then 1
  else match rows.find? (fun r => r.child == q) with
    | none => weight q
    | some r => min (weight q) (factor q * continuation r.budget)

private theorem beta_upper {q : ℕ} (h : 2 ≤ q) : beta q ≤ weight q := by
  unfold beta
  split
  · subst q
    norm_num [weight]
  · split
    · rfl
    · exact min_le_left _ _

private theorem factor_le_beta {q : ℕ} (h : 2 ≤ q) (hn : q ≠ 127) : factor q ≤ beta q := by
  have hw : factor q ≤ weight q := one_add_le_B h
  rw [beta, if_neg hn]
  split
  · exact hw
  · apply le_min hw
    have hf : 0 ≤ factor q := by unfold factor; positivity
    change factor q ≤ factor q * (1 + (_ : ℚ) / 1000000000000)
    exact le_mul_of_one_le_right hf (le_add_of_nonneg_right (by positivity))

private theorem beta_one {q : ℕ} (h : 2 ≤ q) : 1 ≤ beta q := by
  by_cases e : q = 127
  · simp [beta, e]
  · exact (show 1 ≤ factor q by unfold factor; exact le_add_of_nonneg_right (by positivity)).trans (factor_le_beta h e)

private def checkCase (r : Row) (a j d : ℕ) : Bool :=
  let q := 2 * r.child * (a * 2 ^ j) - 1
  if 1 < d then decide (d < q ∧ q % d = 0)
  else decide (q < 2100 ∨ q = 3967 ∨ beta q ≤ continuation r.budget)

private def checkGrid (r : Row) (a j : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => checkCase r a j d && checkGrid r a (j + 1) ds

private def checkRow (r : Row) : Bool :=
  if r.child = 3 then decide (beta 5 ≤ continuation r.budget)
  else if r.child = 5 then decide (beta 19 ≤ continuation r.budget)
  else if r.child = 7 then decide (beta 223 ≤ continuation r.budget)
  else if r.child = 19 then decide (beta 607 ≤ continuation r.budget)
  else
    decide (31 ≤ r.child ∧ r.limit < 5749 ∧ (r.child ≤ 223 ∨ r.limit < 223) ∧
      r.limit < 2 ^ r.pure.length ∧
      (r.child = 31 ∨ r.limit < 31 * 2 ^ r.with31.length) ∧
      weight (2 * r.child * (r.limit + 1) - 1) ≤ continuation r.budget) &&
    checkGrid r 1 0 r.pure && checkGrid r 31 0 r.with31

private theorem checkCase_sound {r : Row} {a j d : ℕ} (h : checkCase r a j d = true)
    {q : ℕ} (he : q = 2 * r.child * (a * 2 ^ j) - 1)
    (hp : q.Prime) (hb : 2100 ≤ q) (hn : q ≠ 3967) :
    beta q ≤ continuation r.budget := by
  unfold checkCase at h
  rw [← he] at h
  split at h
  · rename_i hd
    obtain ⟨hlt, hdiv⟩ := of_decide_eq_true h
    have he := (Nat.prime_def_lt.mp hp).2 d hlt (Nat.dvd_of_mod_eq_zero hdiv)
    omega
  · rcases (of_decide_eq_true h) with low | eq | cap
    · omega
    · exact (hn eq).elim
    · exact cap

private theorem checkGrid_sound {r : Row} {a start : ℕ} {ds : List ℕ}
    (h : checkGrid r a start ds = true) {j q : ℕ} (hj : j < ds.length)
    (he : q = 2 * r.child * (a * 2 ^ (start + j)) - 1)
    (hp : q.Prime) (hb : 2100 ≤ q) (hn : q ≠ 3967) :
    beta q ≤ continuation r.budget := by
  induction ds generalizing start j with
  | nil => simp at hj
  | cons d ds ih =>
    simp only [checkGrid, Bool.and_eq_true] at h
    obtain ⟨hd, hds⟩ := h
    cases j with
    | zero => exact checkCase_sound hd (by simpa using he) hp hb hn
    | succ j =>
      apply ih hds (j := j) (by simpa using hj) _
      rw [show start + 1 + j = start + (j + 1) by omega]
      exact he

private theorem checkRow_sound {r : Row} (hr : checkRow r = true)
    {S P : Finset ℕ} (C : Context S P) {q : ℕ} (hq : q ∈ P)
    (hc : child S q = r.child) (hm : r.child ∈ P) :
    beta q ≤ continuation r.budget := by
  have hspec := (child_spec C hq).1 (hc.symm ▸ hm)
  rw [hc] at hspec
  have f := forced C hq hspec.2.2.2
  unfold checkRow at hr
  split at hr
  · rw [f.1 (by assumption)]
    exact of_decide_eq_true hr
  split at hr
  · rw [f.2.1 (by assumption)]
    exact of_decide_eq_true hr
  split at hr
  · rw [f.2.2.1 (by assumption)]
    exact of_decide_eq_true hr
  split at hr
  · rw [f.2.2.2 (by assumption)]
    exact of_decide_eq_true hr
  simp only [Bool.and_eq_true] at hr
  obtain ⟨⟨hd, hpure⟩, h31⟩ := hr
  obtain ⟨hge, hlim, hsize, hpow, hpow31, htail⟩ := of_decide_eq_true hd
  have hqspec := C.members q hq
  have hdiv : 2 * r.child ∣ q + 1 := by
    have heven : 2 ∣ q + 1 := by
      rcases hqspec.1.eq_two_or_odd with h | h
      · exact (hqspec.2.1 h).elim
      · omega
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
      ((Nat.coprime_primes Nat.prime_two hspec.1).mpr hspec.2.1.symm) heven hspec.2.2.2
  have hbig := big_of_child C hq hspec.1 hge hdiv
  have hn : q ≠ 3967 := fun e => C.absent (e ▸ hq)
  obtain ⟨k, hk⟩ := hdiv
  by_cases hsmall : k ≤ r.limit
  · rcases quotient_shape C hq hc hm hge (lt_of_le_of_lt hsmall hlim)
      (hsize.imp_right (lt_of_le_of_lt hsmall)) hk with ⟨j, he⟩ | ⟨hne, j, he⟩
    · have hj : j < r.pure.length := by
        by_contra! hlen
        have pp := Nat.pow_le_pow_right (by decide : 0 < 2) hlen
        omega
      apply checkGrid_sound hpure hj _ hqspec.1 hbig hn
      simp only [zero_add, one_mul]
      rw [he] at hk
      omega
    · have hj : j < r.with31.length := by
        by_contra! hlen
        have pp := Nat.pow_le_pow_right (by decide : 0 < 2) hlen
        rcases hpow31 with e | hp
        · exact hne e
        · omega
      apply checkGrid_sound h31 hj _ hqspec.1 hbig hn
      simp only [zero_add]
      rw [he] at hk
      omega
  · have hlow : 2 * r.child * (r.limit + 1) ≤ q + 1 :=
      hk ▸ Nat.mul_le_mul_left (2 * r.child) (by omega)
    have ha : 2 ≤ 2 * r.child * (r.limit + 1) - 1 := by
      have hh := Nat.le_mul_of_pos_right (2 * r.child) (by omega : 0 < r.limit + 1)
      omega
    exact (beta_upper hqspec.1.two_le).trans ((B_anti ha (by omega)).trans htail)
private theorem checked0 : rows0.all checkRow = true := by decide +kernel

private theorem checked1 : rows1.all checkRow = true := by decide +kernel

private theorem checked2 : rows2.all checkRow = true := by decide +kernel

private theorem checked3 : rows3.all checkRow = true := by decide +kernel

private theorem checked4 : rows4.all checkRow = true := by decide +kernel

private theorem checked5 : rows5.all checkRow = true := by decide +kernel

private theorem checked6 : rows6.all checkRow = true := by decide +kernel

private theorem checked7 : rows7.all checkRow = true := by decide +kernel

private theorem checked8 : rows8.all checkRow = true := by decide +kernel

private theorem checked9 : rows9.all checkRow = true := by decide +kernel

private theorem checked10 : rows10.all checkRow = true := by decide +kernel

private theorem checked11 : rows11.all checkRow = true := by decide +kernel

private theorem checked12 : rows12.all checkRow = true := by decide +kernel

private theorem checked13 : rows13.all checkRow = true := by decide +kernel

private theorem checked14 : rows14.all checkRow = true := by decide +kernel

private theorem checked15 : rows15.all checkRow = true := by decide +kernel

private theorem checked16 : rows16.all checkRow = true := by decide +kernel

private theorem checked17 : rows17.all checkRow = true := by decide +kernel

private theorem checked18 : rows18.all checkRow = true := by decide +kernel

private theorem checked19 : rows19.all checkRow = true := by decide +kernel

private theorem checked20 : rows20.all checkRow = true := by decide +kernel

private theorem checked21 : rows21.all checkRow = true := by decide +kernel

private theorem checked22 : rows22.all checkRow = true := by decide +kernel

private theorem checked23 : rows23.all checkRow = true := by decide +kernel

private theorem checked24 : rows24.all checkRow = true := by decide +kernel

private theorem checked25 : rows25.all checkRow = true := by decide +kernel

private theorem checked26 : rows26.all checkRow = true := by decide +kernel

private theorem checked27 : rows27.all checkRow = true := by decide +kernel

private theorem checked28 : rows28.all checkRow = true := by decide +kernel

private theorem checked29 : rows29.all checkRow = true := by decide +kernel

private theorem checked30 : rows30.all checkRow = true := by decide +kernel

private theorem checked31 : rows31.all checkRow = true := by decide +kernel

private theorem checked32 : rows32.all checkRow = true := by decide +kernel

private theorem checked33 : rows33.all checkRow = true := by decide +kernel

private theorem all_append_checked {α : Type} {f : α → Bool} {a b : List α}
    (ha : a.all f = true) (hb : b.all f = true) : (a ++ b).all f = true := by
  rw [List.all_append, ha, hb]
  rfl

private theorem checked : rows.all checkRow = true :=
  all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked
    (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked
    (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked
    (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked
    (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked
    (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked
    (all_append_checked (all_append_checked (all_append_checked checked0 checked1) checked2) checked3)
    checked4) checked5) checked6) checked7) checked8) checked9) checked10) checked11) checked12) checked13)
    checked14) checked15) checked16) checked17) checked18) checked19) checked20) checked21) checked22)
    checked23) checked24) checked25) checked26) checked27) checked28) checked29) checked30) checked31)
    checked32) checked33

private theorem beta_step {S P : Finset ℕ} (C : Context S P)
    {q : ℕ} (hq : q ∈ P) (hm : child S q ∈ P) :
    factor (child S q) * beta q ≤ beta (child S q) := by
  let c := child S q
  have hn : c ≠ 127 := by
    intro he
    have h := (C.members c hm).2.2.2 (by omega)
    exact (by decide : 127 ∉ core) (he ▸ h)
  have hqspec := C.members q hq
  have hc := (child_spec C hq).1 hm
  have hgen : factor c * beta q ≤ weight c :=
    (mul_le_mul_of_nonneg_left (beta_upper hqspec.1.two_le) (by unfold factor; positivity)).trans
      (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 hqspec.1 hqspec.2.1 hc.2.2.2))
  change factor c * beta q ≤ beta c
  conv_rhs => rw [beta, if_neg hn]
  split
  · exact hgen
  · rename_i r hr
    have hmrow := List.mem_of_find?_eq_some hr
    have hcmp : (r.child == c) = true :=
      List.find?_some (p := fun r : Row => r.child == c) hr
    have hrow : r.child = c := beq_iff_eq.mp hcmp
    have hbound := checkRow_sound (List.all_eq_true.mp checked r hmrow) C hq hrow.symm
      (hrow.symm ▸ hm)
    exact le_min hgen (mul_le_mul_of_nonneg_left hbound (by unfold factor; positivity))

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2

-- Bound a fiber of roots with odd part u using the first admissible powers
-- and a geometric estimate for all larger powers.
private def raw (u : ℕ) : ℚ :=
  if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)

private def wheelFactors : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 61, 89,
    101, 127, 131, 151, 163, 167, 181, 191, 193, 227, 233, 239, 251, 311, 389, 421]

private def wheel : ℕ := wheelFactors.prod

private theorem prime_wheel {p : ℕ} (hp : p.Prime) (lo : 421 < p) :
    Nat.gcd p wheel = 1 := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  obtain ⟨d, hmem, hdiv⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  have bounds : wheelFactors.all (fun d => decide (0 < d ∧ d ≤ 421)) = true := by decide
  obtain ⟨dpos, dle⟩ := of_decide_eq_true (List.all_eq_true.mp bounds d hmem)
  exact (not_le_of_gt lo) ((Nat.le_of_dvd dpos hdiv).trans dle)

private def depth (u : ℕ) : ℕ := if u = 65537 then 5 else 8

private def front (u : ℕ) : Finset ℕ :=
  ((Finset.Icc 1 (depth u)).image (fun k : ℕ => 2 ^ k * u - 1)).filter
    (fun q => (q + 1) % 3 = 2 ∧ Nat.gcd q wheel = 1)

private def refined (u : ℕ) : ℚ :=
  (∏ q ∈ front u, beta q) * (1 + raw (2 ^ depth u * u)) - 1

private def leafFee (u : ℕ) : ℚ :=
  if 5749 ≤ u ∧ u ≤ 65537 then min (raw u) (refined u) else raw u

private theorem raw_nonnegative {u : ℕ} (hu : 3 ≤ u) : 0 ≤ raw u := by
  have uq : (3 : ℚ) ≤ u := by exact_mod_cast hu
  dsimp only [raw]
  split_ifs <;> apply div_nonneg (by norm_num) <;> linarith

private theorem front_size {u q : ℕ} (hu : 3 ≤ u) (hm : q ∈ front u) : 2 ≤ q := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm).1
  have ge := Nat.le_mul_of_pos_left u (show 0 < 2 ^ k by positivity)
  omega

private theorem leafFee_nonnegative {u : ℕ} (hu : 3 ≤ u) : 0 ≤ leafFee u := by
  unfold leafFee
  split_ifs
  · apply le_min (raw_nonnegative hu)
    have a : 1 ≤ ∏ q ∈ front u, beta q :=
      Finset.one_le_prod fun q h => beta_one (front_size hu h)
    have b := raw_nonnegative (show 3 ≤ 2 ^ depth u * u from
      hu.trans (Nat.le_mul_of_pos_left u (by positivity)))
    unfold refined
    nlinarith [mul_nonneg (zero_le_one.trans a) b]
  · exact raw_nonnegative hu

private theorem leafFee_le (u : ℕ) : leafFee u ≤ raw u := by
  unfold leafFee
  split_ifs
  · exact min_le_left _ _
  · rfl

private theorem fiber {u : ℕ} (hu : 3 ≤ u) (mod : u % 3 ≠ 0) (Q : Finset ℕ)
    (prime : ∀ q ∈ Q, q.Prime)
    (data : ∀ q ∈ Q, (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, beta q ≤ 1 + leafFee u := by
  have upper (T : Finset ℕ) (hT : T ⊆ Q) :
      ∏ q ∈ T, beta q ≤ ∏ q ∈ T, weight q :=
    Finset.prod_le_prod
      (fun q hq => zero_le_one.trans (beta_one (prime q (hT hq)).two_le))
      (fun q hq => beta_upper (prime q (hT hq)).two_le)
  have old : ∏ q ∈ Q, beta q ≤ 1 + raw u :=
    (upper Q subset_rfl).trans (fiber3 hu mod Q data)
  by_cases cut : 5749 ≤ u ∧ u ≤ 65537
  · suffices strong : ∏ q ∈ Q, beta q ≤ 1 + refined u by
      simp only [leafFee, if_pos cut, add_min]
      exact le_min old strong
    let A := Q.filter (fun q => q ∈ front u)
    let B := Q.filter (fun q => q ∉ front u)
    have tail : ∏ q ∈ B, beta q ≤ 1 + raw (2 ^ depth u * u) := by
      refine (upper B (Finset.filter_subset _ _)).trans ?_
      have hu' : 3 ≤ 2 ^ depth u * u :=
        hu.trans (Nat.le_mul_of_pos_left u (by positivity))
      have hmod : (2 ^ depth u * u) % 3 ≠ 0 := by
        have hd : 2 ^ depth u % 3 ≠ 0 := by
          dsimp [depth]
          split <;> decide
        rw [Nat.mul_mod]
        have h₂ := Nat.mod_lt (2 ^ depth u) (by decide : 0 < 3)
        have h₃ := Nat.mod_lt u (by decide : 0 < 3)
        interval_cases h₁ : 2 ^ depth u % 3 <;> interval_cases h₄ : u % 3 <;>
          simp_all
      apply fiber3 hu' hmod
      intro q hq
      obtain ⟨inside, out⟩ := Finset.mem_filter.mp hq
      obtain ⟨res, k, pos, eq⟩ := data q inside
      refine ⟨res, ?_⟩
      have ge : depth u < k := by
        by_contra! le
        apply out
        have high : 421 < q := by
          have hh := Nat.le_mul_of_pos_left u (show 0 < 2 ^ k by positivity)
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
          ⟨k, Finset.mem_Icc.mpr ⟨pos, le⟩, by omega⟩, res, prime_wheel (prime q inside) high⟩
      refine ⟨k - depth u, by omega, ?_⟩
      rwa [← Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : depth u ≤ k)]
    have sub : A ⊆ front u := fun q h => (Finset.mem_filter.mp h).2
    have hd : ∏ q ∈ A, beta q ≤ ∏ q ∈ front u, beta q :=
      Finset.prod_le_prod_of_subset_of_one_le sub
        (fun q h => zero_le_one.trans (beta_one (front_size hu (sub h))))
        (fun q h _ => beta_one (front_size hu h))
    have hb : 0 ≤ ∏ q ∈ B, beta q := Finset.prod_nonneg fun q h =>
      zero_le_one.trans (beta_one (prime q (Finset.mem_filter.mp h).1).two_le)
    have hf : 0 ≤ ∏ q ∈ front u, beta q := Finset.prod_nonneg fun q h =>
      zero_le_one.trans (beta_one (front_size hu h))
    have bound := mul_le_mul hd tail hb hf
    rw [Finset.prod_filter_mul_prod_filter_not Q (fun q => q ∈ front u) beta] at bound
    dsimp only [refined]
    linarith only [bound]
  · simpa only [leafFee, if_neg cut] using old

private theorem smooth_leaf_product {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, leafFee u ≤ D)
    (L : Finset ℕ)
    (prime : ∀ q ∈ L, q.Prime)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, beta q ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2
    omega
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ leafFee u := fun u hu' => leafFee_nonnegative (h3 u hu').1
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + leafFee u)
    (fun _ _ => Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (beta_one (prime x (Finset.mem_filter.mp hx).1).two_le))
    (fun u hu' => ?_)).trans ?_
  · exact fiber (h3 u hu').1 (h3 u hu').2.1 _ (fun q hq => prime q (Finset.mem_filter.mp hq).1) (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨(hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7.one_sub_sum_mul_prod_le U (fun u : ℕ => leafFee u) hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + leafFee u) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤ 1 - ∑ u ∈ U, leafFee u := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

private def mersenneCap : ℚ :=
  (beta 3 * beta 7 * beta 31 * beta 127) *
  (beta 8191 * beta 131071 * beta 524287 * (536870912 / 536870911))

private def coefficient : ℚ := 4 / 3 * (7866 / 7862)

private def defect (S : Finset ℕ) : ℚ :=
  coefficient * ((∏ z ∈ S, (z : ℚ) / (z - 1)) - 1) -
  ∑ z ∈ S, (coefficient / z - leafFee z)

private def multiplier (S : Finset ℕ) : ℚ :=
  (1 + 1 / (2 : ℚ) ^ 80) * ∏ z ∈ S, (1 + 1 / (z : ℚ) ^ 2)

-- Combine the disjoint paths and the two classes of path minima.
private theorem product_bound {S P : Finset ℕ} (C : Context S P)
    (hS : ∀ z ∈ S, z.Prime ∧ 5749 ≤ z) (hD : defect S < 1) :
    ∏ q ∈ P, factor q ≤ mersenneCap * (1 / (1 - defect S)) := by
  let L := P.filter (fun q => child S q ∉ P)
  let oddPart (q : ℕ) : ℕ := (q + 1) / 2 ^ (q + 1).factorization 2
  let M := L.filter (fun q => oddPart q = 1)
  let Z := L.filter (fun q => oddPart q ≠ 1)
  have hsubset : L ⊆ P := Finset.filter_subset _ _
  have primeL (q : ℕ) (hq : q ∈ L) : q.Prime := (C.members q (hsubset hq)).1
  have h127 : 127 ∉ P := fun hp =>
    (by decide : 127 ∉ core) ((C.members 127 hp).2.2.2 (by decide))
  have path : ∏ q ∈ P, factor q ≤ ∏ q ∈ L, beta q := by
    refine path_bound (child S) beta P.card P rfl (fun q hq => (C.members q hq).1.pos)
      ?_ ?_ (fun q hq => factor_le_beta (C.members q hq).1.two_le (fun eq => h127 (eq ▸ hq)))
      (fun q hq hm => beta_step C hq hm)
    · intro q hq hm
      obtain ⟨hp, h2, _, hd⟩ := (child_spec C hq).1 hm
      have htwo := two_mul_le hp h2 (C.members q hq).1 (C.members q hq).2.1 hd
      have := hp.two_le
      omega
    · intro q hq r hr hm he
      obtain ⟨hp, h2, hs, hd⟩ := (child_spec C hq).1 hm
      have hrd := ((child_spec C hr).1 (he ▸ hm)).2.2.2
      exact C.unique _ hp h2 hs q hq r hr hd (he.symm ▸ hrd)
  have mersenne : ∏ q ∈ M, beta q ≤ mersenneCap := by
    refine Seven607.mersenne_bound19 beta M
      (fun q h => primeL q (Finset.mem_filter.mp h).1) ?_ ?_
      ⟨beta_one (by decide), beta_one (by decide), beta_one (by decide), beta_one (by decide)⟩
      (beta_one (by decide)) (beta_one (by decide)) (beta_one (by decide))
    · intro q hq
      have hu := (Finset.mem_filter.mp hq).2
      have hf := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
      change 2 ^ (q + 1).factorization 2 * oddPart q = q + 1 at hf
      exact ⟨_, by rw [hu, mul_one] at hf; exact hf.symm⟩
    · intro q hq
      have h := (primeL q (Finset.mem_filter.mp hq).1).two_le
      exact ⟨zero_lt_one.trans_le (beta_one h), beta_upper h⟩
  have smooth : ∏ q ∈ Z, beta q ≤ 1 / (1 - defect S) := by
    apply smooth_leaf_product (N := S)
      (fun z hz => ⟨(hS z hz).1, (by decide : 2100 ≤ 5749).trans (hS z hz).2⟩)
      (defect S) hD
    · intro U hU
      exact Seven607.discounted_sum leafFee (@leafFee_nonnegative) leafFee_le
        (fun z hz => ⟨(hS z hz).1, (by decide : 2622 ≤ 5749).trans (hS z hz).2⟩)
        (Finset.Subset.refl S) U hU
    · exact fun q hq => primeL q (Finset.mem_filter.mp hq).1
    · intro q hq
      obtain ⟨hqL, hoddPart⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqP, hout⟩ := Finset.mem_filter.mp hqL
      have hqspec := C.members q hqP
      have leaf := (child_spec C hqP).2.2 hout
      have no3 : 3 ∉ S := fun hs => by have := C.large 3 hs; omega
      have h3 : ¬ 3 ∣ q + 1 :=
        fun hd => no3 (leaf 3 (by decide) (by decide) hd)
      have hq3 : ¬ 3 ∣ q := by
        intro hd
        have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hqspec.1).mp hd
        subst q
        apply hoddPart
        change (4 : ℕ) / 2 ^ (4 : ℕ).factorization 2 = 1
        have hd := Nat.ordCompl_dvd 4 2
        have hodd := Nat.not_dvd_ordCompl Nat.prime_two (by decide : (4 : ℕ) ≠ 0)
        have hle := Nat.le_of_dvd (by decide : (0 : ℕ) < 4) hd
        generalize (4 : ℕ) / 2 ^ (4 : ℕ).factorization 2 = d at hd hodd hle ⊢
        interval_cases d <;> omega
      have even : 2 ∣ q + 1 := by
        rcases hqspec.1.eq_two_or_odd with he | he
        · exact (hqspec.2.1 he).elim
        · omega
      exact ⟨even, by omega, hoddPart, leaf⟩
  refine path.trans ?_
  have h := Finset.prod_filter_mul_prod_filter_not L (fun q => oddPart q = 1) beta
  rw [← h]
  exact mul_le_mul mersenne smooth
    (Finset.prod_nonneg fun q hq => zero_le_one.trans
      (beta_one (primeL q (Finset.mem_filter.mp hq).1).two_le))
    ((Finset.prod_nonneg fun q hq => zero_le_one.trans
      (beta_one (primeL q (Finset.mem_filter.mp hq).1).two_le)).trans mersenne)

private theorem fixed_spec (z : ℕ) (hz : z ∈ fixed) : z.Prime ∧ 5749 ≤ z := by
  simp only [fixed, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by decide⟩
  · exact ⟨Force607.prime4365089, by decide⟩
  · exact ⟨Force607.prime58689313, by decide⟩
  · exact ⟨Force607.prime38899171806337, by decide⟩
  · exact ⟨Force607.prime731762088686190817, by decide⟩
  · exact ⟨Force607.prime7941317009635833532183463618657, by decide⟩

private def checkInput (p : ℕ) : Bool :=
  let S := insert p fixed
  decide (5749 ≤ p ∧ defect S < 1 ∧
    multiplier S * (mersenneCap * (1 / (1 - defect S))) < 2)
private theorem inputChecked0 : cases0.all checkInput = true := by decide +kernel

private theorem primeChecked0 : cases0.all (fun p => decide p.Prime) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  simp only [cases0, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  all_goals exact decide_eq_true (by norm_num)

private theorem inputChecked1 : cases1.all checkInput = true := by decide +kernel

private theorem primeChecked1 : cases1.all (fun p => decide p.Prime) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  simp only [cases1, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  all_goals exact decide_eq_true (by norm_num)

private theorem inputChecked2 : cases2.all checkInput = true := by decide +kernel

private theorem primeChecked2 : cases2.all (fun p => decide p.Prime) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  simp only [cases2, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  all_goals exact decide_eq_true (by norm_num)

private theorem inputChecked3 : cases3.all checkInput = true := by decide +kernel

private theorem primeChecked3 : cases3.all (fun p => decide p.Prime) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  simp only [cases3, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  all_goals exact decide_eq_true (by norm_num)

private theorem inputChecked4 : cases4.all checkInput = true := by decide +kernel

private theorem primeChecked4 : cases4.all (fun p => decide p.Prime) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  simp only [cases4, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  all_goals exact decide_eq_true (by norm_num)

private theorem inputChecked5 : cases5.all checkInput = true := by decide +kernel

private theorem primeChecked5 : cases5.all (fun p => decide p.Prime) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  simp only [cases5, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  all_goals exact decide_eq_true (by norm_num)

private theorem inputChecked6 : cases6.all checkInput = true := by decide +kernel

private theorem primeChecked6 : cases6.all (fun p => decide p.Prime) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  simp only [cases6, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  all_goals exact decide_eq_true (by norm_num)

private theorem inputChecked7 : cases7.all checkInput = true := by decide +kernel

private theorem primeChecked7 : cases7.all (fun p => decide p.Prime) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  simp only [cases7, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  all_goals exact decide_eq_true (by norm_num)

private theorem inputChecked8 : cases8.all checkInput = true := by decide +kernel

private theorem primeChecked8 : cases8.all (fun p => decide p.Prime) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  simp only [cases8, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  all_goals exact decide_eq_true (by norm_num)

private theorem inputChecked9 : cases9.all checkInput = true := by decide +kernel

private theorem primeChecked9 : cases9.all (fun p => decide p.Prime) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  simp only [cases9, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  all_goals exact decide_eq_true (by norm_num)

private theorem inputChecked10 : cases10.all checkInput = true := by decide +kernel

private theorem primeChecked10 : cases10.all (fun p => decide p.Prime) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  simp only [cases10, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  all_goals exact decide_eq_true (by norm_num)

private theorem inputChecked11 : cases11.all checkInput = true := by decide +kernel

private theorem primeChecked11 : cases11.all (fun p => decide p.Prime) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  simp only [cases11, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  all_goals exact decide_eq_true (by norm_num)

private theorem inputChecked12 : cases12.all checkInput = true := by decide +kernel

private theorem primeChecked12 : cases12.all (fun p => decide p.Prime) = true := by
  apply List.all_eq_true.mpr
  intro p hp
  simp only [cases12, List.mem_cons, List.mem_nil_iff, or_false] at hp
  subst p
  all_goals exact decide_eq_true (by norm_num)

private theorem inputs_ok : cases.all checkInput = true :=
  all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked
    (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked
    (all_append_checked (all_append_checked inputChecked0 inputChecked1) inputChecked2) inputChecked3)
    inputChecked4) inputChecked5) inputChecked6) inputChecked7) inputChecked8) inputChecked9) inputChecked10)
    inputChecked11) inputChecked12

private theorem primes_ok : cases.all (fun p => decide p.Prime) = true :=
  all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked
    (all_append_checked (all_append_checked (all_append_checked (all_append_checked (all_append_checked
    (all_append_checked (all_append_checked primeChecked0 primeChecked1) primeChecked2) primeChecked3)
    primeChecked4) primeChecked5) primeChecked6) primeChecked7) primeChecked8) primeChecked9) primeChecked10)
    primeChecked11) primeChecked12

private theorem input_prime (p : ℕ) (hp : p ∈ cases) : p.Prime :=
  of_decide_eq_true (List.all_eq_true.mp primes_ok p hp)

private theorem solves (p : ℕ) (hp : p ∈ cases) (P : Finset ℕ) :
    let S := insert p fixed
    core ⊆ P → 3967 ∉ P →
    (∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ∉ S ∧ (q < 2100 → q ∈ core)) →
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → ∀ q ∈ P, c ∣ q + 1 → c ∈ P) →
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → ∀ q ∈ P, ∀ r ∈ P, c ∣ q + 1 → c ∣ r + 1 → q = r) →
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → ∀ q ∈ P, ¬ c * c ∣ q + 1) →
    multiplier S * (∏ q ∈ P, factor q) < 2 := by
  intro S hcore hn hm hc hu hs
  have check := List.all_eq_true.mp inputs_ok p hp
  unfold checkInput at check
  obtain ⟨hpbig, hD, final⟩ := of_decide_eq_true check
  have hS (z : ℕ) (hz : z ∈ S) : z.Prime ∧ 5749 ≤ z := by
    rcases Finset.mem_insert.mp hz with he | h
    · subst z
      exact ⟨input_prime p hp, hpbig⟩
    · exact fixed_spec z h
  have C : Context S P := ⟨fun z hz => (hS z hz).2, hcore, hn, hm, hc, hu, hs⟩
  have hbound := product_bound C hS hD
  have hnn : 0 ≤ multiplier S := by
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun z _ => by positivity)
  exact (mul_le_mul_of_nonneg_left hbound hnn).trans_lt final

end OMA.Seven607Product

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.H1 := by
  exact OMA.Seven607Product.solves
