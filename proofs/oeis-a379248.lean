import OMAStatements.S_oeis_a379248

namespace OMA.A379248Proof

open OMA.S_oeis_a379248

private def Adj (x y : ℕ) : Prop :=
  1 < Nat.gcd y x ∧ ∀ p ∈ x.primeFactors, y.factorization p ≠ x.factorization p

private theorem adj_of {x y p : ℕ} (hp : p.Prime) (hx : p ∣ x) (hy : p ∣ y)
    (hg : Nat.gcd y x ≠ 0)
    (h : ∀ q, q.Prime → q ∣ x → q ∣ y → y.factorization q ≠ x.factorization q) :
    Adj x y := by
  refine ⟨hp.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hg) (Nat.dvd_gcd hy hx)), ?_⟩
  intro q hq
  obtain ⟨hq', hqx, hx0⟩ := Nat.mem_primeFactors.mp hq
  by_cases hqy : q ∣ y
  · exact h q hq' hqx hqy
  · rw [Nat.factorization_eq_zero_of_not_dvd hqy]
    have := (hq'.dvd_iff_one_le_factorization hx0).mp hqx
    omega

private theorem pow_fact_other {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) :
    (p ^ e).factorization q = 0 :=
  Nat.factorization_eq_zero_of_not_dvd fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private theorem adj_pow {x p e : ℕ} (hp : p.Prime) (hx : p ∣ x)
    (he : 0 < e) (hne : e ≠ x.factorization p) : Adj x (p ^ e) := by
  refine adj_of hp hx (dvd_pow_self _ (by omega))
    (fun h => (pow_ne_zero e hp.ne_zero) ((Nat.gcd_eq_zero_iff.mp h).1)) ?_
  intro q hq _ hqy
  have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqy)
  subst q
  rwa [Nat.factorization_pow_self hp]

private theorem adj_mul_pow {x p s j e : ℕ} (hp : p.Prime) (hs : s.Prime) (hps : p ≠ s)
    (hdiv : p ∣ x ∨ s ∣ x) (hj : 0 < j) (he : 0 < e)
    (hjp : j ≠ x.factorization p) (hes : e ≠ x.factorization s) :
    Adj x (p ^ j * s ^ e) := by
  have hpj : p ∣ p ^ j := dvd_pow_self _ (by omega)
  have hse : s ∣ s ^ e := dvd_pow_self _ (by omega)
  have hp0 := pow_ne_zero j hp.ne_zero
  have hs0 := pow_ne_zero e hs.ne_zero
  have hg : Nat.gcd (p ^ j * s ^ e) x ≠ 0 :=
    fun h => (mul_ne_zero hp0 hs0) ((Nat.gcd_eq_zero_iff.mp h).1)
  have hdiff : ∀ q, q.Prime → q ∣ x → q ∣ p ^ j * s ^ e →
      (p ^ j * s ^ e).factorization q ≠ x.factorization q := by
    intro q hq _ hqy
    rw [Nat.factorization_mul hp0 hs0, Finsupp.add_apply]
    rcases hq.dvd_mul.mp hqy with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
      subst q
      simpa only [Nat.factorization_pow_self hp, pow_fact_other hs hp hps, add_zero] using hjp
    · have := (Nat.prime_dvd_prime_iff_eq hq hs).mp (hq.dvd_of_dvd_pow h)
      subst q
      simpa only [Nat.factorization_pow_self hs, pow_fact_other hp hs hps.symm, zero_add] using hes
  rcases hdiv with h | h
  · exact adj_of hp h (dvd_mul_of_dvd_left hpj _) hg hdiff
  · exact adj_of hs h (dvd_mul_of_dvd_right hse _) hg hdiff

private theorem adj_symm {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : Adj x y) : Adj y x := by
  refine ⟨by simpa [Nat.gcd_comm] using h.1, ?_⟩
  intro q hq
  obtain ⟨hq', hqy, _⟩ := Nat.mem_primeFactors.mp hq
  by_cases hqx : q ∣ x
  · exact (h.2 q (Nat.mem_primeFactors.mpr ⟨hq', hqx, hx.ne'⟩)).symm
  · rw [Nat.factorization_eq_zero_of_not_dvd hqx]
    have := (hq'.dvd_iff_one_le_factorization hy.ne').mp hqy
    omega

private noncomputable def b (k : ℕ) : ℕ := (terms k).headD 0

private theorem terms_succ (k : ℕ) : terms (k + 1) = b (k + 1) :: terms k := rfl

private theorem b_step (k : ℕ) (hx : 1 < b k) :
    (1 < b (k + 1) ∧ b (k + 1) ∉ terms k ∧ Adj (b k) (b (k + 1))) ∧
    ∀ y, 0 < y → y ∉ terms k → Adj (b k) y → b (k + 1) ≤ y := by
  obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd (n := b k) (by omega)
  let e := (terms k).sum + (b k).factorization p + 1
  have he : 0 < e := by dsimp [e]; omega
  have hne : e ≠ (b k).factorization p := by dsimp [e]; omega
  have hlarge : (terms k).sum < p ^ e :=
    (show (terms k).sum ≤ e by dsimp [e]; omega).trans_lt (Nat.lt_pow_self hp.one_lt)
  let S := {y : ℕ | 0 < y ∧ y ∉ terms k ∧ Adj (b k) y}
  have hS : S.Nonempty := ⟨p ^ e, Nat.pow_pos hp.pos, fun hm =>
    (not_le_of_gt hlarge) (List.le_sum_of_mem hm), adj_pow hp hpdiv he hne⟩
  have hmin : IsLeast S (b (k + 1)) := isLeast_csInf hS
  have hy : 0 < b (k + 1) ∧ b (k + 1) ∉ terms k ∧ Adj (b k) (b (k + 1)) := hmin.1
  exact ⟨⟨hy.2.2.1.trans_le (Nat.gcd_le_left _ hy.1), hy.2⟩,
    fun y hy0 hyfresh hyadj => hmin.2 ⟨hy0, hyfresh, hyadj⟩⟩

private theorem b_gt (k : ℕ) : 1 < b k := by
  induction k with
  | zero => decide
  | succ k ih => exact (b_step k ih).1.1

private theorem mem_terms {k y : ℕ} :
    y ∈ terms k ↔ y = 1 ∨ ∃ i ≤ k, b i = y := by
  induction k with
  | zero => simp [terms, b, eq_comm, or_comm]
  | succ k ih =>
    rw [terms_succ, List.mem_cons, ih]
    constructor
    · rintro (h | h | ⟨i, hi, rfl⟩)
      · exact Or.inr ⟨k + 1, le_rfl, h.symm⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, rfl⟩
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inl h)
      · rcases eq_or_lt_of_le hi with rfl | hi
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨i, by omega, rfl⟩)

private theorem b_inj : Function.Injective b := by
  intro i j h
  have excl : ∀ i j, i < j → b i ≠ b j := by
    intro i j hij hij'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact (b_step k (b_gt k)).1.2.1 (mem_terms.mpr (Or.inr ⟨i, by omega, hij'⟩))
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (excl i j hij h).elim
  · exact hij
  · exact (excl j i hij h.symm).elim

private theorem finite_below (C : ℕ) : {k : ℕ | b (k + 1) ≤ C}.Finite := by
  have hinj : Function.Injective (fun k : ℕ => b (k + 1)) := by
    intro i j h
    have := b_inj h
    omega
  exact (Set.finite_le_nat C).preimage hinj.injOn

private theorem replacement {m B p : ℕ} (hm : 0 < m) (hp : p.Prime) (hpm : p ∣ m) :
    ∃ C ≥ 2, ∀ (x s e : ℕ), s.Prime → s ∣ x → 0 < e → e ≠ x.factorization s →
      ∃ y, B < y ∧ Adj x y ∧ Adj m y ∧ y ≤ C * s ^ e := by
  -- Choose a power of p larger than B whose exponent avoids both terms.
  let J := B + m.factorization p + 1
  refine ⟨p ^ (J + 1) * m ^ 2, hp.two_le.trans ((by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1 ≤ J + 1 by omega) : p ≤ p ^ (J + 1)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos hm))), ?_⟩
  intro x s e hs hsx he hne
  obtain ⟨j, hj, hj', hjx⟩ : ∃ j, J ≤ j ∧ j ≤ J + 1 ∧ j ≠ x.factorization p := by
    by_cases h : J = x.factorization p
    · exact ⟨J + 1, by omega, le_rfl, by omega⟩
    · exact ⟨J, le_rfl, by omega, h⟩
  have hj0 : 0 < j := by dsimp [J] at hj; omega
  have hjm : j ≠ m.factorization p := by dsimp [J] at hj; omega
  have hB : B < p ^ j :=
    (show B ≤ j by dsimp [J] at hj; omega).trans_lt (Nat.lt_pow_self hp.one_lt)
  have hbound := Nat.pow_le_pow_right hp.pos hj'
  have hbound' : p ^ j ≤ p ^ (J + 1) * m ^ 2 :=
    hbound.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hm))
  by_cases hps : p = s
  · subst s
    exact ⟨p ^ j, hB, adj_pow hp hsx hj0 hjx, adj_pow hp hpm hj0 hjm,
      hbound'.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp.pos))⟩
  · have hex : ∃ f, 0 < f ∧ f ≠ x.factorization s ∧ f ≠ m.factorization s ∧
        s ^ f ≤ m ^ 2 * s ^ e := by
      -- If the exponent also occurs in m, increasing it costs at most m squared.
      by_cases hsame : e = m.factorization s
      · have hsm : s ≤ m := Nat.le_of_dvd hm <| by
          by_contra h
          have := Nat.factorization_eq_zero_of_not_dvd h
          omega
        obtain ⟨d, hd0, hd2, hdx⟩ : ∃ d, 0 < d ∧ d ≤ 2 ∧ e + d ≠ x.factorization s := by
          by_cases h : e + 1 = x.factorization s
          · exact ⟨2, by omega, le_rfl, by omega⟩
          · exact ⟨1, by omega, by omega, h⟩
        refine ⟨e + d, by omega, hdx, by omega, ?_⟩
        rw [pow_add, mul_comm (s ^ e)]
        exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right hs.pos hd2).trans
          (Nat.pow_le_pow_left hsm _))
      · exact ⟨e, he, hne, hsame, Nat.le_mul_of_pos_left _ (Nat.pow_pos hm)⟩
    obtain ⟨f, hf, hfx, hfm, hfle⟩ := hex
    refine ⟨p ^ j * s ^ f,
      hB.trans_le (Nat.le_mul_of_pos_right _ (Nat.pow_pos hs.pos)),
      adj_mul_pow hp hs hps (Or.inr hsx) hj0 hf hjx hfx,
      adj_mul_pow hp hs hps (Or.inl hpm) hj0 hf hjm hfm, ?_⟩
    rw [mul_assoc]
    exact Nat.mul_le_mul hbound hfle

private theorem b_surj {m : ℕ} (hm : 1 < m) : ∃ k, b k = m := by
  by_contra hmiss
  have hm0 : 0 < m := by omega
  have hfinite : {k : ℕ | Adj (b k) m}.Finite := (finite_below m).subset fun k hk =>
    (b_step k (b_gt k)).2 m hm0
      (fun h => (mem_terms.mp h).elim (by omega) (fun ⟨i, _, hi⟩ => hmiss ⟨i, hi⟩)) hk
  obtain ⟨B, hB⟩ := (hfinite.image b).bddAbove
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (n := m) (by omega)
  obtain ⟨C, hC, hrep⟩ := replacement (B := B) hm0 hp hpm
  -- A candidate adjacent to the omitted value and larger than B is unused.
  have compare (k s e : ℕ) (hs : s.Prime) (hsx : s ∣ b k) (he : 0 < e)
      (hne : e ≠ (b k).factorization s) : b (k + 1) ≤ C * s ^ e := by
    obtain ⟨y, hyB, hyx, hym, hyle⟩ := hrep (b k) s e hs hsx he hne
    have hy0 : 0 < y := by omega
    have hyfresh : y ∉ terms k := by
      intro h
      rcases mem_terms.mp h with rfl | ⟨i, _, hi⟩
      · have : 1 < Nat.gcd 1 (b k) := hyx.1
        simp at this
      · subst y
        exact (not_le_of_gt hyB) (hB ⟨i, adj_symm hm0 hy0 hym, rfl⟩)
    exact ((b_step k (b_gt k)).2 y hy0 hyfresh hyx).trans hyle
  -- A prime larger than C would have to divide the preceding term.
  have hprime (k : ℕ) : ∀ q, q.Prime → q ∣ b k → q ≤ C := by
    induction k with
    | zero =>
      intro q _ hq
      exact (Nat.le_of_dvd (by decide : 0 < 2) hq).trans hC
    | succ k ih =>
      intro q hq hqy
      let x := b k
      let y := b (k + 1)
      have hy : 0 < y := (b_gt (k + 1)).pos
      have hxy : Adj x y := (b_step k (b_gt k)).1.2.2
      obtain ⟨s, hs, hsdiv⟩ := Nat.exists_prime_and_dvd (n := Nat.gcd y x)
        (ne_of_gt hxy.1)
      have hsx := hsdiv.trans (Nat.gcd_dvd_right y x)
      have hsy := hsdiv.trans (Nat.gcd_dvd_left y x)
      have hne := hxy.2 s (Nat.mem_primeFactors.mpr ⟨hs, hsx, (b_gt k).pos.ne'⟩)
      have he : 0 < y.factorization s := (hs.dvd_iff_one_le_factorization hy.ne').mp hsy
      have hle : y ≤ C * s ^ y.factorization s := compare k s _ hs hsx he hne
      by_cases hqs : q = s
      · subst q
        exact ih s hs hsx
      · let r := y / s ^ y.factorization s
        have hprod : s ^ y.factorization s * r = y := Nat.ordProj_mul_ordCompl_eq_self y s
        have hrpos : 0 < r := Nat.ordCompl_pos s hy.ne'
        have hrC : r ≤ C := by
          have hmul : s ^ y.factorization s * r ≤ s ^ y.factorization s * C := by
            rw [hprod, mul_comm _ C]
            exact hle
          exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos hs.pos)
        have hqr : q ∣ r := (hq.dvd_mul.mp (by rw [hprod]; exact hqy)).resolve_left fun h =>
          hqs ((Nat.prime_dvd_prime_iff_eq hq hs).mp (hq.dvd_of_dvd_pow h))
        exact (Nat.le_of_dvd hrpos hqr).trans hrC
  have hall : ∀ k, b (k + 1) ≤ C * C ^ 2 := by
    intro k
    obtain ⟨s, hs, hsx⟩ := Nat.exists_prime_and_dvd (n := b k) (ne_of_gt (b_gt k))
    obtain ⟨e, he, he2, hn⟩ : ∃ e : ℕ, 0 < e ∧ e ≤ 2 ∧ e ≠ (b k).factorization s := by
      by_cases h : 1 = (b k).factorization s
      · exact ⟨2, by omega, le_rfl, by omega⟩
      · exact ⟨1, by omega, by omega, h⟩
    exact (compare k s e hs hsx he hn).trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_right hs.pos he2).trans (Nat.pow_le_pow_left (hprime k s hs hsx) _)))
  exact (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)
    ((finite_below (C * C ^ 2)).subset fun k _ => hall k)

private theorem terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms_succ, List.length_cons, ih]

private theorem b_read (k d : ℕ) : (terms (k + d)).reverse.getD (k + 1) 0 = b k := by
  induction d with
  | zero =>
    rw [Nat.add_zero, List.getD_reverse _ (by rw [terms_length]; omega), terms_length]
    rw [show k + 2 - 1 - (k + 1) = 0 by omega]
    exact List.headD_eq_getD.symm
  | succ d ih =>
    rw [← Nat.add_assoc, terms_succ, List.reverse_cons, List.getD_append]
    · exact ih
    · simp [terms_length]

private theorem a_one : a 1 = 1 := by
  simp [a, terms, List.reverse_cons]

private theorem a_add_two (k : ℕ) : a (k + 2) = b k := by
  simpa [a, show k + 2 ≠ 0 by omega, show k + 2 - 1 = k + 1 by omega] using b_read k 2

end OMA.A379248Proof

open OMA.S_oeis_a379248 OMA.A379248Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a379248.main := by
  have cases_index : ∀ n : ℕ, 1 ≤ n → n = 1 ∨ ∃ k, n = k + 2 := by
    intro n hn
    by_cases h : n = 1
    · exact Or.inl h
    · exact Or.inr ⟨n - 2, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    change 1 ≤ a n
    rcases cases_index n hn with rfl | ⟨k, rfl⟩
    · rw [a_one]
    · rw [a_add_two]; exact (b_gt k).le
  · intro n hn j hj h
    rcases cases_index n hn with rfl | ⟨k, rfl⟩ <;>
      rcases cases_index j hj with rfl | ⟨l, rfl⟩
    · rfl
    · rw [a_one, a_add_two] at h
      have := b_gt l
      omega
    · rw [a_add_two, a_one] at h
      have := b_gt k
      omega
    · rw [a_add_two, a_add_two] at h
      rw [b_inj h]
  · intro m hm
    by_cases h : m = 1
    · exact ⟨1, (show 1 ≤ (1 : ℕ) from le_rfl), a_one.trans h.symm⟩
    · obtain ⟨k, hk⟩ := b_surj (m := m) (by change 1 ≤ m at hm; omega)
      exact ⟨k + 2, by change 1 ≤ k + 2; omega, (a_add_two k).trans hk⟩
