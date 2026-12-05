import OMAStatements.S_oeis_a256628

namespace OMA.S_oeis_a256628

private noncomputable def a (k : ℕ) : ℕ := (terms k).getD 0 0

private theorem a_succ (k : ℕ) : a (k + 1) = next (terms k) := by
  simp [a, terms]

private theorem share {d x y : ℕ} (hd : 1 < d) (hx : d ∣ x) (hy : d ∣ y)
    (hy0 : 0 < y) : 1 < Nat.gcd x y := by
  have hg : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_right _ hy0
  exact hd.trans_le (Nat.le_of_dvd hg (Nat.dvd_gcd hx hy))

private theorem step (k : ℕ) (h : 1 < a k) :
    1 < a (k + 1) ∧ a (k + 1) ∉ terms k ∧
      (1 < Nat.gcd (a (k + 1)) (a k) ∨
       1 < Nat.gcd (a (k + 1)) ((terms k).getD 1 0)) := by
  let x := a k * ((terms k).sum + 1)
  have hx : (terms k).sum < x := by
    dsimp [x]
    have := Nat.mul_le_mul_right ((terms k).sum + 1) (show 1 ≤ a k by omega)
    simp only [one_mul] at this
    omega
  have hn : {m : ℕ | 0 < m ∧ m ∉ terms k ∧
      (1 < Nat.gcd m (a k) ∨ 1 < Nat.gcd m ((terms k).getD 1 0))}.Nonempty :=
    ⟨x, by omega, fun hm => (not_le_of_gt hx) (List.le_sum_of_mem hm),
      Or.inl (share h (Nat.dvd_mul_right _ _) dvd_rfl (by omega))⟩
  have hs := Nat.sInf_mem hn
  change 0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
    (1 < Nat.gcd (next (terms k)) (a k) ∨
      1 < Nat.gcd (next (terms k)) ((terms k).getD 1 0)) at hs
  rw [← a_succ] at hs
  refine ⟨?_, hs.2.1, hs.2.2⟩
  by_contra! hb
  have he : a (k + 1) = 1 := by omega
  simpa [he] using hs.2.2

private theorem a_gt (k : ℕ) : 1 < a k := by
  induction k with
  | zero => decide
  | succ k ih => exact (step k ih).1

private theorem terms_succ (k : ℕ) : terms (k + 1) = a (k + 1) :: terms k := by
  rw [a_succ, terms]

private theorem mem_terms (x k : ℕ) :
    x ∈ terms k ↔ x = 1 ∨ ∃ i ≤ k, a i = x := by
  induction k with
  | zero => simp [terms, a, or_comm, eq_comm]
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

private theorem a_injective : Function.Injective a := by
  have h : ∀ i j, i < j → a i ≠ a j := by
    intro i j hij he
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact (step k (a_gt k)).2.1 ((mem_terms _ _).2 (Or.inr ⟨i, by omega, he⟩))
  intro i j he
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact False.elim (h i j hij he)
  · rfl
  · exact False.elim (h j i hji he.symm)

private theorem escape (B : ℕ) : ∃ N, ∀ k ≥ N, B < a k := by
  have hf : (a ⁻¹' Set.Iic B).Finite :=
    (Set.finite_Iic B).preimage a_injective.injOn
  obtain ⟨N, hN⟩ := hf.bddAbove
  exact ⟨N + 1, fun k hk => lt_of_not_ge fun hb =>
    (show ¬ k ≤ N by omega) (hN (show k ∈ a ⁻¹' Set.Iic B from hb))⟩

private theorem least (k x : ℕ) (hx : 0 < x) (hf : x ∉ terms k)
    (hg : 1 < Nat.gcd x (a k) ∨ 1 < Nat.gcd x ((terms k).getD 1 0)) :
    a (k + 1) ≤ x := by
  rw [a_succ]
  exact Nat.sInf_le (show x ∈ {m | 0 < m ∧ m ∉ terms k ∧
    (1 < Nat.gcd m (a k) ∨ 1 < Nat.gcd m ((terms k).getD 1 0))} from ⟨hx, hf, hg⟩)

private theorem missing (x : ℕ) (hx : 0 < x) (h : ∀ k, x ∉ terms k) :
    ∃ N, ∀ k ≥ N, ¬ 1 < Nat.gcd x (a k) := by
  obtain ⟨N, hN⟩ := escape x
  exact ⟨N, fun k hk hg => (not_le_of_gt (hN (k + 1) (by omega)))
    (least k x hx (h k) (Or.inl hg))⟩

private theorem all_present (x : ℕ) (hx : 0 < x) : ∃ k, x ∈ terms k := by
  by_contra! hm
  have hx1 : x ≠ 1 := fun he => hm 0 ((mem_terms x 0).2 (Or.inl he))
  obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd hx1
  obtain ⟨N, hN⟩ := missing x hx hm
  have hp_free : ∀ k ≥ N, ¬ p ∣ a k := fun k hk hd =>
    hN k hk (share hp.one_lt hpx hd (by have := a_gt k; omega))
  -- Choose a multiple of p larger than every term before N.
  let C := p * ((terms N).sum + 1)
  have hC : (terms N).sum < C := by
    have := Nat.mul_le_mul_right ((terms N).sum + 1) (show 1 ≤ p by have := hp.one_lt; omega)
    simp only [one_mul] at this
    omega
  have unused (r : ℕ) (hr : 1 < r) (k : ℕ) : C * r ∉ terms k := by
    have hlarge : (terms N).sum < C * r := hC.trans_le
      (by simpa using Nat.mul_le_mul_left C (show 1 ≤ r by omega))
    have hd : p ∣ C * r := (Nat.dvd_mul_right p _).trans (Nat.dvd_mul_right C r)
    intro hmem
    rcases (mem_terms _ _).1 hmem with he | ⟨i, _, he⟩
    · have hs := List.le_sum_of_mem ((mem_terms 1 N).2 (Or.inl rfl))
      omega
    · by_cases hi : N ≤ i
      · exact hp_free i hi (he ▸ hd)
      · have hs := List.le_sum_of_mem ((mem_terms (C * r) N).2
          (Or.inr ⟨i, by omega, he⟩))
        omega
  -- A prime above this bound cannot occur for the first time at a later step.
  let B := C + (terms (N + 1)).sum
  have bounded : ∀ k q, q.Prime → q ∣ a k → q ≤ B := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro q hq hd
      by_cases hk : k ≤ N + 1
      · have hs := List.le_sum_of_mem ((mem_terms (a k) (N + 1)).2
          (Or.inr ⟨k, hk, rfl⟩))
        have hle := Nat.le_of_dvd (by have := a_gt k; omega) hd
        dsimp [B]
        omega
      · obtain ⟨j, hj⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        subst k
        have hg := (step (j + 1) (a_gt (j + 1))).2.2
        rw [terms_succ j, List.getD_cons_succ] at hg
        obtain ⟨i, hei, hgi⟩ : ∃ i, (i = j ∨ i = j + 1) ∧ 1 < Nat.gcd (a (j + 2)) (a i) := by
          rcases hg with hg | hg
          · exact ⟨j + 1, Or.inr rfl, hg⟩
          · exact ⟨j, Or.inl rfl, hg⟩
        obtain ⟨r, hr, hdr⟩ := Nat.exists_prime_and_dvd (show
          Nat.gcd (a (j + 2)) (a i) ≠ 1 by omega)
        have hri := hdr.trans (Nat.gcd_dvd_right _ _)
        have hrk := hdr.trans (Nat.gcd_dvd_left _ _)
        by_cases he : q = r
        · subst q
          exact ih i (by rcases hei with rfl | rfl <;> omega) r hr hri
        have hcand : a (j + 2) ≤ C * r := by
          have hs := share hr.one_lt (Nat.dvd_mul_left r C) hri
            (by have := a_gt i; omega)
          apply least (j + 1) (C * r) (Nat.mul_pos (by omega) hr.pos)
            (unused r hr.one_lt _)
          rcases hei with he | he <;> subst i
          · right
            rw [terms_succ j, List.getD_cons_succ]
            exact hs
          · exact Or.inl hs
        have hmul := Nat.le_of_dvd (show 0 < a (j + 2) by have := a_gt (j + 2); omega)
          ((Nat.coprime_primes hq hr).2 he |>.mul_dvd_of_dvd_of_dvd hd hrk)
        have hqr := Nat.le_of_mul_le_mul_right (hmul.trans hcand) hr.pos
        dsimp [B]
        omega
  -- Some prime in the bounded set must divide terms at arbitrarily late indices.
  have recurrent : ∃ q ≤ B, q.Prime ∧ ∀ L, ∃ k ≥ L, q ∣ a k := by
    by_contra! h
    have cutoff : ∀ b ≤ B, ∃ L, ∀ k ≥ L, ∀ q ≤ b, q.Prime → ¬ q ∣ a k := by
      intro b
      induction b with
      | zero =>
        intro _
        exact ⟨0, by intro k _ q hq hprime; have := hprime.one_lt; omega⟩
      | succ b ih =>
        intro hb
        obtain ⟨L, hL⟩ := ih (by omega)
        by_cases hprime : (b + 1).Prime
        · obtain ⟨M, hM⟩ := h (b + 1) hb hprime
          refine ⟨max L M, fun k hk q hq hqp => ?_⟩
          rcases eq_or_lt_of_le hq with rfl | hlt
          · exact hM k ((le_max_right _ _).trans hk)
          · exact hL k ((le_max_left _ _).trans hk) q (by omega) hqp
        · exact ⟨L, fun k hk q hq hqp => hL k hk q (by
            by_contra! hh
            have he : q = b + 1 := by omega
            exact hprime (he ▸ hqp)) hqp⟩
    obtain ⟨L, hL⟩ := cutoff B le_rfl
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt (a_gt L))
    exact hL L le_rfl q (bounded L q hq hd) hq hd
  obtain ⟨q, _, hq, hrec⟩ := recurrent
  have multiples (y : ℕ) (hy : 0 < y) (hd : q ∣ y) : ∃ k, y ∈ terms k := by
    by_contra! h
    obtain ⟨L, hL⟩ := missing y hy h
    obtain ⟨k, hk, hkq⟩ := hrec L
    exact hL k hk (share hq.one_lt hd hkq (by have := a_gt k; omega))
  obtain ⟨k, hk⟩ := multiples (C * q) (Nat.mul_pos (by omega) hq.pos) (Nat.dvd_mul_left _ _)
  exact unused q hq.one_lt k hk

private theorem terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms_succ, ih, Nat.add_assoc]

private theorem first_value : A251622 1 = 1 := by decide

private theorem later_value (k : ℕ) : A251622 (k + 2) = a k := by
  have hindex : k + 2 - 1 = k + 1 := by omega
  rw [A251622, hindex, terms_succ k, List.reverse_cons,
    List.getD_append _ _ _ _ (by simp [terms_length])]
  cases k with
  | zero => decide
  | succ k =>
    rw [terms_succ k, List.reverse_cons]
    have hlen : (terms k).reverse.length = k + 2 := by simp [terms_length]
    rw [List.getD_eq_getElem _ _ (by simp [hlen]),
      List.getElem_append_right (by omega)]
    simp [hlen]

end OMA.S_oeis_a256628

open OMA.S_oeis_a256628 in
theorem OMA.solution : type_of% @OMA.S_oeis_a256628.main := by
  have cases_index (n : ℕ) (hn : 1 ≤ n) : n = 1 ∨ ∃ k, n = k + 2 := by
    by_cases h : n = 1
    · exact Or.inl h
    · exact Or.inr ⟨n - 2, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rcases cases_index n hn with rfl | ⟨k, rfl⟩
    · rw [first_value]
      exact (show (1 : ℕ) ≤ 1 from le_rfl)
    · change 1 ≤ A251622 (k + 2)
      rw [later_value]
      exact (a_gt k).le
  · intro i hi j hj he
    rcases cases_index i hi with rfl | ⟨k, rfl⟩ <;>
      rcases cases_index j hj with rfl | ⟨l, rfl⟩
    · rfl
    · rw [first_value, later_value] at he
      have := a_gt l
      omega
    · rw [first_value, later_value] at he
      have := a_gt k
      omega
    · rw [later_value, later_value] at he
      rw [a_injective he]
  · intro x hx
    obtain ⟨k, hk⟩ := all_present x (show 0 < x from hx)
    rcases (mem_terms x k).1 hk with rfl | ⟨i, _, hi⟩
    · exact ⟨1, (show (1 : ℕ) ≤ 1 from le_rfl), first_value⟩
    · exact ⟨i + 2, show 1 ≤ i + 2 by omega, (later_value i).trans hi⟩
