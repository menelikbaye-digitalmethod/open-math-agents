import OMAStatements.S_oeis_a185376

-- Problem: A185376, binary necklaces of length 2n admitting a palindromic cut.
-- Credit: @coleman415
--
-- Proof idea. A palindromic word of length L is determined by its first half, so there are
-- 2^n of them for L = 2n. Two palindromic words are rotations of each other by k only if 2k is
-- a period, so a rotation class holds one palindromic word when the least period d is odd and
-- two when d is even. With n = 2^v * m, m odd, d is odd iff m is a period, and there are
-- 2^((m+1)/2) such words. Hence 2 * (number of classes) = 2^n + 2^((m+1)/2).

namespace OMA.A185376Proof

open OMA.S_oeis_a185376

/-- `k` is a period of `f`. -/
def IsPer (f : ℤ → Bool) (k : ℤ) : Prop := ∀ i, f (i + k) = f i

lemma isPer_zero (f : ℤ → Bool) : IsPer f 0 := fun i => by rw [add_zero]

lemma IsPer.add {f : ℤ → Bool} {a b : ℤ} (ha : IsPer f a) (hb : IsPer f b) : IsPer f (a + b) :=
  fun i => by rw [← add_assoc, hb, ha]

lemma IsPer.neg {f : ℤ → Bool} {a : ℤ} (ha : IsPer f a) : IsPer f (-a) := fun i => by
  have h := ha (i + -a)
  rw [neg_add_cancel_right] at h
  exact h.symm

lemma IsPer.mul_int {f : ℤ → Bool} {a : ℤ} (ha : IsPer f a) (t : ℤ) : IsPer f (t * a) := by
  refine Int.induction_on t ?_ ?_ ?_
  · rw [zero_mul]
    exact isPer_zero f
  · intro i hi
    rw [add_mul, one_mul]
    exact hi.add ha
  · intro i hi
    rw [sub_mul, one_mul, sub_eq_add_neg]
    exact hi.add ha.neg

lemma val_emod {f : ℤ → Bool} {P : ℕ} (h : IsPer f P) (i : ℤ) : f (i % (P : ℤ)) = f i := by
  have e : i % (P : ℤ) = i + (-(i / P)) * P := by
    rw [Int.emod_def]
    ring
  rw [e]
  exact h.mul_int _ i

/-- The periods of `f` are the multiples of a least positive period. -/
lemma exists_minPer (f : ℤ → Bool) (L : ℕ) (hL : 0 < L) (hf : IsPer f L) :
    ∃ d : ℕ, 0 < d ∧ IsPer f d ∧ ∀ k : ℤ, IsPer f k ↔ (d : ℤ) ∣ k := by
  classical
  have hex : ∃ d : ℕ, 0 < d ∧ IsPer f d := ⟨L, hL, hf⟩
  have hd0 : 0 < Nat.find hex := (Nat.find_spec hex).1
  have hdp : IsPer f (Nat.find hex : ℕ) := (Nat.find_spec hex).2
  refine ⟨Nat.find hex, hd0, hdp, fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
  · obtain ⟨r, hr, h0, hlt, hrd⟩ : ∃ r : ℤ, IsPer f r ∧ 0 ≤ r ∧ r < (Nat.find hex : ℕ) ∧
        (r = 0 → ((Nat.find hex : ℕ) : ℤ) ∣ k) := by
      refine ⟨k % ((Nat.find hex : ℕ) : ℤ), ?_, ?_, ?_, ?_⟩
      · have e : k % ((Nat.find hex : ℕ) : ℤ) = k + (-(k / (Nat.find hex : ℕ))) * (Nat.find hex : ℕ) := by
          rw [Int.emod_def]
          ring
        rw [e]
        exact hk.add (hdp.mul_int _)
      · exact Int.emod_nonneg _ (by exact_mod_cast hd0.ne')
      · exact Int.emod_lt_of_pos _ (by exact_mod_cast hd0)
      · exact fun h => Int.dvd_of_emod_eq_zero h
    by_contra hnd
    have hne : r ≠ 0 := fun h => hnd (hrd h)
    have hmin : Nat.find hex ≤ r.toNat :=
      Nat.find_min' hex ⟨by omega, by rw [Int.toNat_of_nonneg h0]; exact hr⟩
    omega
  · obtain ⟨t, rfl⟩ := hk
    rw [mul_comm]
    exact hdp.mul_int t

/-- Fold a residue modulo `P` into the first half. -/
def fold (P : ℕ) (i : ℤ) : ℕ :=
  if (i % (P : ℤ)).toNat < (P + 1) / 2 then (i % (P : ℤ)).toNat
  else P - 1 - (i % (P : ℤ)).toNat

lemma fold_lt (P : ℕ) (hP : 0 < P) (i : ℤ) : fold P i < (P + 1) / 2 := by
  have h0 : 0 ≤ i % (P : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hP.ne')
  have hlt : i % (P : ℤ) < P := Int.emod_lt_of_pos _ (by exact_mod_cast hP)
  unfold fold
  generalize i % (P : ℤ) = r at *
  split_ifs with h <;> omega

lemma fold_add (P : ℕ) (i : ℤ) : fold P (i + P) = fold P i := by
  unfold fold
  have e : i + (P : ℤ) = i + (P : ℤ) * 1 := by ring
  rw [e, Int.add_mul_emod_self_left]

lemma fold_neg (P : ℕ) (hP : 0 < P) (i : ℤ) : fold P (-1 - i) = fold P i := by
  have h0 : 0 ≤ i % (P : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hP.ne')
  have hlt : i % (P : ℤ) < P := Int.emod_lt_of_pos _ (by exact_mod_cast hP)
  have key : (-1 - i) % (P : ℤ) = P - 1 - i % (P : ℤ) := by
    have e : -1 - i = (P - 1 - i % (P : ℤ)) + (P : ℤ) * (-(i / P) - 1) := by
      have h := Int.emod_def i P
      linear_combination h
    rw [e, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by linarith) (by linarith)
  unfold fold
  rw [key]
  generalize i % (P : ℤ) = r at *
  split_ifs <;> omega

/-- Palindromic words of period `P` are determined by their first half. -/
noncomputable def palEquiv (P : ℕ) (hP : 0 < P) : PalWord P ≃ (Fin ((P + 1) / 2) → Bool) where
  toFun w := fun a => w.val (a.val : ℤ)
  invFun g := ⟨fun i => g ⟨fold P i, fold_lt P hP i⟩,
    fun i => congrArg g (Fin.ext (fold_add P i)),
    fun i => congrArg g (Fin.ext (fold_neg P hP i))⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    show w.val ((fold P i : ℕ) : ℤ) = w.val i
    have hper : IsPer w.val P := w.property.1
    have hpal := w.property.2
    have h0 : 0 ≤ i % (P : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hP.ne')
    have hlt : i % (P : ℤ) < P := Int.emod_lt_of_pos _ (by exact_mod_cast hP)
    have hi : w.val (i % (P : ℤ)) = w.val i := val_emod hper i
    rw [← hi]
    unfold fold
    generalize i % (P : ℤ) = r at *
    split_ifs with h
    · rw [Int.toNat_of_nonneg h0]
    · have e : ((P - 1 - r.toNat : ℕ) : ℤ) = (-1 - r) + P := by omega
      rw [e, hper, hpal]
  right_inv g := by
    funext a
    have ha := a.isLt
    have hfold : fold P ((a.val : ℕ) : ℤ) = a.val := by
      unfold fold
      have e : ((a.val : ℕ) : ℤ) % (P : ℤ) = a.val := Int.emod_eq_of_lt (by omega) (by omega)
      rw [e]
      split_ifs <;> omega
    exact congrArg g (Fin.ext hfold)

lemma card_palWord (P : ℕ) (hP : 0 < P) : Nat.card (PalWord P) = 2 ^ ((P + 1) / 2) := by
  rw [Nat.card_congr (palEquiv P hP), Nat.card_eq_fintype_card]
  simp


/-- Counting the classes of an equivalence relation whose classes have one or two elements. -/
lemma count_classes {α : Type} [Fintype α] (s : Setoid α) (S : Set α)
    (h1 : ∀ a ∈ S, ∀ b, s.r b a → b = a)
    (h2 : ∀ a, a ∉ S → ∃ a', a' ≠ a ∧ s.r a' a ∧ ∀ b, s.r b a → b = a ∨ b = a') :
    2 * Nat.card (Quotient s) = Nat.card α + Nat.card S := by
  classical
  haveI : Fintype (Quotient s) := Fintype.ofFinite _
  have hfib : ∀ q : Quotient s,
      (Finset.univ.filter (fun a : α => Quotient.mk s a = q)).card +
      (Finset.univ.filter (fun a : α => a ∈ S ∧ Quotient.mk s a = q)).card = 2 := by
    intro q
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    · by_cases ha : a ∈ S
      · have e1 : Finset.univ.filter (fun b : α => Quotient.mk s b = Quotient.mk s a) = {a} := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => h1 a ha b (Quotient.exact h), fun h => by rw [h]⟩
        have e2 : Finset.univ.filter
            (fun b : α => b ∈ S ∧ Quotient.mk s b = Quotient.mk s a) = {a} := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => h1 a ha b (Quotient.exact h.2), fun h => by rw [h]; exact ⟨ha, rfl⟩⟩
        rw [e1, e2, Finset.card_singleton]
      · obtain ⟨a', hne, hr, hall⟩ := h2 a ha
        have e1 : Finset.univ.filter (fun b : α => Quotient.mk s b = Quotient.mk s a)
            = {a, a'} := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · exact fun h => hall b (Quotient.exact h)
          · rintro (h | h)
            · rw [h]
            · rw [h]
              exact Quotient.sound hr
        have e2 : (Finset.univ.filter
            (fun b : α => b ∈ S ∧ Quotient.mk s b = Quotient.mk s a)).card = 0 := by
          rw [Finset.card_eq_zero]
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hb, h⟩
            exfalso
            have e := h1 b hb a (Quotient.exact h.symm)
            rw [e] at ha
            exact ha hb
          · intro h
            exact absurd h (by simp)
        rw [e1, e2, Finset.card_pair (Ne.symm hne)]
  have hα : Fintype.card α =
      ∑ q : Quotient s, (Finset.univ.filter (fun a : α => Quotient.mk s a = q)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (f := fun a : α => Quotient.mk s a)
      (s := Finset.univ) (t := Finset.univ) (fun a _ => Finset.mem_univ _)
  have hS : Fintype.card S =
      ∑ q : Quotient s,
        (Finset.univ.filter (fun a : α => a ∈ S ∧ Quotient.mk s a = q)).card := by
    have e0 : Fintype.card S = (Finset.univ.filter (fun a : α => a ∈ S)).card :=
      Fintype.card_subtype (fun a : α => a ∈ S)
    have e1 := Finset.card_eq_sum_card_fiberwise (f := fun a : α => Quotient.mk s a)
      (s := Finset.univ.filter (fun a : α => a ∈ S)) (t := Finset.univ)
      (fun a _ => Finset.mem_univ _)
    rw [e0, e1]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.filter_filter]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hα, hS,
    ← Finset.sum_add_distrib]
  calc 2 * Fintype.card (Quotient s) = ∑ _q : Quotient s, 2 := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ = _ := Finset.sum_congr rfl (fun q _ => (hfib q).symm)

/-- Shifting a palindromic word by `k` gives a palindromic word iff `2 * k` is a period. -/
lemma shift_pal_iff (w : ℤ → Bool) (hpal : ∀ i, w (-1 - i) = w i) (k : ℤ) :
    (∀ i, w (-1 - i + k) = w (i + k)) ↔ IsPer w (2 * k) := by
  constructor
  · intro h i
    have h1 := h (i + k)
    have e1 : -1 - (i + k) + k = -1 - i := by ring
    have e2 : i + k + k = i + 2 * k := by ring
    rw [e1, e2, hpal] at h1
    exact h1.symm
  · intro hp i
    calc w (-1 - i + k) = w (-1 - (i - k)) := by
          congr 1
          ring
      _ = w (i - k) := hpal _
      _ = w (i - k + 2 * k) := (hp (i - k)).symm
      _ = w (i + k) := by
          congr 1
          ring

/-- A word related to `w` is a shift of `w` by some `k` with `2 * k` a period of `w`. -/
lemma rel_period {L : ℕ} (w v : PalWord L) (h : (rotation L).r v w) :
    ∃ k : ℤ, IsPer w.val (2 * k) ∧ ∀ i, v.val i = w.val (i + k) := by
  obtain ⟨k0, hk0⟩ := h
  have hv : ∀ i, v.val i = w.val (i + -k0) := by
    intro i
    rw [hk0 (i + -k0), neg_add_cancel_right]
  refine ⟨-k0, (shift_pal_iff w.val w.property.2 (-k0)).mp ?_, hv⟩
  intro i
  rw [← hv, ← hv]
  exact v.property.2 i

/-- A shift of `w` is related to `w`. -/
lemma rel_of_shift {L : ℕ} (w v : PalWord L) (k : ℤ) (h : ∀ i, v.val i = w.val (i + k)) :
    (rotation L).r v w := by
  refine ⟨-k, fun i => ?_⟩
  rw [h (i + -k), neg_add_cancel_right]

/-- If `w` has an odd period `m`, the only palindromic rotation of `w` is `w`. -/
lemma class_single {L : ℕ} (hL : 0 < L) (w v : PalWord L) (m : ℕ) (hm : Odd m)
    (hw : IsPer w.val m) (h : (rotation L).r v w) : v = w := by
  obtain ⟨d, hd0, hdp, hd⟩ := exists_minPer w.val L hL w.property.1
  obtain ⟨k, hk2, hk⟩ := rel_period w v h
  have hdm : (d : ℤ) ∣ (m : ℤ) := (hd m).mp hw
  have hd2k : (d : ℤ) ∣ 2 * k := (hd (2 * k)).mp hk2
  obtain ⟨c, hc⟩ := hm
  have hdk : (d : ℤ) ∣ k := by
    have e : k = (m : ℤ) * k - c * (2 * k) := by
      rw [hc]
      push_cast
      ring
    rw [e]
    exact dvd_sub (Dvd.dvd.mul_right hdm k) (Dvd.dvd.mul_left hd2k c)
  have hpk : IsPer w.val k := (hd k).mpr hdk
  apply Subtype.ext
  funext i
  rw [hk i, hpk i]

/-- If `w` has no odd period `m` (where `L = 2 ^ (v + 1) * m`), exactly one other palindromic
word is a rotation of `w`. -/
lemma class_pair {L : ℕ} (hL : 0 < L) (w : PalWord L) (m v : ℕ) (hLm : L = 2 ^ (v + 1) * m)
    (hw : ¬ IsPer w.val m) :
    ∃ w' : PalWord L, w' ≠ w ∧ (rotation L).r w' w ∧
      ∀ u : PalWord L, (rotation L).r u w → u = w ∨ u = w' := by
  obtain ⟨d, hd0, hdp, hd⟩ := exists_minPer w.val L hL w.property.1
  have hdL : d ∣ L := by
    have h := (hd L).mp w.property.1
    exact_mod_cast h
  -- the least period is even
  have hev : ∃ e : ℕ, d = 2 * e := by
    by_contra hne
    have hnd : ¬ 2 ∣ d := fun h => hne (by obtain ⟨e, he⟩ := h; exact ⟨e, he⟩)
    have hc : Nat.Coprime (2 ^ (v + 1)) d :=
      Nat.Coprime.pow_left (v + 1) ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd)
    have hdm : d ∣ m := by
      rw [hLm] at hdL
      exact Nat.Coprime.dvd_of_dvd_mul_left hc.symm hdL
    apply hw
    rw [hd]
    exact_mod_cast hdm
  obtain ⟨e, he⟩ := hev
  have he0 : 0 < e := by omega
  have hde : IsPer w.val (2 * (e : ℤ)) := by
    have h := hdp
    rw [he] at h
    push_cast at h
    exact h
  -- the other word: shift by `e`
  have hper' : Function.Periodic (fun i => w.val (i + e)) (L : ℤ) := by
    intro i
    show w.val (i + L + e) = w.val (i + e)
    have e1 : i + (L : ℤ) + e = i + e + L := by ring
    rw [e1]
    exact w.property.1 (i + e)
  have hpal' : ∀ i, (fun i => w.val (i + e)) (-1 - i) = (fun i => w.val (i + e)) i :=
    (shift_pal_iff w.val w.property.2 e).mpr hde
  refine ⟨⟨fun i => w.val (i + e), hper', hpal'⟩, ?_, ?_, ?_⟩
  · intro heq
    have hpe : IsPer w.val e := by
      intro i
      have h := congrArg (fun x : PalWord L => x.val i) heq
      exact h
    have hdvd : (d : ℤ) ∣ (e : ℤ) := (hd e).mp hpe
    have hdvd' : d ∣ e := by exact_mod_cast hdvd
    have := Nat.le_of_dvd he0 hdvd'
    omega
  · exact rel_of_shift w _ e (fun i => rfl)
  · intro u hu
    obtain ⟨k, hk2, hk⟩ := rel_period w u hu
    have hd2k : (d : ℤ) ∣ 2 * k := (hd (2 * k)).mp hk2
    obtain ⟨t, ht⟩ : ∃ t : ℤ, k = e * t := by
      obtain ⟨t, ht⟩ := hd2k
      refine ⟨t, ?_⟩
      rw [he] at ht
      push_cast at ht
      linarith
    rcases Int.even_or_odd t with ⟨r, hr⟩ | ⟨r, hr⟩
    · left
      have hpk : IsPer w.val k := by
        rw [hd]
        refine ⟨r, ?_⟩
        rw [ht, hr, he]
        push_cast
        ring
      apply Subtype.ext
      funext i
      rw [hk i, hpk i]
    · right
      have hpk : IsPer w.val ((r : ℤ) * (d : ℤ)) := hdp.mul_int r
      apply Subtype.ext
      funext i
      show u.val i = w.val (i + e)
      have e1 : i + k = i + e + r * d := by
        rw [ht, hr, he]
        push_cast
        ring
      rw [hk i, e1, hpk (i + e)]

/-- Palindromic words of length `L` with period `m` are the palindromic words of length `m`,
when `m` divides `L`. -/
noncomputable def perEquiv (L m t : ℕ) (hL : L = t * m) :
    {w : PalWord L // IsPer w.val m} ≃ PalWord m where
  toFun w := ⟨w.val.val, w.property, w.val.property.2⟩
  invFun u := ⟨⟨u.val, by
      have h : IsPer u.val ((t : ℤ) * (m : ℤ)) := IsPer.mul_int u.property.1 t
      intro i
      rw [hL]
      push_cast
      exact h i, u.property.2⟩, u.property.1⟩
  left_inv w := Subtype.ext (Subtype.ext rfl)
  right_inv u := Subtype.ext rfl

end OMA.A185376Proof

open OMA.S_oeis_a185376 OMA.A185376Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a185376.main := by
  intro n hn
  classical
  have hn0 : n ≠ 0 := by omega
  obtain ⟨v, hv⟩ : ∃ v, v = n.factorization 2 := ⟨_, rfl⟩
  rw [← hv]
  have hdvd : 2 ^ v ∣ n := by
    rw [hv]
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn0).mpr le_rfl
  have hndvd : ¬ 2 ^ (v + 1) ∣ n := by
    rw [hv]
    intro h
    have h' := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn0).mp h
    omega
  obtain ⟨m, hm⟩ := hdvd
  have hmodd : Odd m := by
    rcases Nat.even_or_odd m with ⟨c, hc⟩ | h
    · exfalso
      apply hndvd
      refine ⟨c, ?_⟩
      rw [hm, hc, pow_succ]
      ring
    · exact h
  obtain ⟨c, hc⟩ := hmodd
  have hm0 : 0 < m := by omega
  have hL : 0 < 2 * n := by omega
  have hLm : 2 * n = 2 ^ (v + 1) * m := by
    rw [hm, pow_succ]
    ring
  haveI : Fintype (PalWord (2 * n)) := Fintype.ofEquiv _ (palEquiv (2 * n) hL).symm
  have hcount := count_classes (rotation (2 * n)) {w : PalWord (2 * n) | IsPer w.val m}
    (fun a ha b hb => class_single hL a b m ⟨c, hc⟩ ha hb)
    (fun a ha => class_pair hL a m v hLm ha)
  have hW : Nat.card (PalWord (2 * n)) = 2 ^ n := by
    rw [card_palWord (2 * n) hL]
    congr 1
    omega
  have hS : Nat.card {w : PalWord (2 * n) | IsPer w.val m} = 2 ^ ((m + 1) / 2) := by
    rw [← card_palWord m hm0]
    exact Nat.card_congr (perEquiv (2 * n) m (2 ^ (v + 1)) hLm)
  rw [hW, hS] at hcount
  have hexp : (n - 2 ^ v) / 2 ^ (v + 1) = (m - 1) / 2 := by
    have e : 2 ^ v * m - 2 ^ v = 2 ^ v * (m - 1) := by
      rw [mul_tsub, mul_one]
    rw [hm, e, pow_succ, Nat.mul_div_mul_left _ _ (by positivity)]
  have h1 : (m + 1) / 2 = c + 1 := by omega
  have h2 : (m - 1) / 2 = c := by omega
  have h3 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [h1, h3, pow_succ] at hcount
  rw [hexp, h2]
  show Nat.card (Quotient (rotation (2 * n))) = 2 ^ (n - 1) + 2 ^ c
  omega
