import OMAStatements.S_oeis_a359416
import Mathlib

open OMA.S_oeis_a359416

theorem OMA.base_pos (n : ℕ) : 0 < base n := by
  unfold base; positivity

theorem OMA.base_le {n : ℕ} (hn : n ≠ 0) : base n ≤ n := Nat.pow_log_le_self 2 hn

theorem OMA.lt_two_base (n : ℕ) : n < 2 * base n := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
  rw [Nat.succ_eq_add_one, pow_succ] at h
  unfold base
  omega

theorem OMA.base_eq_of {n d : ℕ} (h1 : 2 ^ d ≤ n) (h2 : n < 2 ^ (d + 1)) : base n = 2 ^ d := by
  unfold base; rw [Nat.log_eq_of_pow_le_of_lt_pow h1 h2]

theorem OMA.base_unique {n m : ℕ} (h1 : base n ≤ m) (h2 : m < 2 * base n) :
    base m = base n := by
  have h3 : m < 2 ^ (Nat.log 2 n + 1) := by
    rw [pow_succ]; unfold base at h2; omega
  exact base_eq_of h1 h3

theorem OMA.base_two_mul {n : ℕ} (hn : n ≠ 0) : base (2 * n) = 2 * base n := by
  have h1 := base_le hn
  have h2 := lt_two_base n
  have h3 : base (2 * n) = 2 ^ (Nat.log 2 n + 1) := by
    apply base_eq_of
    · rw [pow_succ]; unfold base at h1; omega
    · rw [pow_succ, pow_succ]; unfold base at h2; omega
  rw [h3, pow_succ]; unfold base; omega

theorem OMA.base_two_pow (k : ℕ) : base (2 ^ k) = 2 ^ k := by
  unfold base; rw [Nat.log_pow (by norm_num)]

theorem OMA.base_one : base 1 = 1 := base_two_pow 0

theorem OMA.base_two : base 2 = 2 := base_two_pow 1

theorem OMA.base_one_or_even (n : ℕ) : base n = 1 ∨ base n % 2 = 0 := by
  unfold base
  rcases Nat.eq_zero_or_pos (Nat.log 2 n) with h | h
  · left; rw [h]; rfl
  · right
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.log 2 n ≠ 0)
    rw [hk, Nat.succ_eq_add_one, pow_succ]; omega

theorem OMA.mirror_zero : mirror 0 = 0 := by
  unfold mirror; simp

theorem OMA.mirror_of_eq {n : ℕ} (h : n = base n) : mirror n = n := by
  unfold mirror; rw [if_pos (Or.inr h)]

theorem OMA.mirror_of_ne {n : ℕ} (h0 : n ≠ 0) (h : n ≠ base n) :
    mirror n = 3 * base n - n := by
  unfold mirror; rw [if_neg (by tauto)]

theorem OMA.mirror_bounds {n : ℕ} (hn : n ≠ 0) :
    base n ≤ mirror n ∧ mirror n < 2 * base n := by
  have h1 := base_le hn
  have h2 := lt_two_base n
  by_cases h : n = base n
  · rw [mirror_of_eq h]; omega
  · rw [mirror_of_ne hn h]; omega

theorem OMA.mirror_ne_zero {n : ℕ} (hn : n ≠ 0) : mirror n ≠ 0 := by
  have h1 := (mirror_bounds hn).1
  have h2 := base_pos n
  omega

theorem OMA.base_mirror {n : ℕ} (hn : n ≠ 0) : base (mirror n) = base n :=
  base_unique (mirror_bounds hn).1 (mirror_bounds hn).2

theorem OMA.mirror_mirror (n : ℕ) : mirror (mirror n) = n := by
  by_cases hn : n = 0
  · subst hn; rw [mirror_zero, mirror_zero]
  by_cases h : n = base n
  · rw [mirror_of_eq h, mirror_of_eq h]
  · have h1 := base_le hn
    have h2 := lt_two_base n
    have hb := base_mirror hn
    have hm := mirror_of_ne hn h
    have hm0 : mirror n ≠ 0 := mirror_ne_zero hn
    have hm1 : mirror n ≠ base (mirror n) := by rw [hb]; omega
    rw [mirror_of_ne hm0 hm1, hb, hm]; omega

theorem OMA.mirror_two_mul (n : ℕ) : mirror (2 * n) = 2 * mirror n := by
  by_cases hn : n = 0
  · subst hn; simp [mirror_zero]
  have hb := base_two_mul hn
  have h1 := base_le hn
  have h2 := lt_two_base n
  by_cases h : n = base n
  · rw [mirror_of_eq h, mirror_of_eq (by rw [hb]; omega)]
  · rw [mirror_of_ne hn h, mirror_of_ne (by omega) (by rw [hb]; omega), hb]; omega

theorem OMA.mirror_odd {k : ℕ} (hk : k % 2 = 1) : mirror k % 2 = 1 := by
  have hk0 : k ≠ 0 := by omega
  by_cases h : k = base k
  · rw [mirror_of_eq h]; exact hk
  · rw [mirror_of_ne hk0 h]
    have h1 := base_le hk0
    have h2 := lt_two_base k
    rcases base_one_or_even k with hb | hb
    · omega
    · omega

theorem OMA.parent_facts {t : ℕ} (h0 : t ≠ 0) (h : t ≠ base t) :
    t - base t ≠ 0 ∧ t - base t < base t ∧ mirror (t - base t) < t ∧
      mirror (t - base t) ≠ 0 := by
  have h1 := base_le h0
  have h2 := lt_two_base t
  have hk : t - base t ≠ 0 := by omega
  have h3 := (mirror_bounds hk).2
  have h4 := base_le hk
  exact ⟨hk, by omega, by omega, mirror_ne_zero hk⟩

theorem OMA.value_zero : value 0 = 0 := by
  rw [value]; simp

theorem OMA.value_of_eq {t : ℕ} (h : t = base t) : value t = t := by
  have h0 : t ≠ 0 := by have := base_pos t; omega
  rw [value, dif_neg h0, dif_pos h]

theorem OMA.value_of_ne {t : ℕ} (h0 : t ≠ 0) (h : t ≠ base t) :
    value t = next (Finset.univ.image (fun i : Fin t => value i.val))
      (value (mirror (t - base t))) := by
  conv_lhs => rw [value]
  rw [dif_neg h0, dif_neg h, dif_pos (parent_facts h0 h).2.2.1]

theorem OMA.mem_S {t m : ℕ} :
    m ∈ Finset.univ.image (fun i : Fin t => value i.val) ↔ ∃ i, i < t ∧ value i = m := by
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact ⟨i.val, i.isLt, hi⟩
  · rintro ⟨i, hi, hv⟩
    exact Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, hv⟩

theorem OMA.exists_usable (s : Finset ℕ) {x : ℕ} (hx : 0 < x) : ∃ m, usable s x m := by
  obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (s.sup id + 3)
  refine ⟨x * p, ?_, p, hp2, by omega, rfl⟩
  intro hmem
  have h1 : x * p ≤ s.sup id := Finset.le_sup (f := id) hmem
  have h2 : p ≤ x * p := Nat.le_mul_of_pos_left p hx
  omega

open Classical in
theorem OMA.next_spec (s : Finset ℕ) {x : ℕ} (hx : 0 < x) : usable s x (next s x) := by
  unfold next
  rw [dif_pos (exists_usable s hx)]
  exact Nat.find_spec _

open Classical in
theorem OMA.next_le (s : Finset ℕ) {x m : ℕ} (h : usable s x m) : next s x ≤ m := by
  unfold next
  rw [dif_pos ⟨m, h⟩]
  exact Nat.find_le h

theorem OMA.value_pos : ∀ t, t ≠ 0 → 0 < value t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro h0
    by_cases h : t = base t
    · rw [value_of_eq h]; omega
    · obtain ⟨_, _, hplt, hp0⟩ := parent_facts h0 h
      have hx := ih _ hplt hp0
      have hs := next_spec (Finset.univ.image (fun i : Fin t => value i.val)) hx
      rw [← value_of_ne h0 h] at hs
      obtain ⟨_, p, hp, _, he⟩ := hs
      rw [he]; exact Nat.mul_pos hx hp.pos

theorem OMA.value_usable {t : ℕ} (h0 : t ≠ 0) (h : t ≠ base t) :
    usable (Finset.univ.image (fun i : Fin t => value i.val))
      (value (mirror (t - base t))) (value t) := by
  have hp := parent_facts h0 h
  have hs := next_spec (Finset.univ.image (fun i : Fin t => value i.val))
    (value_pos _ hp.2.2.2)
  rwa [← value_of_ne h0 h] at hs

theorem OMA.not_pow_of_ne {t : ℕ} (h0 : t ≠ 0) (h : t ≠ base t) (d : ℕ) :
    value t ≠ 2 ^ d := by
  intro hd
  obtain ⟨_, p, hp, hp2, he⟩ := value_usable h0 h
  have h1 : p ∣ 2 ^ d := by rw [← hd, he]; exact dvd_mul_left p _
  have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h1)
  exact hp2 h2

theorem OMA.value_ne_of_lt {i t : ℕ} (hi : i < t) : value i ≠ value t := by
  have h0 : t ≠ 0 := by omega
  by_cases h : t = base t
  · rw [value_of_eq h]
    by_cases hi0 : i = 0
    · subst hi0; rw [value_zero]; omega
    by_cases hib : i = base i
    · rw [value_of_eq hib]; omega
    · have h3 := not_pow_of_ne hi0 hib (Nat.log 2 t)
      intro heq
      exact h3 (heq.trans h)
  · have h3 := (value_usable h0 h).1
    rw [mem_S] at h3
    intro heq
    exact h3 ⟨i, hi, heq⟩

theorem OMA.value_injective : Function.Injective value := by
  intro a b hab
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact value_ne_of_lt h hab
  · exact value_ne_of_lt h hab.symm

theorem OMA.value_two_pow (k : ℕ) : value (2 ^ k) = 2 ^ k :=
  value_of_eq (base_two_pow k).symm

theorem OMA.value_surj : ∀ m, 0 < m → ∃ t, value t = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd m with ⟨k, rfl⟩ | ⟨p, hp, hpm, hodd⟩
    · exact ⟨2 ^ k, value_two_pow k⟩
    · by_contra hno
      rw [not_exists] at hno
      obtain ⟨x, rfl⟩ := hpm
      have hx : 0 < x := by
        rcases Nat.eq_zero_or_pos x with h | h
        · subst h; simp at hm
        · exact h
      have hxm : x < p * x := by have := hp.two_le; nlinarith
      obtain ⟨s, hs⟩ := ih x hxm hx
      have hs0 : s ≠ 0 := by
        rintro rfl
        rw [value_zero] at hs; omega
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact absurd hodd (by decide)
      have hj0 : mirror s ≠ 0 := mirror_ne_zero hs0
      have hbound : ∀ e, value (2 ^ (mirror s + e) + mirror s) ≤ p * x := by
        intro e
        have hjlt : mirror s < 2 ^ (mirror s + e) :=
          lt_of_lt_of_le Nat.lt_two_pow_self
            (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ e))
        have hbt : base (2 ^ (mirror s + e) + mirror s) = 2 ^ (mirror s + e) :=
          base_eq_of (by omega) (by rw [pow_succ]; omega)
        have ht0 : 2 ^ (mirror s + e) + mirror s ≠ 0 := by omega
        have htb : 2 ^ (mirror s + e) + mirror s ≠ base (2 ^ (mirror s + e) + mirror s) := by
          rw [hbt]; omega
        have hk : 2 ^ (mirror s + e) + mirror s - base (2 ^ (mirror s + e) + mirror s)
            = mirror s := by
          rw [hbt]; omega
        rw [value_of_ne ht0 htb, hk, mirror_mirror, hs]
        apply next_le
        show _ ∧ _
        refine ⟨?_, p, hp, hp2, by ring⟩
        rw [mem_S]
        rintro ⟨i, _, hi⟩
        exact hno i hi
      have hinj : Function.Injective (fun e : ℕ => value (2 ^ (mirror s + e) + mirror s)) := by
        intro a b hab
        have h1 : 2 ^ (mirror s + a) + mirror s = 2 ^ (mirror s + b) + mirror s :=
          value_injective hab
        have h2 : (2 : ℕ) ^ (mirror s + a) = 2 ^ (mirror s + b) := Nat.add_right_cancel h1
        have h3 := Nat.pow_right_injective (le_refl 2) h2
        omega
      have hfin : (Set.range (fun e : ℕ => value (2 ^ (mirror s + e) + mirror s))).Finite :=
        (Set.finite_Iic (p * x)).subset (by rintro _ ⟨e, rfl⟩; exact hbound e)
      exact (Set.infinite_range_of_injective hinj) hfin

theorem OMA.prime_value {t : ℕ} (hp : (value t).Prime) :
    t = 2 ∨ (t ≠ 0 ∧ t ≠ base t ∧ t - base t = 1) := by
  by_cases h0 : t = 0
  · subst h0; rw [value_zero] at hp; exact absurd hp Nat.not_prime_zero
  by_cases h : t = base t
  · left
    rw [value_of_eq h] at hp
    have hb : t = 2 ^ Nat.log 2 t := h
    rcases Nat.eq_zero_or_pos (Nat.log 2 t) with hl | hl
    · rw [hl] at hb
      simp at hb
      subst hb
      exact absurd hp Nat.not_prime_one
    · have hd : 2 ∣ t := by
        rw [hb]; exact dvd_pow_self 2 (by omega)
      rcases hp.eq_one_or_self_of_dvd 2 hd with h1 | h1 <;> omega
  · right
    refine ⟨h0, h, ?_⟩
    obtain ⟨_, q, hq, hq2, he⟩ := value_usable h0 h
    have hx : value (mirror (t - base t)) = 1 := by
      rw [he] at hp
      rcases Nat.prime_mul_iff.mp hp with ⟨_, h1⟩ | ⟨_, h1⟩
      · exact absurd h1 hq.ne_one
      · exact h1
    have h1 : value 1 = 1 := value_of_eq base_one.symm
    have h2 : mirror (t - base t) = 1 := value_injective (hx.trans h1.symm)
    have h3 := congrArg mirror h2
    rw [mirror_mirror, mirror_of_eq base_one.symm] at h3
    exact h3

theorem OMA.prime_lt {a b : ℕ} (ha0 : a ≠ 0) (ha : a ≠ base a) (ha1 : a - base a = 1)
    (hb0 : b ≠ 0) (hb : b ≠ base b) (hb1 : b - base b = 1) (hab : a < b) :
    value a < value b := by
  have hva := value_of_ne ha0 ha
  have hub := value_usable hb0 hb
  rw [ha1] at hva
  rw [hb1] at hub
  have hle : value a ≤ value b := by
    rw [hva]
    apply next_le
    show _ ∧ _
    refine ⟨?_, hub.2⟩
    rw [mem_S]
    rintro ⟨i, hi, hv⟩
    have h1 := value_injective hv
    omega
  have hne : value a ≠ value b := value_ne_of_lt hab
  omega

theorem OMA.value_odd : ∀ t, t % 2 = 1 → value t % 2 = 1 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    have h0 : t ≠ 0 := by omega
    by_cases h : t = base t
    · rw [value_of_eq h]; exact ht
    · obtain ⟨hk0, hklt, hplt, hp0⟩ := parent_facts h0 h
      obtain ⟨_, p, hp, hp2, he⟩ := value_usable h0 h
      have h1 := base_le h0
      have h2 := lt_two_base t
      have hk_odd : (t - base t) % 2 = 1 := by
        rcases base_one_or_even t with hb | hb
        · omega
        · omega
      have hx := ih _ hplt (mirror_odd hk_odd)
      have hp_odd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h3 | h3
        · exact absurd h3 hp2
        · exact h3
      rw [he, Nat.mul_mod, hx, hp_odd]

theorem OMA.value_two_mul : ∀ t, value (2 * t) = 2 * value t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases h0 : t = 0
    · subst h0; simp [value_zero]
    have hb := base_two_mul h0
    have hb1 := base_le h0
    have hb2 := lt_two_base t
    by_cases h : t = base t
    · rw [value_of_eq h, value_of_eq (by rw [hb]; omega)]
    · have h0d : 2 * t ≠ 0 := by omega
      have hd : 2 * t ≠ base (2 * t) := by rw [hb]; omega
      obtain ⟨hk0, hklt, hplt, hp0⟩ := parent_facts h0 h
      have hk : 2 * t - base (2 * t) = 2 * (t - base t) := by rw [hb]; omega
      have hpar : value (mirror (2 * t - base (2 * t))) = 2 * value (mirror (t - base t)) := by
        rw [hk, mirror_two_mul, ih _ hplt]
      have hu := value_usable h0 h
      have hud := value_usable h0d hd
      rw [hpar] at hud
      have h1 : value (2 * t) ≤ 2 * value t := by
        rw [value_of_ne h0d hd, hpar]
        apply next_le
        obtain ⟨hnot, p, hp, hp2, he⟩ := hu
        show _ ∧ _
        refine ⟨?_, p, hp, hp2, by rw [he]; ring⟩
        rw [mem_S]
        rintro ⟨i, hi, hv⟩
        obtain ⟨k, hk2⟩ : ∃ k, i = 2 * k ∨ i = 2 * k + 1 := ⟨i / 2, by omega⟩
        rcases hk2 with rfl | rfl
        · have h3 := ih k (by omega)
          apply hnot
          rw [mem_S]
          exact ⟨k, by omega, by omega⟩
        · have h3 := value_odd (2 * k + 1) (by omega)
          omega
      have h2 : 2 * value t ≤ value (2 * t) := by
        obtain ⟨hnotd, p, hp, hp2, he⟩ := hud
        have h3 : value t ≤ value (mirror (t - base t)) * p := by
          rw [value_of_ne h0 h]
          apply next_le
          show _ ∧ _
          refine ⟨?_, p, hp, hp2, rfl⟩
          rw [mem_S]
          rintro ⟨i, hi, hv⟩
          apply hnotd
          rw [mem_S]
          exact ⟨2 * i, by omega, by rw [ih i hi, hv, he]; ring⟩
        rw [he]
        nlinarith
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a359416.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b hab
    have h1 : mirror a = mirror b := OMA.value_injective hab
    have h2 := congrArg mirror h1
    rwa [OMA.mirror_mirror, OMA.mirror_mirror] at h2
  · intro m hm
    obtain ⟨t, ht⟩ := OMA.value_surj m hm
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [OMA.value_zero] at ht; omega
    refine ⟨mirror t, Nat.pos_of_ne_zero (OMA.mirror_ne_zero ht0), ?_⟩
    show value (mirror (mirror t)) = m
    rw [OMA.mirror_mirror]; exact ht
  · intro i j hij hi hj
    have hip : (value (mirror i)).Prime := hi
    have hjp : (value (mirror j)).Prime := hj
    show value (mirror i) < value (mirror j)
    have ei := OMA.mirror_mirror i
    have ej := OMA.mirror_mirror j
    have m2 : mirror 2 = 2 := OMA.mirror_of_eq OMA.base_two.symm
    rcases OMA.prime_value hip with h2 | ⟨a0, a1, a2⟩
    · have i2 : i = 2 := by rw [h2, m2] at ei; exact ei.symm
      rcases OMA.prime_value hjp with g2 | ⟨b0, b1, b2⟩
      · have j2 : j = 2 := by rw [g2, m2] at ej; exact ej.symm
        omega
      · rw [h2]
        have v2 : value 2 = 2 := OMA.value_of_eq OMA.base_two.symm
        have hne : mirror j ≠ 2 := by
          intro h
          rw [h] at b1
          exact b1 OMA.base_two.symm
        have h3 : value (mirror j) ≠ value 2 := fun h => hne (OMA.value_injective h)
        have h4 := hjp.two_le
        omega
    · have hi_eq := OMA.mirror_of_ne a0 a1
      rw [ei] at hi_eq
      have hi_lt := (OMA.parent_facts a0 a1).2.1
      rcases OMA.prime_value hjp with g2 | ⟨b0, b1, b2⟩
      · have j2 : j = 2 := by rw [g2, m2] at ej; exact ej.symm
        omega
      · have hj_eq := OMA.mirror_of_ne b0 b1
        rw [ej] at hj_eq
        exact OMA.prime_lt a0 a1 a2 b0 b1 b2 (by omega)
  · intro n
    show value (mirror (2 * n)) = 2 * value (mirror n)
    rw [OMA.mirror_two_mul, OMA.value_two_mul]
