import OMAStatements.S_oeis_a376687
import Mathlib

theorem OMA.swap_card (n : ℕ) (hn : n ≠ 0) (R : ℕ → ℕ → Prop) [∀ a b, Decidable (R a b)] :
    (n.divisors.filter (fun d => R d (n / d))).card
      = (n.divisors.filter (fun d => R (n / d) d)).card := by
  apply Finset.card_nbij' (fun d => n / d) (fun d => n / d)
  · intro d hd
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdn, _⟩, hR⟩ := hd
    refine ⟨⟨Nat.div_dvd_of_dvd hdn, hn⟩, ?_⟩
    rw [Nat.div_div_self hdn hn]; exact hR
  · intro d hd
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdn, _⟩, hR⟩ := hd
    refine ⟨⟨Nat.div_dvd_of_dvd hdn, hn⟩, ?_⟩
    rw [Nat.div_div_self hdn hn]; exact hR
  · intro d hd
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 hn
  · intro d hd
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Nat.mem_divisors] at hd
    exact Nat.div_div_self hd.1.1 hn

theorem OMA.two_c (n : ℕ) (hn : n ≠ 0) :
    (n.divisors.filter (fun d => Nat.gcd d (n / d) ≠ 1 ∧ Nat.gcd d (n / d) ≠ d ∧
        Nat.gcd d (n / d) ≠ n / d)).card = 2 * OMA.S_oeis_a376687.c n := by
  have h : (n.divisors.filter (fun d => n / d < d ∧ Nat.gcd d (n / d) ≠ 1 ∧ Nat.gcd d (n / d) ≠ d ∧
        Nat.gcd d (n / d) ≠ n / d)).card
      = (n.divisors.filter (fun d => d < n / d ∧ Nat.gcd (n / d) d ≠ 1 ∧ Nat.gcd (n / d) d ≠ n / d ∧
        Nat.gcd (n / d) d ≠ d)).card :=
    OMA.swap_card n hn (fun d e => e < d ∧ Nat.gcd d e ≠ 1 ∧ Nat.gcd d e ≠ d ∧ Nat.gcd d e ≠ e)
  have hc : OMA.S_oeis_a376687.c n
      = (n.divisors.filter (fun d => d < n / d ∧ Nat.gcd (n / d) d ≠ 1 ∧ Nat.gcd (n / d) d ≠ n / d ∧
        Nat.gcd (n / d) d ≠ d)).card := by
    unfold OMA.S_oeis_a376687.c
    congr 1
    apply Finset.filter_congr
    intro d _
    rw [Nat.gcd_comm (n / d) d]
    tauto
  have hA : (n.divisors.filter (fun d => d < n / d ∧ Nat.gcd d (n / d) ≠ 1 ∧ Nat.gcd d (n / d) ≠ d ∧
        Nat.gcd d (n / d) ≠ n / d)).card = OMA.S_oeis_a376687.c n := rfl
  have e1 : (n.divisors.filter (fun d => Nat.gcd d (n / d) ≠ 1 ∧ Nat.gcd d (n / d) ≠ d ∧
        Nat.gcd d (n / d) ≠ n / d)).card
      = (n.divisors.filter (fun d => d < n / d ∧ Nat.gcd d (n / d) ≠ 1 ∧ Nat.gcd d (n / d) ≠ d ∧
        Nat.gcd d (n / d) ≠ n / d)).card
      + (n.divisors.filter (fun d => n / d < d ∧ Nat.gcd d (n / d) ≠ 1 ∧ Nat.gcd d (n / d) ≠ d ∧
        Nat.gcd d (n / d) ≠ n / d)).card := by
    simp only [Finset.card_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    have f3 : d = n / d → Nat.gcd d (n / d) = d := by
      intro h; rw [← h]; exact Nat.gcd_self d
    split_ifs <;> omega
  rw [e1, hA, h, ← hc]
  omega

theorem OMA.gcnt (n : ℕ) (hn : n ≠ 0) :
    (n.divisors.filter (fun d => Nat.gcd d (n / d) = n / d)).card
      = (n.divisors.filter (fun d => Nat.gcd d (n / d) = d)).card := by
  have h : (n.divisors.filter (fun d => Nat.gcd d (n / d) = n / d)).card
      = (n.divisors.filter (fun d => Nat.gcd (n / d) d = d)).card :=
    OMA.swap_card n hn (fun d e => Nat.gcd d e = e)
  rw [h]
  congr 1
  apply Finset.filter_congr
  intro d _
  rw [Nat.gcd_comm]

theorem OMA.bounds (n : ℕ) (hn : 1 < n) :
    n.divisors.card + 2 ≤ 2 * OMA.S_oeis_a376687.c n
        + (n.divisors.filter (fun d => Nat.gcd d (n / d) = 1)).card
        + 2 * (n.divisors.filter (fun d => Nat.gcd d (n / d) = d)).card ∧
    2 * OMA.S_oeis_a376687.c n
        + (n.divisors.filter (fun d => Nat.gcd d (n / d) = 1)).card
        + 2 * (n.divisors.filter (fun d => Nat.gcd d (n / d) = d)).card ≤ n.divisors.card + 3 := by
  have hn0 : n ≠ 0 := by omega
  have hq : (n.divisors.filter (fun d => d = n / d)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Nat.mem_divisors] at ha hb
    have h1 : a * (n / a) = n := Nat.mul_div_cancel' ha.1.1
    have h2 : b * (n / b) = n := Nat.mul_div_cancel' hb.1.1
    rw [← ha.2] at h1
    rw [← hb.2] at h2
    exact Nat.mul_self_inj.mp (h1.trans h2.symm)
  have key : (n.divisors.filter (fun d => Nat.gcd d (n / d) ≠ 1 ∧ Nat.gcd d (n / d) ≠ d ∧
        Nat.gcd d (n / d) ≠ n / d)).card
      + (n.divisors.filter (fun d => Nat.gcd d (n / d) = 1)).card
      + (n.divisors.filter (fun d => Nat.gcd d (n / d) = d)).card
      + (n.divisors.filter (fun d => Nat.gcd d (n / d) = n / d)).card
      = n.divisors.card + (n.divisors.filter (fun d => d = 1)).card
        + (n.divisors.filter (fun d => d = n)).card
        + (n.divisors.filter (fun d => d = n / d)).card := by
    rw [Finset.card_eq_sum_ones n.divisors]
    simp only [Finset.card_filter]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hde : d * (n / d) = n := Nat.mul_div_cancel' hdn
    have f1 : d = 1 → Nat.gcd d (n / d) = 1 := by
      intro h; rw [h]; exact Nat.gcd_one_left _
    have f2 : n / d = 1 → Nat.gcd d (n / d) = 1 := by
      intro h; rw [h]; exact Nat.gcd_one_right _
    have f3 : d = n / d → Nat.gcd d (n / d) = d := by
      intro h; rw [← h]; exact Nat.gcd_self d
    have f4 : d = n ↔ n / d = 1 := by
      constructor
      · intro h; rw [h]; exact Nat.div_self (by omega)
      · intro h; rw [h] at hde; omega
    have f5 : ¬ (d = 1 ∧ n / d = 1) := by
      rintro ⟨h1, h2⟩; rw [h2, h1] at hde; omega
    split_ifs <;> omega
  have h1 : (n.divisors.filter (fun d => d = 1)).card = 1 := by
    rw [Finset.filter_eq']; simp [hn0]
  have h2 : (n.divisors.filter (fun d => d = n)).card = 1 := by
    rw [Finset.filter_eq']; simp [hn0]
  rw [OMA.two_c n hn0, OMA.gcnt n hn0, h1, h2] at key
  constructor <;> omega

theorem OMA.cnt_mul (R : ℕ → ℕ → Prop) [∀ a b, Decidable (R a b)] (a b : ℕ) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : Nat.Coprime a b)
    (hR : ∀ d1 d2, d1 ∣ a → d2 ∣ b →
      (R (d1 * d2) (a / d1 * (b / d2)) ↔ R d1 (a / d1) ∧ R d2 (b / d2))) :
    ((a * b).divisors.filter (fun d => R d (a * b / d))).card
      = (a.divisors.filter (fun d => R d (a / d))).card
        * (b.divisors.filter (fun d => R d (b / d))).card := by
  rw [← Finset.card_product]
  symm
  apply Finset.card_bij (fun x _ => x.1 * x.2)
  · rintro ⟨d1, d2⟩ hx
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hx
    obtain ⟨⟨⟨h1, _⟩, r1⟩, ⟨⟨h2, _⟩, r2⟩⟩ := hx
    show d1 * d2 ∈ _
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨Nat.mul_dvd_mul h1 h2, Nat.mul_ne_zero ha hb⟩, ?_⟩
    rw [Nat.mul_div_mul_comm h1 h2]
    exact (hR d1 d2 h1 h2).mpr ⟨r1, r2⟩
  · rintro ⟨d1, d2⟩ hx ⟨d3, d4⟩ hy heq
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors] at hx hy
    obtain ⟨⟨⟨h1, _⟩, _⟩, ⟨⟨h2, _⟩, _⟩⟩ := hx
    obtain ⟨⟨⟨h3, _⟩, _⟩, ⟨⟨h4, _⟩, _⟩⟩ := hy
    change d1 * d2 = d3 * d4 at heq
    have c1 : Nat.Coprime d1 d4 :=
      Nat.Coprime.coprime_dvd_left h1 (Nat.Coprime.coprime_dvd_right h4 hab)
    have c2 : Nat.Coprime d3 d2 :=
      Nat.Coprime.coprime_dvd_left h3 (Nat.Coprime.coprime_dvd_right h2 hab)
    have e1 : d1 ∣ d3 := c1.dvd_of_dvd_mul_right (Dvd.intro d2 heq)
    have e2 : d3 ∣ d1 := c2.dvd_of_dvd_mul_right (Dvd.intro d4 heq.symm)
    have e3 : d1 = d3 := Nat.dvd_antisymm e1 e2
    have hpos : 0 < d1 := Nat.pos_of_dvd_of_pos h1 (Nat.pos_of_ne_zero ha)
    have e4 : d2 = d4 := Nat.eq_of_mul_eq_mul_left hpos (by rw [heq, e3])
    rw [e3, e4]
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdvd, _⟩, r⟩ := hd
    have hg : Nat.gcd d a * Nat.gcd d b = d := by
      rw [← Nat.Coprime.gcd_mul d hab]; exact Nat.gcd_eq_left hdvd
    have h1 : Nat.gcd d a ∣ a := Nat.gcd_dvd_right d a
    have h2 : Nat.gcd d b ∣ b := Nat.gcd_dvd_right d b
    have r2 : R (Nat.gcd d a * Nat.gcd d b) (a / Nat.gcd d a * (b / Nat.gcd d b)) := by
      rw [← Nat.mul_div_mul_comm h1 h2, hg]; exact r
    have h3 := (hR _ _ h1 h2).mp r2
    refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, hg⟩
    simp only [Finset.mem_product, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨⟨h1, ha⟩, h3.1⟩, ⟨⟨h2, hb⟩, h3.2⟩⟩

theorem OMA.u_mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : Nat.Coprime a b) :
    ((a * b).divisors.filter (fun d => Nat.gcd d (a * b / d) = 1)).card
      = (a.divisors.filter (fun d => Nat.gcd d (a / d) = 1)).card
        * (b.divisors.filter (fun d => Nat.gcd d (b / d) = 1)).card := by
  refine OMA.cnt_mul (fun d e => Nat.gcd d e = 1) a b ha hb hab ?_
  intro d1 d2 h1 h2
  have c12 : Nat.Coprime d1 (b / d2) :=
    Nat.Coprime.coprime_dvd_left h1 (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd h2) hab)
  have c21 : Nat.Coprime d2 (a / d1) :=
    Nat.Coprime.coprime_dvd_left h2 (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd h1) hab.symm)
  show Nat.Coprime (d1 * d2) (a / d1 * (b / d2)) ↔ Nat.Coprime d1 (a / d1) ∧ Nat.Coprime d2 (b / d2)
  rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  tauto

theorem OMA.l_mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : Nat.Coprime a b) :
    ((a * b).divisors.filter (fun d => Nat.gcd d (a * b / d) = d)).card
      = (a.divisors.filter (fun d => Nat.gcd d (a / d) = d)).card
        * (b.divisors.filter (fun d => Nat.gcd d (b / d) = d)).card := by
  refine OMA.cnt_mul (fun d e => Nat.gcd d e = d) a b ha hb hab ?_
  intro d1 d2 h1 h2
  have c12 : Nat.Coprime d1 (b / d2) :=
    Nat.Coprime.coprime_dvd_left h1 (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd h2) hab)
  have c21 : Nat.Coprime d2 (a / d1) :=
    Nat.Coprime.coprime_dvd_left h2 (Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd h1) hab.symm)
  show Nat.gcd (d1 * d2) (a / d1 * (b / d2)) = d1 * d2
    ↔ Nat.gcd d1 (a / d1) = d1 ∧ Nat.gcd d2 (b / d2) = d2
  simp only [Nat.gcd_eq_left_iff_dvd]
  constructor
  · intro h
    exact ⟨c12.dvd_of_dvd_mul_right ((Dvd.intro d2 rfl).trans h),
      c21.dvd_of_dvd_mul_left ((Dvd.intro_left d1 rfl).trans h)⟩
  · rintro ⟨h3, h4⟩
    exact Nat.mul_dvd_mul h3 h4

theorem OMA.tau_pp (p f : ℕ) (hp : p.Prime) : (p ^ f).divisors.card = f + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem OMA.u_pp (p f : ℕ) (hp : p.Prime) (hf : 1 ≤ f) :
    ((p ^ f).divisors.filter (fun d => Nat.gcd d (p ^ f / d) = 1)).card = 2 := by
  rw [Nat.divisors_prime_pow hp, Finset.filter_map, Finset.card_map]
  refine (congrArg Finset.card (Finset.filter_congr (q := fun x => x = 0 ∨ x = f)
    (fun x hx => ?_))).trans ?_
  · have hx2 : x ≤ f := by have := Finset.mem_range.mp hx; omega
    show Nat.gcd (p ^ x) (p ^ f / p ^ x) = 1 ↔ x = 0 ∨ x = f
    rw [Nat.pow_div hx2 hp.pos]
    constructor
    · intro hg
      by_contra hcon
      have d1 : p ∣ p ^ x := dvd_pow_self p (by omega)
      have d2 : p ∣ p ^ (f - x) := dvd_pow_self p (by omega)
      have h3 := Nat.dvd_gcd d1 d2
      rw [hg] at h3
      exact hp.one_lt.ne.symm (Nat.dvd_one.mp h3)
    · rintro (rfl | rfl) <;> simp
  · have h4 : (Finset.range (f + 1)).filter (fun x => x = 0 ∨ x = f) = {0, f} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [h4, Finset.card_pair (by omega)]

theorem OMA.l_pp (p f : ℕ) (hp : p.Prime) :
    ((p ^ f).divisors.filter (fun d => Nat.gcd d (p ^ f / d) = d)).card = f / 2 + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.filter_map, Finset.card_map]
  refine (congrArg Finset.card (Finset.filter_congr (q := fun x => 2 * x ≤ f)
    (fun x hx => ?_))).trans ?_
  · have hx2 : x ≤ f := by have := Finset.mem_range.mp hx; omega
    show Nat.gcd (p ^ x) (p ^ f / p ^ x) = p ^ x ↔ 2 * x ≤ f
    rw [Nat.pow_div hx2 hp.pos, Nat.gcd_eq_left_iff_dvd, Nat.pow_dvd_pow_iff_le_right hp.one_lt]
    omega
  · have h4 : (Finset.range (f + 1)).filter (fun x => 2 * x ≤ f) = Finset.range (f / 2 + 1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [h4, Finset.card_range]

theorem OMA.u_le_l (m : ℕ) (hm : ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m) :
    (m.divisors.filter (fun d => Nat.gcd d (m / d) = 1)).card
      ≤ (m.divisors.filter (fun d => Nat.gcd d (m / d) = d)).card := by
  revert hm
  refine Nat.recOnPosPrimePosCoprime (motive := fun m => (∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m) →
    (m.divisors.filter (fun d => Nat.gcd d (m / d) = 1)).card
      ≤ (m.divisors.filter (fun d => Nat.gcd d (m / d) = d)).card) ?_ ?_ ?_ ?_ m
  · intro p n hp hn hm
    have h2 : 2 ≤ n :=
      (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (hm p hp (dvd_pow_self p (by omega)))
    rw [OMA.u_pp p n hp (by omega), OMA.l_pp p n hp]
    omega
  · intro _; simp
  · intro _; decide
  · intro a b ha hb hab iha ihb hm
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    rw [OMA.u_mul a b ha0 hb0 hab, OMA.l_mul a b ha0 hb0 hab]
    apply Nat.mul_le_mul
    · apply iha
      intro p hp hpa
      have h1 : p ^ 2 ∣ a * b := hm p hp (Dvd.dvd.mul_right hpa b)
      have hc : Nat.Coprime (p ^ 2) b :=
        Nat.Coprime.pow_left 2 (Nat.Coprime.coprime_dvd_left hpa hab)
      exact hc.dvd_of_dvd_mul_right h1
    · apply ihb
      intro p hp hpb
      have h1 : p ^ 2 ∣ a * b := hm p hp (Dvd.dvd.mul_left hpb a)
      have hc : Nat.Coprime (p ^ 2) a :=
        Nat.Coprime.pow_left 2 (Nat.Coprime.coprime_dvd_left hpb hab.symm)
      exact hc.dvd_of_dvd_mul_left h1

theorem OMA.repl (a b m : ℕ) (ha : 1 < a) (hb : 1 < b) (hm : m ≠ 0) (cam : Nat.Coprime a m)
    (cbm : Nat.Coprime b m)
    (H : a.divisors.card * m.divisors.card
          + (b.divisors.filter (fun d => Nat.gcd d (b / d) = 1)).card
            * (m.divisors.filter (fun d => Nat.gcd d (m / d) = 1)).card
          + 2 * ((b.divisors.filter (fun d => Nat.gcd d (b / d) = d)).card
            * (m.divisors.filter (fun d => Nat.gcd d (m / d) = d)).card)
        ≤ b.divisors.card * m.divisors.card
          + (a.divisors.filter (fun d => Nat.gcd d (a / d) = 1)).card
            * (m.divisors.filter (fun d => Nat.gcd d (m / d) = 1)).card
          + 2 * ((a.divisors.filter (fun d => Nat.gcd d (a / d) = d)).card
            * (m.divisors.filter (fun d => Nat.gcd d (m / d) = d)).card)) :
    OMA.S_oeis_a376687.c (a * m) ≤ OMA.S_oeis_a376687.c (b * m) := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  have ham : 1 < a * m := by nlinarith
  have hbm : 1 < b * m := by nlinarith
  have h1 := (OMA.bounds (a * m) ham).2
  have h2 := (OMA.bounds (b * m) hbm).1
  rw [OMA.u_mul a m ha0 hm cam, OMA.l_mul a m ha0 hm cam, Nat.Coprime.card_divisors_mul cam] at h1
  rw [OMA.u_mul b m hb0 hm cbm, OMA.l_mul b m hb0 hm cbm, Nat.Coprime.card_divisors_mul cbm] at h2
  omega

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a376687.main := by
  intro k hrec hC
  obtain ⟨hk1, hrec⟩ := hrec
  obtain ⟨d, hd, hpf, hnd1, hnd2⟩ := hC
  have hk0 : k ≠ 0 := by omega
  have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
  have hdd : d * (k / d) = k := Nat.mul_div_cancel' hdk
  generalize k / d = d2 at hpf hnd1 hnd2 hdd
  have hd0 : d ≠ 0 := by rintro rfl; rw [Nat.zero_mul] at hdd; exact hk0 hdd.symm
  have hd20 : d2 ≠ 0 := by rintro rfl; rw [Nat.mul_zero] at hdd; exact hk0 hdd.symm
  have hpow : ∀ p : ℕ, p.Prime → p ∣ k → p ^ 2 ∣ k := by
    intro p hp hpk
    rw [← hdd] at hpk
    have h1 : p ∣ d ∧ p ∣ d2 := by
      rcases (Nat.Prime.dvd_mul hp).mp hpk with h | h
      · refine ⟨h, ?_⟩
        have h5 : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, h, hd0⟩
        rw [hpf] at h5
        exact (Nat.mem_primeFactors.mp h5).2.1
      · refine ⟨?_, h⟩
        have h5 : p ∈ d2.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, h, hd20⟩
        rw [← hpf] at h5
        exact (Nat.mem_primeFactors.mp h5).2.1
    rw [← hdd, pow_two]
    exact Nat.mul_dvd_mul h1.1 h1.2
  have hcube : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → x.primeFactors = y.primeFactors → ¬ x ∣ y →
      ∃ p, p.Prime ∧ p ^ 2 ∣ x ∧ p ∣ y ∧ y.factorization p < x.factorization p := by
    intro x y hx hy hxy hnd
    rw [← Nat.factorization_le_iff_dvd hx hy, Finsupp.le_def] at hnd
    push_neg at hnd
    obtain ⟨p, hp⟩ := hnd
    have hpx : p ∈ x.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
    have hpp : p.Prime := (Nat.mem_primeFactors.mp hpx).1
    have hpy : p ∣ y := by rw [hxy] at hpx; exact (Nat.mem_primeFactors.mp hpx).2.1
    have h1 : 0 < y.factorization p := hpp.factorization_pos_of_dvd hy hpy
    refine ⟨p, hpp, ?_, hpy, hp⟩
    rw [hpp.pow_dvd_iff_le_factorization hx]; omega
  obtain ⟨p1, hp1, h1a, h1b, h1c⟩ := hcube d d2 hd0 hd20 hpf hnd1
  obtain ⟨p2, hp2, h2a, h2b, h2c⟩ := hcube d2 d hd20 hd0 hpf.symm hnd2
  have hc1 : p1 ^ 3 ∣ k := by
    have h := Nat.mul_dvd_mul h1a h1b
    rw [hdd] at h
    have e : p1 ^ 3 = p1 ^ 2 * p1 := by ring
    rw [e]; exact h
  have hc2 : p2 ^ 3 ∣ k := by
    have h := Nat.mul_dvd_mul h2b h2a
    rw [hdd] at h
    have e : p2 ^ 3 = p2 * p2 ^ 2 := by ring
    rw [e]; exact h
  have hne : p1 ≠ p2 := by
    intro h; rw [h] at h1c; omega
  have hne2 : k.primeFactors.Nonempty :=
    ⟨p1, Nat.mem_primeFactors.mpr ⟨hp1, (dvd_pow_self p1 (by norm_num)).trans hc1, hk0⟩⟩
  obtain ⟨P, hPmem, hPmax⟩ := Finset.exists_max_image k.primeFactors id hne2
  have hP : P.Prime := (Nat.mem_primeFactors.mp hPmem).1
  have hPk : P ∣ k := (Nat.mem_primeFactors.mp hPmem).2.1
  obtain ⟨q, hq, hPq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul P hP.ne_zero
  have hqk : ¬ q ∣ k := by
    intro h
    have h5 : q ≤ P := hPmax q (Nat.mem_primeFactors.mpr ⟨hq, h, hk0⟩)
    omega
  have hpm : ∀ a m : ℕ, k = a * m → Nat.Coprime a m →
      ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ∣ m := by
    intro a m hk cam p hp hpm
    have h0 : p ∣ k := by rw [hk]; exact Dvd.dvd.mul_left hpm a
    have h1 : p ^ 2 ∣ a * m := by rw [← hk]; exact hpow p hp h0
    have hc : Nat.Coprime (p ^ 2) a :=
      Nat.Coprime.pow_left 2 (Nat.Coprime.coprime_dvd_left hpm cam.symm)
    exact hc.dvd_of_dvd_mul_left h1
  have fin : ∀ a b m : ℕ, k = a * m → 1 < a → 1 < b → b < a → Nat.Coprime a m →
      Nat.Coprime b m →
      (a.divisors.card * m.divisors.card
          + (b.divisors.filter (fun d => Nat.gcd d (b / d) = 1)).card
            * (m.divisors.filter (fun d => Nat.gcd d (m / d) = 1)).card
          + 2 * ((b.divisors.filter (fun d => Nat.gcd d (b / d) = d)).card
            * (m.divisors.filter (fun d => Nat.gcd d (m / d) = d)).card)
        ≤ b.divisors.card * m.divisors.card
          + (a.divisors.filter (fun d => Nat.gcd d (a / d) = 1)).card
            * (m.divisors.filter (fun d => Nat.gcd d (m / d) = 1)).card
          + 2 * ((a.divisors.filter (fun d => Nat.gcd d (a / d) = d)).card
            * (m.divisors.filter (fun d => Nat.gcd d (m / d) = d)).card)) → False := by
    intro a b m hk ha hb hba cam cbm H
    have hm0 : m ≠ 0 := by rintro rfl; rw [Nat.mul_zero] at hk; exact hk0 hk
    have hle := OMA.repl a b m ha hb hm0 cam cbm H
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
    have hlt : b * m < k := by rw [hk]; exact mul_lt_mul_of_pos_right hba hmpos
    have hpos : 1 ≤ b * m := Nat.mul_pos (by omega) hmpos
    have h5 := hrec (b * m) hpos hlt
    rw [hk] at h5
    omega
  by_cases h3 : P ^ 3 ∣ k
  · obtain ⟨e, m, hPm, hkm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0 P hP.ne_one
    have cPm : Nat.Coprime P m := (Nat.Prime.coprime_iff_not_dvd hP).mpr hPm
    have he : 3 ≤ e := by
      have h6 : P ^ 3 ∣ P ^ e := by
        rw [hkm] at h3
        exact (Nat.Coprime.pow_left 3 cPm).dvd_of_dvd_mul_right h3
      exact (Nat.pow_dvd_pow_iff_le_right hP.one_lt).mp h6
    have cqm : Nat.Coprime q m := (Nat.Prime.coprime_iff_not_dvd hq).mpr
      (fun h => hqk (by rw [hkm]; exact Dvd.dvd.mul_left h _))
    have cPq : Nat.Coprime (P ^ (e - 2)) (q ^ 1) :=
      Nat.Coprime.pow _ _ ((Nat.coprime_primes hP hq).mpr (by omega))
    have hUL := OMA.u_le_l m (hpm (P ^ e) m hkm (Nat.Coprime.pow_left e cPm))
    refine fin (P ^ e) (P ^ (e - 2) * q ^ 1) m hkm ?_ ?_ ?_ (Nat.Coprime.pow_left e cPm)
      (Nat.Coprime.mul_left (Nat.Coprime.pow_left (e - 2) cPm) (Nat.Coprime.pow_left 1 cqm)) ?_
    · exact Nat.one_lt_pow (by omega) hP.one_lt
    · have h7 : 0 < P ^ (e - 2) := pow_pos hP.pos _
      rw [pow_one]; exact lt_of_lt_of_le hq.one_lt (Nat.le_mul_of_pos_left _ h7)
    · have h7 : 0 < P ^ (e - 2) := pow_pos hP.pos _
      have h8 : q < P ^ 2 := by
        have h9 : q ≠ P * P := by
          intro h; rw [h] at hq; exact Nat.not_prime_mul hP.ne_one hP.ne_one hq
        have h10 : 2 ≤ P := hP.two_le
        have h11 : 2 * P ≤ P * P := Nat.mul_le_mul_right P h10
        rw [pow_two]; omega
      have h12 : P ^ e = P ^ (e - 2) * P ^ 2 := by rw [← pow_add]; congr 1; omega
      rw [h12, pow_one]
      exact mul_lt_mul_of_pos_left h8 h7
    · rw [OMA.tau_pp P e hP, OMA.u_pp P e hP (by omega), OMA.l_pp P e hP,
        Nat.Coprime.card_divisors_mul cPq,
        OMA.u_mul _ _ (pow_ne_zero _ hP.ne_zero) (pow_ne_zero _ hq.ne_zero) cPq,
        OMA.l_mul _ _ (pow_ne_zero _ hP.ne_zero) (pow_ne_zero _ hq.ne_zero) cPq,
        OMA.tau_pp P (e - 2) hP, OMA.tau_pp q 1 hq, OMA.u_pp P (e - 2) hP (by omega),
        OMA.u_pp q 1 hq (by omega), OMA.l_pp P (e - 2) hP, OMA.l_pp q 1 hq]
      have hE : (e - 2) / 2 + 1 = e / 2 := by omega
      have h1 : (1 / 2 + 1 : ℕ) = 1 := by norm_num
      have hT : (e + 1) * m.divisors.card ≤ (e - 2 + 1) * (1 + 1) * m.divisors.card :=
        Nat.mul_le_mul_right _ (by omega)
      rw [hE, h1]
      first | linarith [hT, hUL] | nlinarith [hT, hUL]
  · have hp1P : p1 ≠ P := by
      intro h; rw [h] at hc1; exact h3 hc1
    obtain ⟨e, m1, hPm1, hkm1⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0 P hP.ne_one
    have cPm1 : Nat.Coprime P m1 := (Nat.Prime.coprime_iff_not_dvd hP).mpr hPm1
    have he : e = 2 := by
      have h6 : P ^ 2 ∣ P ^ e := by
        have h7 := hpow P hP hPk
        rw [hkm1] at h7
        exact (Nat.Coprime.pow_left 2 cPm1).dvd_of_dvd_mul_right h7
      have h8 : 2 ≤ e := (Nat.pow_dvd_pow_iff_le_right hP.one_lt).mp h6
      have h9 : ¬ 3 ≤ e := by
        intro h
        apply h3
        rw [hkm1]
        exact Dvd.dvd.mul_right (pow_dvd_pow P h) m1
      omega
    subst he
    have hm10 : m1 ≠ 0 := by rintro rfl; rw [Nat.mul_zero] at hkm1; exact hk0 hkm1
    obtain ⟨f, m, hpm1, hm1⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm10 p1 hp1.ne_one
    have cpm : Nat.Coprime p1 m := (Nat.Prime.coprime_iff_not_dvd hp1).mpr hpm1
    have cp1P : Nat.Coprime p1 P := (Nat.coprime_primes hp1 hP).mpr hp1P
    have hf : 3 ≤ f := by
      have h6 : p1 ^ 3 ∣ P ^ 2 * (p1 ^ f * m) := by rw [← hm1, ← hkm1]; exact hc1
      have h7 : p1 ^ 3 ∣ p1 ^ f * m := (Nat.Coprime.pow 3 2 cp1P).dvd_of_dvd_mul_left h6
      have h8 : p1 ^ 3 ∣ p1 ^ f := (Nat.Coprime.pow_left 3 cpm).dvd_of_dvd_mul_right h7
      exact (Nat.pow_dvd_pow_iff_le_right hp1.one_lt).mp h8
    have hkm : k = P ^ 2 * p1 ^ f * m := by rw [hkm1, hm1, mul_assoc]
    have cPm : Nat.Coprime P m :=
      Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ hm1.symm) cPm1
    have cqm : Nat.Coprime q m := (Nat.Prime.coprime_iff_not_dvd hq).mpr
      (fun h => hqk (by rw [hkm]; exact Dvd.dvd.mul_left h _))
    have cPq0 : Nat.Coprime P q := (Nat.coprime_primes hP hq).mpr (by omega)
    have hp1q : p1 ≠ q := by
      intro h; apply hqk; rw [← h]; exact (dvd_pow_self p1 (by norm_num)).trans hc1
    have cp1q : Nat.Coprime p1 q := (Nat.coprime_primes hp1 hq).mpr hp1q
    have cam : Nat.Coprime (P ^ 2 * p1 ^ f) m :=
      Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 cPm) (Nat.Coprime.pow_left f cpm)
    have cbm : Nat.Coprime (P ^ 1 * (p1 ^ (f - 1) * q ^ 1)) m :=
      Nat.Coprime.mul_left (Nat.Coprime.pow_left 1 cPm)
        (Nat.Coprime.mul_left (Nat.Coprime.pow_left (f - 1) cpm) (Nat.Coprime.pow_left 1 cqm))
    have cA : Nat.Coprime (P ^ 2) (p1 ^ f) := Nat.Coprime.pow 2 f cp1P.symm
    have cB1 : Nat.Coprime (P ^ 1) (p1 ^ (f - 1) * q ^ 1) :=
      Nat.Coprime.mul_right (Nat.Coprime.pow 1 (f - 1) cp1P.symm) (Nat.Coprime.pow 1 1 cPq0)
    have cB2 : Nat.Coprime (p1 ^ (f - 1)) (q ^ 1) := Nat.Coprime.pow (f - 1) 1 cp1q
    have hUL := OMA.u_le_l m (hpm (P ^ 2 * p1 ^ f) m hkm cam)
    have hX : 0 < P ^ 1 * p1 ^ (f - 1) := Nat.mul_pos (pow_pos hP.pos _) (pow_pos hp1.pos _)
    refine fin (P ^ 2 * p1 ^ f) (P ^ 1 * (p1 ^ (f - 1) * q ^ 1)) m hkm ?_ ?_ ?_ cam cbm ?_
    · have h7 : 1 < P ^ 2 := Nat.one_lt_pow (by norm_num) hP.one_lt
      have h8 : 0 < p1 ^ f := pow_pos hp1.pos _
      exact lt_of_lt_of_le h7 (Nat.le_mul_of_pos_right _ h8)
    · have h9 : 0 < p1 ^ (f - 1) * q ^ 1 := Nat.mul_pos (pow_pos hp1.pos _) (pow_pos hq.pos _)
      have h10 : 1 < P ^ 1 := by rw [pow_one]; exact hP.one_lt
      exact lt_of_lt_of_le h10 (Nat.le_mul_of_pos_right _ h9)
    · have h11 : q < P * p1 := by
        have h12 : q ≠ P * p1 := by
          intro h; rw [h] at hq; exact Nat.not_prime_mul hP.ne_one hp1.ne_one hq
        have h13 : 2 * P ≤ P * p1 := by
          have h17 := Nat.mul_le_mul_left P hp1.two_le
          omega
        omega
      have h14 : P ^ 2 * p1 ^ f = P ^ 1 * p1 ^ (f - 1) * (P * p1) := by
        have h15 : p1 ^ f = p1 ^ (f - 1) * p1 := by rw [← pow_succ]; congr 1; omega
        rw [h15]; ring
      have h16 : P ^ 1 * (p1 ^ (f - 1) * q ^ 1) = P ^ 1 * p1 ^ (f - 1) * q := by ring
      rw [h14, h16]
      exact mul_lt_mul_of_pos_left h11 hX
    · have n1 : P ^ 2 ≠ 0 := pow_ne_zero _ hP.ne_zero
      have n2 : p1 ^ f ≠ 0 := pow_ne_zero _ hp1.ne_zero
      have n3 : P ^ 1 ≠ 0 := pow_ne_zero _ hP.ne_zero
      have n4 : p1 ^ (f - 1) ≠ 0 := pow_ne_zero _ hp1.ne_zero
      have n5 : q ^ 1 ≠ 0 := pow_ne_zero _ hq.ne_zero
      have n6 : p1 ^ (f - 1) * q ^ 1 ≠ 0 := Nat.mul_ne_zero n4 n5
      rw [Nat.Coprime.card_divisors_mul cA, OMA.u_mul _ _ n1 n2 cA, OMA.l_mul _ _ n1 n2 cA,
        Nat.Coprime.card_divisors_mul cB1, OMA.u_mul _ _ n3 n6 cB1, OMA.l_mul _ _ n3 n6 cB1,
        Nat.Coprime.card_divisors_mul cB2, OMA.u_mul _ _ n4 n5 cB2, OMA.l_mul _ _ n4 n5 cB2,
        OMA.tau_pp P 2 hP, OMA.tau_pp p1 f hp1, OMA.tau_pp P 1 hP, OMA.tau_pp p1 (f - 1) hp1,
        OMA.tau_pp q 1 hq, OMA.u_pp P 2 hP (by norm_num), OMA.u_pp p1 f hp1 (by omega),
        OMA.u_pp P 1 hP (by norm_num), OMA.u_pp p1 (f - 1) hp1 (by omega),
        OMA.u_pp q 1 hq (by norm_num), OMA.l_pp P 2 hP, OMA.l_pp p1 f hp1, OMA.l_pp P 1 hP,
        OMA.l_pp p1 (f - 1) hp1, OMA.l_pp q 1 hq]
      have h1 : (1 / 2 + 1 : ℕ) = 1 := by norm_num
      have h2 : (2 / 2 + 1 : ℕ) = 2 := by norm_num
      have hT : (2 + 1) * (f + 1) * m.divisors.card
          ≤ (1 + 1) * ((f - 1 + 1) * (1 + 1)) * m.divisors.card :=
        Nat.mul_le_mul_right _ (by omega)
      have hAB : 2 * ((f - 1) / 2 + 1) + 4 ≤ 4 * (f / 2 + 1) := by omega
      have hL := Nat.mul_le_mul_right
        (m.divisors.filter (fun d => Nat.gcd d (m / d) = d)).card hAB
      rw [h1, h2]
      first | linarith [hT, hUL, hL] | nlinarith [hT, hUL, hL]
