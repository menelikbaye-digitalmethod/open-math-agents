import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R4

open Finset

namespace A5E396

lemma borrow_iff {m L n : ℕ} (hm : 0 < m) (h : L ≤ n) :
    m ≤ L % m + (n - L) % m ↔ n % m < L % m := by
  have hx : L % m < m := Nat.mod_lt _ hm
  have hy : (n - L) % m < m := Nat.mod_lt _ hm
  have hn : n % m = (L % m + (n - L) % m) % m := by
    rw [← Nat.add_mod, Nat.add_sub_cancel' h]
  by_cases hs : L % m + (n - L) % m < m
  · rw [Nat.mod_eq_of_lt hs] at hn
    omega
  · rw [Nat.mod_eq_sub_mod (not_lt.1 hs),
      Nat.mod_eq_of_lt (show L % m + (n - L) % m - m < m by omega)] at hn
    omega

lemma vdesc {p n L b : ℕ} (hp : p.Prime) (hL : L ≤ n) (hb : Nat.log p n < b) :
    (n.descFactorial L).factorization p =
      L.factorial.factorization p + #{i ∈ Ico 1 b | n % p ^ i < L % p ^ i} := by
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hL).ne', Finsupp.add_apply,
    Nat.factorization_choose hp hL hb]
  congr 2
  apply Finset.filter_congr
  intro i _
  exact borrow_iff (pow_pos hp.pos _) hL

lemma vcb {p n b : ℕ} (hp : p.Prime) (hb : Nat.log p (2 * n) < b) :
    n.centralBinom.factorization p = #{i ∈ Ico 1 b | p ^ i ≤ 2 * (n % p ^ i)} := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [two_mul] at hb
  rw [Nat.factorization_choose' hp hb]
  congr 1
  apply Finset.filter_congr
  intro i _
  rw [two_mul]

lemma dvd_descFactorial_aux (n : ℕ) : ∀ L i : ℕ, i < L → (n - i) ∣ n.descFactorial L := by
  intro L
  induction L with
  | zero => intro i hi; omega
  | succ L ih =>
    intro i hi
    rw [Nat.descFactorial_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact dvd_mul_of_dvd_right (ih i h) _
    · subst h; exact dvd_mul_right _ _

end A5E396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R4.H1 := by
  intro p a r L hp hr
  have hp1 := hp.one_lt
  have hp2 := hp.two_le
  constructor
  · intro hall
    by_cases hLr : L ≤ r
    · exact ⟨hLr, hall r hLr (Nat.ModEq.refl r)⟩
    · exfalso
      push Not at hLr
      set m := a + L + 2 with hm
      set n := r + p ^ m with hn
      have hpa : p ^ a < p ^ m := Nat.pow_lt_pow_right hp1 (by omega)
      have hpm : m < p ^ m := Nat.lt_pow_self hp1
      have hLn : L ≤ n := by omega
      have hcong : n ≡ r [MOD p ^ a] := by
        have : p ^ a ∣ p ^ m := pow_dvd_pow p (by omega)
        rw [hn]
        exact (Nat.modEq_iff_dvd' (by omega)).2 (by simpa using this) |>.symm
      have key := hall n hLn hcong
      -- lower bound on the left
      have hdesc0 : n.descFactorial L ≠ 0 := (Nat.descFactorial_pos.2 hLn).ne'
      have hdvd : p ^ m ∣ n.descFactorial L := by
        have := A5E396.dvd_descFactorial_aux n L r hLr
        rwa [hn, Nat.add_sub_cancel_left] at this
      have hlow : m ≤ (n.descFactorial L).factorization p :=
        (hp.pow_dvd_iff_le_factorization hdesc0).1 hdvd
      -- upper bound on the right
      have hb : Nat.log p (2 * n) < Nat.log p (2 * n) + 1 := Nat.lt_succ_self _
      rw [A5E396.vcb hp hb] at key
      have hsub : {i ∈ Ico 1 (Nat.log p (2 * n) + 1) | p ^ i ≤ 2 * (n % p ^ i)} ⊆
          insert (m + 1) (Icc 1 a) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_Ico] at hi
        obtain ⟨⟨hi1, _⟩, hci⟩ := hi
        rw [Finset.mem_insert, Finset.mem_Icc]
        by_contra hcon
        push Not at hcon
        obtain ⟨hne, hia⟩ := hcon
        have hia' : a < i := hia hi1
        rcases le_or_gt i m with him | him
        · -- n % p^i = r
          have hpi : p ^ a < p ^ i := Nat.pow_lt_pow_right hp1 hia'
          have hmod : n % p ^ i = r := by
            have hd : p ^ i ∣ p ^ m := pow_dvd_pow p him
            obtain ⟨c, hc⟩ := hd
            rw [hn, hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at hci
          have : p ^ (a + 1) ≤ p ^ i := Nat.pow_le_pow_right hp.pos hia'
          rw [pow_succ] at this
          nlinarith
        · have him2 : m + 2 ≤ i := by omega
          have h1 : p ^ (m + 2) ≤ p ^ i := Nat.pow_le_pow_right hp.pos him2
          have h2' : ∀ k, 4 * p ^ k ≤ p ^ (k + 2) := fun k => by
            have h4 : 4 ≤ p ^ 2 := by nlinarith
            calc 4 * p ^ k ≤ p ^ 2 * p ^ k := Nat.mul_le_mul_right _ h4
              _ = p ^ (k + 2) := by ring
          have h2 := h2' m
          have hmod : n % p ^ i = n := Nat.mod_eq_of_lt (by omega)
          rw [hmod] at hci
          omega
      have hcard := Finset.card_le_card hsub
      have hcard2 : (insert (m + 1) (Icc 1 a)).card ≤ a + 1 := by
        refine (Finset.card_insert_le _ _).trans ?_
        simp
      omega
  · rintro ⟨hLr, hineq⟩ n hLn hcong
    have hrn : r ≤ n := by
      have : n % p ^ a = r := by
        rw [hcong]; exact Nat.mod_eq_of_lt hr
      rw [← this]; exact Nat.mod_le _ _
    set b := a + 1 + Nat.log p (2 * n) with hbdef
    have hbn : Nat.log p n < b := by
      have := Nat.log_mono_right (b := p) (show n ≤ 2 * n by omega)
      omega
    have hbn2 : Nat.log p (2 * n) < b := by omega
    have hbr : Nat.log p r < b := by
      have := Nat.log_mono_right (b := p) hrn
      omega
    have hbr2 : Nat.log p (2 * r) < b := by
      have := Nat.log_mono_right (b := p) (show 2 * r ≤ 2 * n by omega)
      omega
    have hmodeq : ∀ i, i ≤ a → n % p ^ i = r % p ^ i := by
      intro i hi
      have hd : p ^ i ∣ p ^ a := pow_dvd_pow p hi
      exact (Nat.ModEq.of_dvd hd hcong)
    rw [A5E396.vdesc hp hLn hbn, A5E396.vcb hp hbn2]
    rw [A5E396.vdesc hp hLr hbr, A5E396.vcb hp hbr2] at hineq
    have hs1 : {i ∈ Ico 1 b | n % p ^ i < L % p ^ i} ⊆ {i ∈ Ico 1 b | r % p ^ i < L % p ^ i} := by
      intro i hi
      simp only [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      rcases le_or_gt i a with hia | hia
      · rw [← hmodeq i hia]; exact hi.2
      · exfalso
        have hpi : p ^ a < p ^ i := Nat.pow_lt_pow_right hp1 hia
        have hLmod : L % p ^ i = L := Nat.mod_eq_of_lt (by omega)
        have hnmod : r ≤ n % p ^ i := by
          have h1 : (n % p ^ i) % p ^ a = r := by
            rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hia.le)]
            rw [hcong]; exact Nat.mod_eq_of_lt hr
          rw [← h1]; exact Nat.mod_le _ _
        omega
    have hs2 : {i ∈ Ico 1 b | p ^ i ≤ 2 * (r % p ^ i)} ⊆ {i ∈ Ico 1 b | p ^ i ≤ 2 * (n % p ^ i)} := by
      intro i hi
      simp only [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      rcases le_or_gt i a with hia | hia
      · rw [hmodeq i hia]; exact hi.2
      · exfalso
        have hrmod : r % p ^ i = r := Nat.mod_eq_of_lt (lt_of_lt_of_le hr (Nat.pow_le_pow_right hp.pos hia.le))
        have h3 := hi.2
        rw [hrmod] at h3
        have : p ^ (a + 1) ≤ p ^ i := Nat.pow_le_pow_right hp.pos hia
        rw [pow_succ] at this
        nlinarith
    have c1 := Finset.card_le_card hs1
    have c2 := Finset.card_le_card hs2
    omega

