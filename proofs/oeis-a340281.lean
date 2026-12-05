import OMAStatements.S_oeis_a340281
import Mathlib

namespace A340281Proof

open OMA.S_oeis_a340281

lemma bridge (p : ℕ) [NeZero p] (P : ZMod p → Prop) [DecidablePred P] :
    ((Finset.range p).filter (fun m : ℕ => P (m : ZMod p))).card =
      (Finset.univ.filter P).card := by
  apply Finset.card_bij (fun (m : ℕ) _ => (Nat.cast m : ZMod p))
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hm ⊢
    exact hm.2
  · intro a ha b hb h
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    have h2 := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at h2
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨b.val, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨ZMod.val_lt b, ?_⟩
      rw [ZMod.natCast_zmod_val]; exact hb
    · exact ZMod.natCast_zmod_val b

/-- numerator and denominator sets in ZMod p -/
def Nz (p k : ℕ) [NeZero p] : Finset (ZMod p) := Finset.univ.filter (fun m => m ^ k = m)
def Dz (p k : ℕ) [NeZero p] : Finset (ZMod p) := Finset.univ.filter (fun m => -m ^ k = m)

lemma T_eq (p k : ℕ) [NeZero p] : T p k = ((Nz p k).card : ℚ) / ((Dz p k).card : ℚ) := by
  unfold T Nz Dz
  rw [← bridge p (fun m => m ^ k = m), ← bridge p (fun m => -m ^ k = m)]
  congr 3
  · apply Finset.filter_congr
    intro m _
    rw [← ZMod.intCast_eq_intCast_iff]; push_cast; rfl
  · apply Finset.filter_congr
    intro m _
    rw [← ZMod.intCast_eq_intCast_iff]; push_cast; rfl

variable {p : ℕ} [Fact p.Prime]

lemma N_succ (x : ℕ) (m : ZMod p) : m ^ (x + 1) = m ↔ m = 0 ∨ m ^ x = 1 := by
  rcases eq_or_ne m 0 with h | h
  · simp [h]
  · constructor
    · intro e
      right
      have e2 : m ^ x * m = 1 * m := by rw [← pow_succ, e, one_mul]
      exact mul_right_cancel₀ h e2
    · rintro (e | e)
      · exact absurd e h
      · rw [pow_succ, e, one_mul]

lemma D_succ (x : ℕ) (m : ZMod p) : -m ^ (x + 1) = m ↔ m = 0 ∨ m ^ x = -1 := by
  rcases eq_or_ne m 0 with h | h
  · simp [h]
  · constructor
    · intro e
      right
      have e2 : (-m ^ x) * m = 1 * m := by rw [neg_mul, ← pow_succ, e, one_mul]
      have := mul_right_cancel₀ h e2
      rw [← this, neg_neg]
    · rintro (e | e)
      · exact absurd e h
      · rw [pow_succ, e]; ring

lemma lemA (x : ℕ) {m : ZMod p} (hm : m ≠ 0) : m ^ x = 1 ↔ m ^ (Nat.gcd x (p - 1)) = 1 := by
  have h1 : m ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hm
  rw [← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h
    exact Nat.dvd_gcd h (orderOf_dvd_iff_pow_eq_one.mpr h1)
  · intro h
    exact h.trans (Nat.gcd_dvd_left _ _)

lemma lemB (hp : p ≠ 2) {x g : ℕ} {m : ZMod p} (hm : m ≠ 0) (hgx : g ∣ x) (hgp : g ∣ p - 1)
    (hodd : Odd ((p - 1) / g)) : m ^ x ≠ -1 := by
  intro h
  have h1 : m ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hm
  obtain ⟨y, rfl⟩ := hgx
  have e : (m ^ (g * y)) ^ ((p - 1) / g) = 1 := by
    rw [← pow_mul, mul_right_comm, Nat.mul_div_cancel' hgp, pow_mul, h1, one_pow]
  rw [h, hodd.neg_one_pow] at e
  have : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp)
  have : Fact (2 < p) := ⟨this⟩
  exact ZMod.neg_one_ne_one e

lemma exists_c (hp : p ≠ 2) (x : ℕ) (heven : Even ((p - 1) / Nat.gcd x (p - 1))) :
    ∃ c : ZMod p, c ≠ 0 ∧ c ^ x = -1 := by
  have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  set g := Nat.gcd x (p - 1) with hg
  have hgp : g ∣ p - 1 := Nat.gcd_dvd_right _ _
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ hp1
  obtain ⟨h, hh⟩ := heven
  have e1 : p - 1 = g * (h + h) := by rw [← hh, Nat.mul_div_cancel' hgp]
  have hlt : g < p - 1 := by
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · subst h0; simp at e1; omega
    · nlinarith
  obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_gcd (n := x) (k := p - 1) hlt
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare hchar
  have hu0 : u ≠ 0 := by rintro rfl; exact hu (IsSquare.zero)
  have hu1 : u ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hu0
  have hu2 : u ^ (p / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p hu0 with e | e
    · exact absurd ((ZMod.euler_criterion p hu0).mpr e) hu
    · exact e
  have hp2 : p / 2 = g * h := by
    have e9 : g * (h + h) = 2 * (g * h) := by ring
    omega
  refine ⟨u ^ (a * h), pow_ne_zero _ hu0, ?_⟩
  obtain ⟨d, e3⟩ : ∃ d : ℕ, x * a = (p - 1) * d + g := by
    have := Nat.div_add_mod (x * a) (p - 1)
    rw [ha] at this; exact ⟨_, this.symm⟩
  calc (u ^ (a * h)) ^ x = u ^ ((x * a) * h) := by rw [← pow_mul]; ring_nf
    _ = u ^ ((p - 1) * (d * h) + g * h) := by rw [e3]; ring_nf
    _ = -1 := by rw [pow_add, pow_mul, hu1, one_pow, one_mul, ← hp2, hu2]

lemma zero_mem_Dz (x : ℕ) : (0 : ZMod p) ∈ Dz p (x + 1) := by
  simp [Dz]

lemma T_zero : T p 0 = 1 := by
  rw [T_eq]
  have h1 : Nz p 0 = {1} := by
    ext m; simp [Nz, eq_comm]
  have h2 : Dz p 0 = {-1} := by
    ext m; simp [Dz, eq_comm]
  rw [h1, h2]; simp

lemma T_even (hp : p ≠ 2) (x : ℕ) (heven : Even ((p - 1) / Nat.gcd x (p - 1))) :
    T p (x + 1) = 1 := by
  obtain ⟨c, hc0, hc⟩ := exists_c hp x heven
  rw [T_eq]
  have hcard : (Nz p (x + 1)).card = (Dz p (x + 1)).card := by
    apply Finset.card_bij (fun m _ => c * m)
    · intro m hm
      simp only [Nz, Dz, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      rw [mul_pow, pow_succ c, hc, hm]; ring
    · intro a _ b _ h
      exact mul_left_cancel₀ hc0 h
    · intro b hb
      simp only [Nz, Dz, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      refine ⟨c⁻¹ * b, ?_, by rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]⟩
      have hci : (c⁻¹) ^ x = -1 := by
        rw [inv_pow, hc]; norm_num
      have hb' : b ^ (x + 1) = -b := neg_eq_iff_eq_neg.mp hb
      have e5 : (c⁻¹ * b) ^ (x + 1) = c⁻¹ ^ x * c⁻¹ * b ^ (x + 1) := by rw [mul_pow, pow_succ]
      rw [e5, hci, hb']; ring
  have hpos : 0 < (Dz p (x + 1)).card := Finset.card_pos.mpr ⟨0, zero_mem_Dz x⟩
  rw [hcard]
  have : ((Dz p (x + 1)).card : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  exact div_self this

lemma T_odd (hp : p ≠ 2) (x x' : ℕ) (hx : Nat.gcd x' (p - 1) = Nat.gcd x (p - 1))
    (hodd : Odd ((p - 1) / Nat.gcd x (p - 1))) : T p (x' + 1) = T p (x + 1) := by
  rw [T_eq, T_eq]
  have hN : Nz p (x' + 1) = Nz p (x + 1) := by
    ext m
    simp only [Nz, Finset.mem_filter, Finset.mem_univ, true_and, N_succ]
    rcases eq_or_ne m 0 with h | h
    · simp [h]
    · rw [lemA x h, lemA x' h, hx]
  have hD : ∀ y : ℕ, Nat.gcd y (p - 1) = Nat.gcd x (p - 1) → Dz p (y + 1) = {0} := by
    intro y hy
    ext m
    simp only [Dz, Finset.mem_filter, Finset.mem_univ, true_and, D_succ, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact h
      · by_contra hm
        exact lemB hp hm (hy ▸ Nat.gcd_dvd_left y (p - 1)) (Nat.gcd_dvd_right x (p - 1)) hodd h
    · intro h; exact Or.inl h
  rw [hN, hD x rfl, hD x' hx]

lemma T_two (x : ℕ) : T 2 (x + 1) = T 2 1 := by
  have : NeZero 2 := ⟨by norm_num⟩
  have key : ∀ m : ZMod 2, m ^ (x + 1) = m := by
    intro m
    have : m = 0 ∨ m = 1 := by revert m; decide
    rcases this with h | h <;> simp [h]
  rw [T_eq, T_eq]
  have hN : Nz 2 (x + 1) = Nz 2 1 := by
    ext m; simp [Nz, key]
  have hD : Dz 2 (x + 1) = Dz 2 1 := by
    ext m; simp [Dz, key]
  rw [hN, hD]

theorem key (q : ℕ) (hq : q.Prime) (k : ℕ) : ∃ k' : ℕ, k' ≤ (q + 2) / 3 ∧ T q k' = T q k := by
  have : Fact q.Prime := ⟨hq⟩
  have h2 := hq.two_le
  rcases k with _ | x
  · exact ⟨0, Nat.zero_le _, rfl⟩
  rcases eq_or_ne q 2 with rfl | hne
  · exact ⟨1, by norm_num, (T_two x).symm⟩
  have hp1 : 0 < q - 1 := by omega
  have hgp : Nat.gcd x (q - 1) ∣ q - 1 := Nat.gcd_dvd_right _ _
  have hgpos : 0 < Nat.gcd x (q - 1) := Nat.gcd_pos_of_pos_right _ hp1
  rcases Nat.even_or_odd ((q - 1) / Nat.gcd x (q - 1)) with he | ho
  · exact ⟨0, Nat.zero_le _, by rw [T_zero, T_even hne x he]⟩
  · rcases eq_or_ne (Nat.gcd x (q - 1)) (q - 1) with hg | hg
    · refine ⟨0 + 1, by omega, T_odd hne x 0 ?_ ho⟩
      rw [Nat.gcd_zero_left, hg]
    · refine ⟨Nat.gcd x (q - 1) + 1, ?_, T_odd hne x _ ?_ ho⟩
      · have e : Nat.gcd x (q - 1) * ((q - 1) / Nat.gcd x (q - 1)) = q - 1 :=
          Nat.mul_div_cancel' hgp
        have h3 : 3 ≤ (q - 1) / Nat.gcd x (q - 1) := by
          obtain ⟨t, ht⟩ := ho
          rcases Nat.eq_zero_or_pos t with t0 | t0
          · subst t0
            rw [ht] at e; simp at e; exact absurd e hg
          · omega
        have : Nat.gcd x (q - 1) * 3 ≤ q - 1 := by
          calc Nat.gcd x (q - 1) * 3 ≤ Nat.gcd x (q - 1) * ((q - 1) / Nat.gcd x (q - 1)) :=
                Nat.mul_le_mul_left _ h3
            _ = q - 1 := e
        omega
      · exact Nat.gcd_eq_left (Nat.gcd_dvd_right x (q - 1))

theorem sets_eq (q : ℕ) (hq : q.Prime) :
    {t : ℚ | ∃ k : ℕ, T q k = t} = {t : ℚ | ∃ k : ℕ, k ≤ (q + 2) / 3 ∧ T q k = t} ∧
    {t : ℚ | ∃ k : ℕ, k < q ∧ T q k = t} = {t : ℚ | ∃ k : ℕ, k ≤ (q + 2) / 3 ∧ T q k = t} := by
  have h2 := hq.two_le
  constructor
  · ext t
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨k', hk', e⟩ := key q hq k
      exact ⟨k', hk', e⟩
    · rintro ⟨k, _, e⟩; exact ⟨k, e⟩
  · ext t
    constructor
    · rintro ⟨k, _, rfl⟩
      obtain ⟨k', hk', e⟩ := key q hq k
      exact ⟨k', hk', e⟩
    · rintro ⟨k, hk, e⟩; exact ⟨k, by omega, e⟩

end A340281Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a340281.main := by
  intro n p _
  have h1 : {q : ℕ | OMA.S_oeis_a340281.full n q} = {q : ℕ | OMA.S_oeis_a340281.restr n q} := by
    ext q
    simp only [Set.mem_ofPred_eq, OMA.S_oeis_a340281.full, OMA.S_oeis_a340281.restr]
    constructor
    · rintro ⟨hq, h⟩; exact ⟨hq, by rw [← (A340281Proof.sets_eq q hq).1]; exact h⟩
    · rintro ⟨hq, h⟩; exact ⟨hq, by rw [(A340281Proof.sets_eq q hq).1]; exact h⟩
  have h2 : {q : ℕ | OMA.S_oeis_a340281.row n q} = {q : ℕ | OMA.S_oeis_a340281.restr n q} := by
    ext q
    simp only [Set.mem_ofPred_eq, OMA.S_oeis_a340281.row, OMA.S_oeis_a340281.restr]
    constructor
    · rintro ⟨hq, h⟩; exact ⟨hq, by rw [← (A340281Proof.sets_eq q hq).2]; exact h⟩
    · rintro ⟨hq, h⟩; exact ⟨hq, by rw [(A340281Proof.sets_eq q hq).2]; exact h⟩
  rw [h1, h2]
  exact ⟨Iff.rfl, Iff.rfl⟩
