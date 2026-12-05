import OMAStatements.S_oeis_a242171

namespace OMA.R_oeis_a242171_R1

open OMA.S_oeis_a242171

def H1 : Prop := ∀ n : ℕ, 8 ≤ n →
  ∃ p : ℕ, p.Prime ∧ p ∣ bell n ∧ ∀ k : ℕ, k < n → ¬ p ∣ bell k

def H2 : Prop := ∀ n : ℕ, 2 < n →
  ∃ p : ℕ, p.Prime ∧ n-1 ≤ p ∧ p ∣ numDerangements n ∧
    ∀ k : ℕ, 1 < k → k < n → p ≤ k.factorial → p ≤ (n+1)^(n-k-1) →
      ¬ p ∣ numDerangements k

lemma step (p n : ℕ) : (numDerangements (n+1) : ZMod p) =
    ((n : ZMod p)+1)*(numDerangements n : ZMod p) - (-1)^n := by
  simpa using congrArg (Int.castRingHom (ZMod p)) (numDerangements_succ n)

lemma signed_step (p n : ℕ) :
    (-1 : ZMod p)^(n+1)*(numDerangements (n+1) : ZMod p) =
    1-((n : ZMod p)+1)*((-1)^n*(numDerangements n : ZMod p)) := by
  rw [step,pow_succ]
  rcases neg_one_pow_eq_or (ZMod p) n with h|h <;> rw [h] <;> ring

lemma period (p : ℕ) (hp : 0 < p) (n : ℕ) :
    (-1 : ZMod p)^(p+n)*(numDerangements (p+n) : ZMod p) =
    (-1)^n*(numDerangements n : ZMod p) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, pow_zero, numDerangements_zero, Nat.cast_one, mul_one]
    obtain ⟨j,he⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have h := signed_step p j
    have hz : (j : ZMod p)+1 = 0 := by
      rw [← Nat.cast_add_one, show j+1 = p by omega]
      exact ZMod.natCast_self p
    simpa [he,hz] using h
  | succ n ih =>
    rw [← Nat.add_assoc,signed_step,signed_step,ih]
    simp

lemma first_index {n p : ℕ} (hp : p.Prime) (hd : p ∣ numDerangements n)
    (fresh : ∀ k : ℕ, 1 < k → k < n → ¬ p ∣ numDerangements k) : n-1 ≤ p := by
  by_contra! small
  let : Fact p.Prime := ⟨hp⟩
  have h := period p hp.pos (n-p)
  rw [Nat.add_sub_of_le (show p ≤ n by omega)] at h
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd,mul_zero] at h
  have hz := (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  exact fresh (n-p) (by omega) (by have := hp.pos; omega) ((ZMod.natCast_eq_zero_iff _ _).mp hz)

/-- Propagate an integer representative forward from an earlier zero. The
coefficient is at least two, so a subsequent correction of size one cannot
make this representative zero. -/
lemma representative {p k N : ℕ} (hk : 1 < k) (zero : p ∣ numDerangements k)
    (d : ℕ) (hd : k+d+1 ≤ N) :
    ∃ e : ℤ, (e : ZMod p) = numDerangements (k+d+1) ∧ e ≠ 0 ∧
      |e| ≤ ((N:ℤ)+1)^d := by
  induction d with
  | zero =>
    refine ⟨-(-1)^k,?_,neg_ne_zero.mpr (pow_ne_zero _ (by decide)),?_⟩
    · simp [step, (ZMod.natCast_eq_zero_iff _ _).mpr zero]
    · simp
  | succ d ih =>
    obtain ⟨e,he,hne,hbound⟩ := ih (by omega)
    let j := k+d+1
    let c : ℤ := (j:ℤ)+1
    let s : ℤ := (-1)^j
    have hc : 2 ≤ c := by dsimp [c,j]; omega
    have hN : c ≤ (N:ℤ) := by dsimp [c,j]; omega
    have hs : |s| = 1 := by simp [s]
    have habs : 1 ≤ |e| := by have := abs_pos.mpr hne; omega
    change ∃ e : ℤ, (e : ZMod p) = numDerangements (j+1) ∧ _ ∧ _
    refine ⟨c*e-s,?_,?_,?_⟩
    · simpa [c,s,he] using (step p j).symm
    · intro hz
      have eq := congrArg abs (sub_eq_zero.mp hz)
      rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ c),hs] at eq
      nlinarith
    · calc
        |c*e-s| ≤ |c*e|+|s| := abs_sub _ _
        _ = c*|e|+1 := by rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ c),hs]
        _ ≤ (N:ℤ)*((N:ℤ)+1)^d+1 :=
          add_le_add (mul_le_mul hN hbound (abs_nonneg _) (by positivity)) le_rfl
        _ ≤ ((N:ℤ)+1)^(d+1) := by rw [pow_succ]; nlinarith

lemma size_bounds {p k n : ℕ} (hk : 1 < k) (hkn : k < n)
    (hd : p ∣ numDerangements n) (hz : p ∣ numDerangements k) :
    p ≤ k.factorial ∧ p ≤ (n+1)^(n-k-1) := by
  have pos (j : ℕ) : 0 < numDerangements (j+2) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [numDerangements_add_two]
      exact Nat.mul_pos (by omega) (Nat.add_pos_right _ ih)
  have hkpos : 0 < numDerangements k := by
    simpa [Nat.sub_add_cancel (show 2 ≤ k by omega)] using pos (k-2)
  have cardle : numDerangements k ≤ k.factorial := by
    rw [← card_derangements_fin_eq_numDerangements]
    simpa only [Fintype.card_perm, Fintype.card_fin] using Fintype.card_le_of_injective
      (Subtype.val : derangements (Fin k) → Equiv.Perm (Fin k)) Subtype.val_injective
  refine ⟨(Nat.le_of_dvd hkpos hz).trans cardle,?_⟩
  have idx : k+(n-k-1)+1 = n := by omega
  obtain ⟨e,he,hne,hle⟩ := representative hk hz (n-k-1) idx.le
  rw [idx, (ZMod.natCast_eq_zero_iff _ _).mpr hd] at he
  have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd e p).mp he
  have absdvd : (p : ℤ) ∣ |e| := (dvd_abs _ _).mpr dvd
  have lb := Int.le_of_dvd (abs_pos.mpr hne) absdvd
  exact_mod_cast lb.trans hle

lemma derangement_criterion : H2 ↔ ∀ n : ℕ, 2 < n →
    ∃ p : ℕ, p.Prime ∧ p ∣ numDerangements n ∧
      ∀ k : ℕ, 1 < k → k < n → ¬ p ∣ numDerangements k := by
  constructor
  · intro h n hn
    obtain ⟨p,hp,_,hd,test⟩ := h n hn
    refine ⟨p,hp,hd,?_⟩
    intro k hk hkn hz
    obtain ⟨lo,hi⟩ := size_bounds hk hkn hd hz
    exact test k hk hkn lo hi hz
  · intro h n hn
    obtain ⟨p,hp,hd,fresh⟩ := h n hn
    exact ⟨p,hp,first_index hp hd fresh,hd,fun k hk hkn _ _ => fresh k hk hkn⟩

set_option maxRecDepth 4000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242171.main := by
  intro bells derangements
  refine ⟨?_,derangement_criterion.mp derangements⟩
  intro n hn
  by_cases h : 8 ≤ n
  · exact bells n h
  have b0 : bell 0 = 1 := by rw [bell]
  have b1 : bell 1 = 1 := by
    rw [show 1 = 0+1 by decide, bell]
    norm_num [Fin.sum_univ_succ, b0, Nat.choose]
  have b2 : bell 2 = 2 := by
    rw [show 2 = 1+1 by decide, bell]
    norm_num [Fin.sum_univ_succ, b0,b1, Nat.choose]
  have b3 : bell 3 = 5 := by
    rw [show 3 = 2+1 by decide, bell]
    norm_num [Fin.sum_univ_succ, b0,b1,b2, Nat.choose]
  have b4 : bell 4 = 15 := by
    rw [show 4 = 3+1 by decide, bell]
    norm_num [Fin.sum_univ_succ, b0,b1,b2,b3, Nat.choose]
  have b5 : bell 5 = 52 := by
    rw [show 5 = 4+1 by decide, bell]
    norm_num [Fin.sum_univ_succ, b0,b1,b2,b3,b4, Nat.choose]
  have b6 : bell 6 = 203 := by
    rw [show 6 = 5+1 by decide, bell]
    norm_num [Fin.sum_univ_succ, b0,b1,b2,b3,b4,b5, Nat.choose]
  have b7 : bell 7 = 877 := by
    rw [show 7 = 6+1 by decide, bell]
    norm_num [Fin.sum_univ_succ, b0,b1,b2,b3,b4,b5,b6, Nat.choose]
  interval_cases n
  · refine ⟨2,by norm_num,by norm_num [b2],?_⟩
    intro k hk
    interval_cases k <;> norm_num [b0,b1]
  · refine ⟨5,by norm_num,by norm_num [b3],?_⟩
    intro k hk
    interval_cases k <;> norm_num [b0,b1,b2]
  · refine ⟨3,by norm_num,by norm_num [b4],?_⟩
    intro k hk
    interval_cases k <;> norm_num [b0,b1,b2,b3]
  · refine ⟨13,by norm_num,by norm_num [b5],?_⟩
    intro k hk
    interval_cases k <;> norm_num [b0,b1,b2,b3,b4]
  · refine ⟨7,by norm_num,by norm_num [b6],?_⟩
    intro k hk
    interval_cases k <;> norm_num [b0,b1,b2,b3,b4,b5]
  · refine ⟨877,by norm_num,by norm_num [b7],?_⟩
    intro k hk
    interval_cases k <;> norm_num [b0,b1,b2,b3,b4,b5,b6]

end OMA.R_oeis_a242171_R1
