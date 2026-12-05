import OMAStatements.S_mo_203696

/-!
# Short powers and exceptional moduli for restricted-digit multiples

Write `B = p^k`. When `B` is congruent to 1 or 2 modulo `q`, we encode
an ordinary base-`p` digit as a sum of zero-one digits in successive
blocks of length `k`. This represents `q` by a positive restricted-digit
multiple below `B^(p-1)` whenever `q` divides `B-1` or `B-2`.

For the other moduli, a power saving in the number of exceptions suffices.
For each coprime input `m`, the distinct moduli `m * (p*j+1)` supply more
candidates than there are exceptions at a suitable polynomial scale.
At base 3, two blocks representing more than half the residues give a
multiple with a prescribed leading one.

Roland Bacher posed the polynomial-bound question. The desk note by
sarrazola records the removal of the power of the base and the repunit
example. [Original question](https://mathoverflow.net/questions/203696)

The ternary hypothesis is motivated by Eberhard and Varjú's Theorem
1.1(ii). For unbiased zero-one digits the entropy is `log 2`, and its
strict entropy condition holds for base 3. Their composite-modulus
conclusion gives an exceptional proportion tending to zero. The
hypothesis below asks for a power saving for the weaker support test.
[Eberhard and Varjú](https://arxiv.org/abs/2003.08117)
-/

namespace OMA.R_mo_203696_R1

open OMA.S_mo_203696

private theorem digits_one {p : ℕ} (hp : 1 < p) : ZeroOneDigits p 1 := by
  intro d hd
  have : d = 1 := by simpa [Nat.digits_of_lt p 1 one_ne_zero hp] using hd
  exact this.le

private theorem join_words {p k u v : ℕ} (hp : 1 < p) (hu : u < p ^ k)
    (du : ZeroOneDigits p u) (dv : ZeroOneDigits p v) :
    ZeroOneDigits p (u + p ^ k * v) := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simpa using du
  have hlen := (Nat.digits_length_le_iff hp u).2 hu
  have heq := Nat.digits_append_zeroes_append_digits
    (n := u) (m := v) (k := k - (p.digits u).length) hp hv
  rw [Nat.add_sub_of_le hlen] at heq
  intro x hx
  rw [← heq] at hx
  simp only [List.mem_append, List.mem_replicate] at hx
  rcases hx with ((hx | ⟨_, rfl⟩) | hx)
  · exact du x hx
  · decide
  · exact dv x hx

private theorem word_of_list {p : ℕ} (hp : 1 < p) (L : List ℕ) (h : ∀ x ∈ L, x ≤ 1) :
    ZeroOneDigits p (Nat.ofDigits p L) := by
  induction L with
  | nil => simp [ZeroOneDigits, Nat.ofDigits]
  | cons x xs ih =>
    have hx := h x (by simp)
    have hdx : ZeroOneDigits p x := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with rfl | rfl
      · simp [ZeroOneDigits]
      · exact digits_one hp
    simpa [Nat.ofDigits_cons] using
      join_words (k := 1) hp (by simpa using (show x < p by omega)) hdx
        (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- Peel one zero-one layer off each coefficient, with positional weight 1 or 2 for the rest. -/
private theorem split_columns {p c t : ℕ} (hc : c = 1 ∨ c = 2) (L : List ℕ)
    (hl : ∀ x ∈ L, x ≤ t + 1) :
    ∃ U V : List ℕ, U.length = L.length ∧ V.length = L.length ∧
      (∀ x ∈ U, x ≤ 1) ∧ (∀ x ∈ V, x ≤ t) ∧
      Nat.ofDigits p L = Nat.ofDigits p U + c * Nat.ofDigits p V := by
  induction L with
  | nil => exact ⟨[], [], by simp [Nat.ofDigits]⟩
  | cons x xs ih =>
    obtain ⟨U, V, hU, hV, du, dv, hval⟩ := ih fun z hz => hl z (List.mem_cons_of_mem _ hz)
    have hx := hl x (by simp)
    have hd : ∃ i j : ℕ, i ≤ 1 ∧ j ≤ t ∧ x = i + c * j := by
      rcases hc with rfl | rfl
      · exact ⟨min 1 x, x - 1, by omega, by omega, by simp; omega⟩
      · exact ⟨x % 2, x / 2, by omega, by omega, by omega⟩
    obtain ⟨i, j, hi, hj, hxij⟩ := hd
    refine ⟨i :: U, j :: V, by simp [hU], by simp [hV], ?_, ?_, ?_⟩
    · simpa using And.intro hi du
    · simpa using And.intro hj dv
    · simp only [Nat.ofDigits_cons, hval, hxij]
      ring

/-- A short power congruent to 1 or 2 supplies disjoint blocks for every ordinary digit. -/
private theorem encode_columns {p q k c : ℕ} (hp : 1 < p) (hc : c = 1 ∨ c = 2)
    (hcb : c ≤ p ^ k) (hmod : p ^ k ≡ c [MOD q]) (t : ℕ) (L : List ℕ)
    (hlen : L.length ≤ k) (hd : ∀ x ∈ L, x ≤ t + 1) :
    ∃ w : ℕ, Nat.ofDigits p L ≤ w ∧ w < (p ^ k) ^ (t + 1) ∧
      ZeroOneDigits p w ∧ w ≡ Nat.ofDigits p L [MOD q] := by
  have bit_bound (U : List ℕ) (hU : U.length ≤ k) (du : ∀ x ∈ U, x ≤ 1) :
      Nat.ofDigits p U < p ^ k :=
    (Nat.ofDigits_lt_base_pow_length hp fun x hx => lt_of_le_of_lt (du x hx) hp).trans_le
      (Nat.pow_le_pow_right (by omega) hU)
  induction t generalizing L with
  | zero =>
    exact ⟨Nat.ofDigits p L, le_rfl, by simpa using bit_bound L hlen hd,
      word_of_list hp L hd, Nat.ModEq.refl _⟩
  | succ t ih =>
    obtain ⟨U, V, hU, hV, du, dv, hval⟩ := split_columns (p := p) hc L hd
    have hu := bit_bound U (hU.trans_le hlen) du
    obtain ⟨v, hv, hvlt, hdv, hvmod⟩ := ih V (hV.trans_le hlen) dv
    refine ⟨Nat.ofDigits p U + p ^ k * v, ?_, ?_, ?_, ?_⟩
    · rw [hval]
      exact Nat.add_le_add_left (Nat.mul_le_mul hcb hv) _
    · calc
        Nat.ofDigits p U + p ^ k * v < p ^ k + p ^ k * v := by omega
        _ = p ^ k * (v + 1) := by ring
        _ ≤ p ^ k * (p ^ k) ^ (t + 1) := Nat.mul_le_mul_left _ hvlt
        _ = _ := (pow_succ' _ _).symm
    · exact join_words hp hu (word_of_list hp U du) hdv
    · rw [hval]
      exact (Nat.ModEq.refl _).add (hmod.mul hvmod)

/-- If `q` divides `p^k - 1` or `p^k - 2`, a positive multiple fits into `p - 1` blocks. -/
theorem short_power_multiple {p q k : ℕ} (hp : 3 ≤ p) (hq : 0 < q) (hk : 0 < k)
    (h : q ∣ p ^ k - 1 ∨ q ∣ p ^ k - 2) :
    ∃ w : ℕ, 0 < w ∧ w < (p ^ k) ^ (p - 1) ∧ ZeroOneDigits p w ∧ q ∣ w := by
  obtain ⟨c, hc, hdvd⟩ : ∃ c : ℕ, (c = 1 ∨ c = 2) ∧ q ∣ p ^ k - c := by
    rcases h with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨2, Or.inr rfl, h⟩
  have hp' : 1 < p := by omega
  have hpB : p ≤ p ^ k := by simpa using (Nat.pow_le_pow_right (by omega : 0 < p) hk)
  have hcb : c < p ^ k := by omega
  have hqB : q < p ^ k := (Nat.le_of_dvd (by omega) hdvd).trans_lt (by omega)
  have hm : p ^ k ≡ c [MOD q] := ((Nat.modEq_iff_dvd' hcb.le).2 hdvd).symm
  obtain ⟨w, hw, hWlt, hwd, hWmod⟩ := encode_columns hp' hc hcb.le hm (p - 2) (p.digits q)
    ((Nat.digits_length_le_iff hp' q).2 hqB)
    (fun x hx => by have := Nat.digits_lt_base hp' hx; omega)
  rw [Nat.ofDigits_digits] at hw hWmod
  refine ⟨w, hq.trans_le hw, ?_, hwd, Nat.modEq_zero_iff_dvd.1 ?_⟩
  · simpa only [show p - 2 + 1 = p - 1 by omega] using hWlt
  · exact hWmod.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl)

private theorem short_power_at_scale {p q T a : ℕ} (hp : 3 ≤ p) (hq : 0 < q)
    (h : ∃ k : ℕ, 0 < k ∧ p ^ k ≤ T ^ a ∧ (q ∣ p ^ k - 1 ∨ q ∣ p ^ k - 2)) :
    ∃ w : ℕ, 0 < w ∧ w ≤ T ^ (a * (p - 1)) ∧ ZeroOneDigits p w ∧ q ∣ w := by
  obtain ⟨k, hk, hT, hdiv⟩ := h
  obtain ⟨w, hw, hlt, hd, hqW⟩ := short_power_multiple hp hq hk hdiv
  refine ⟨w, hw, hlt.le.trans ?_, hd, hqW⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left hT _

/-- Two disjoint blocks from a majority set can cancel a prescribed leading one. -/
private theorem majority_multiple {p q k : ℕ} (hp : 1 < p) (hq : 0 < q) (hc : p.Coprime q)
    (A : Finset (ZMod q)) (hA : q < 2 * A.card)
    (hw : ∀ z ∈ A, ∃ u : ℕ, u < p ^ k ∧ ZeroOneDigits p u ∧ (u : ZMod q) = z) :
    ∃ M : ℕ, 0 < M ∧ M ≤ 2 * (p ^ k) ^ 2 ∧ ZeroOneDigits p M ∧ q ∣ M := by
  classical
  let _ : NeZero q := ⟨hq.ne'⟩
  let b := p ^ k
  have hb : 0 < b := pow_pos (by omega : 0 < p) _
  have hu : IsUnit (b : ZMod q) := (ZMod.isUnit_iff_coprime b q).2 (hc.pow_left k)
  let f (z : ZMod q) := -((b : ZMod q) * (z + b))
  have hf : Function.Injective f := by
    intro x y h
    exact add_right_cancel (hu.mul_right_injective (neg_injective h))
  have hsize : (Finset.univ : Finset (ZMod q)).card < A.card + (A.image f).card := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, ZMod.card]
    omega
  obtain ⟨x, hx⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (Finset.subset_univ A) (Finset.subset_univ (A.image f)) hsize
  obtain ⟨hxA, hxF⟩ := Finset.mem_inter.mp hx
  obtain ⟨y, hyA, hyx⟩ := Finset.mem_image.mp hxF
  obtain ⟨u, hult, hdu, hux⟩ := hw x hxA
  obtain ⟨v, hvlt, hdv, hvy⟩ := hw y hyA
  change u < b at hult
  change v < b at hvlt
  refine ⟨u + b * (v + b), by positivity, ?_, ?_, ?_⟩
  · change u + b * (v + b) ≤ 2 * b ^ 2
    nlinarith [Nat.mul_le_mul_left b (show v + 1 ≤ b by omega)]
  · have hhigh : ZeroOneDigits p (v + p ^ k * 1) :=
      join_words hp hvlt hdv (digits_one hp)
    exact join_words hp hult hdu (by simpa [b] using hhigh)
  · apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    rw [hux, hvy, ← hyx]
    exact neg_add_cancel _

/-- A coprime multiple outside the exceptional set, at a scale polynomial in the input. -/
private theorem escape {p m T d : ℕ} (hp : 0 < p) (hm : 0 < m) (hc : p.Coprime m)
    (hT : (p + 1) * m ≤ T) (E : Finset ℕ) (hE : E.card ≤ T ^ d) :
    ∃ q : ℕ, 0 < q ∧ q ≤ T ^ (d + 1) ∧ p.Coprime q ∧ q ∉ E ∧ m ∣ q := by
  classical
  let f (j : ℕ) := m * (p * j + 1)
  have hf : Function.Injective f := by
    intro i j h
    have h' : p * i + 1 = p * j + 1 := Nat.eq_of_mul_eq_mul_left hm h
    exact Nat.eq_of_mul_eq_mul_left hp (by omega)
  let J := Finset.range (T ^ d + 1)
  have hn : ¬ J.image f ⊆ E := by
    intro h
    have hcard := Finset.card_le_card h
    rw [Finset.card_image_of_injective _ hf, Finset.card_range] at hcard
    omega
  obtain ⟨q, hq, hqE⟩ := Finset.not_subset.mp hn
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
  have hj' : j ≤ T ^ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have ht : 0 < T := by nlinarith
  have hpow : 1 ≤ T ^ d := Nat.one_le_pow _ _ ht
  refine ⟨f j, Nat.mul_pos hm (by omega), ?_, ?_, hqE, dvd_mul_right _ _⟩
  · calc
      f j ≤ m * (p * T ^ d + T ^ d) := by
        exact Nat.mul_le_mul_left m (Nat.add_le_add (Nat.mul_le_mul_left p hj') hpow)
      _ = T ^ d * ((p + 1) * m) := by ring
      _ ≤ T ^ (d + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hT
  · exact hc.mul_right ((Nat.coprime_mul_left_add_right p 1 j).2 (Nat.coprime_one_right p))

private theorem uniform_of_exception_bound {p a d T₀ : ℕ} (hp : p.Prime)
    (h : ∀ T ≥ T₀, ∃ E : Finset ℕ, E.card ≤ T ^ d ∧
      ∀ q, 0 < q → q ≤ T ^ (d + 1) → p.Coprime q → q ∉ E →
        ∃ M : ℕ, 0 < M ∧ M ≤ T ^ a ∧ ZeroOneDigits p M ∧ q ∣ M) :
    ∃ α : ℕ, ∀ n : ℕ, 0 < n →
      ∃ M : ℕ, 0 < M ∧ n ∣ M ∧ M ≤ n ^ α ∧ ZeroOneDigits p M := by
  let s := p + T₀ + 1
  refine ⟨(s + 1) * a + 1, ?_⟩
  intro n hn
  rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | hn₂
  · exact ⟨1, one_pos, dvd_rfl, by simp, digits_one hp.one_lt⟩
  let m := ordCompl[p] n
  have hm : 0 < m := Nat.ordCompl_pos p hn.ne'
  have hmn : m ≤ n := Nat.ordCompl_le n p
  let T := n ^ (s + 1)
  have hs : s ≤ n ^ s := (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by omega) s)
  have hT : (p + 1) * m ≤ T := by
    calc
      (p + 1) * m ≤ n ^ s * n := Nat.mul_le_mul (le_trans (by dsimp [s]; omega) hs) hmn
      _ = T := (pow_succ n s).symm
  have hT₀ : T₀ ≤ T := calc
    T₀ ≤ s := by dsimp [s]; omega
    _ ≤ n ^ s := hs
    _ ≤ T := Nat.pow_le_pow_right hn (by omega)
  obtain ⟨E, hcard, hgood⟩ := h T hT₀
  obtain ⟨q, hq, hqT, hcop, hout, hmq⟩ :=
    escape hp.pos hm (Nat.coprime_ordCompl hp hn.ne') hT E hcard
  obtain ⟨w, hw, hwT, hdig, hqw⟩ := hgood q hq hqT hcop hout
  refine ⟨ordProj[p] n * w, Nat.mul_pos (Nat.ordProj_pos n p) hw, ?_, ?_, ?_⟩
  · have hdiv := Nat.mul_dvd_mul_left (ordProj[p] n) (hmq.trans hqw)
    simpa only [m, Nat.ordProj_mul_ordCompl_eq_self] using hdiv
  · calc
      ordProj[p] n * w ≤ n * T ^ a := Nat.mul_le_mul (Nat.ordProj_le p hn.ne') hwT
      _ = n ^ ((s + 1) * a + 1) := by rw [pow_succ, pow_mul]; exact Nat.mul_comm _ _
  · intro x hx
    rw [Nat.digits_base_pow_mul hp.one_lt hw] at hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hx
      decide
    · exact hdig x hx

/-- A power-saving exceptional set for majority coverage by ternary digit words. -/
def H1 : Prop :=
  ∃ a d T₀ : ℕ, ∀ T ≥ T₀, ∃ E : Finset ℕ, E.card ≤ T ^ d ∧
    ∀ q, 0 < q → q ≤ T ^ (d + 1) → Nat.Coprime 3 q → q ∉ E →
      (∃ k : ℕ, 0 < k ∧ 3 ^ k ≤ T ^ a ∧ (q ∣ 3 ^ k - 1 ∨ q ∣ 3 ^ k - 2)) ∨
      (∃ (k : ℕ) (A : Finset (ZMod q)), 3 ^ k ≤ T ^ a ∧ q < 2 * A.card ∧
        ∀ z ∈ A, ∃ u : ℕ, u < 3 ^ k ∧ ZeroOneDigits 3 u ∧ (u : ZMod q) = z)

/-- A power-saving exceptional set for divisors of short words in the sparser prime bases. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∃ a d T₀ : ℕ, ∀ T ≥ T₀,
    ∃ E : Finset ℕ, E.card ≤ T ^ d ∧
      ∀ q, 0 < q → q ≤ T ^ (d + 1) → p.Coprime q → q ∉ E →
        (∃ k : ℕ, 0 < k ∧ p ^ k ≤ T ^ a ∧ (q ∣ p ^ k - 1 ∨ q ∣ p ^ k - 2)) ∨
        (∃ M : ℕ, 0 < M ∧ M ≤ T ^ a ∧ ZeroOneDigits p M ∧ q ∣ M)

theorem main : H1 → H2 → type_of% @OMA.S_mo_203696.main := by
  intro h₁ h₂ p hp
  rcases eq_or_lt_of_le hp.two_le with rfl | hp₂
  · refine ⟨1, fun n hn => ⟨n, hn, dvd_rfl, by simp, ?_⟩⟩
    intro x hx
    have := Nat.digits_lt_base (by decide : 1 < 2) hx
    omega
  by_cases h₃ : p = 3
  · subst p
    obtain ⟨a, d, T₀, h⟩ := h₁
    apply uniform_of_exception_bound (a := a * 2 + 1) (d := d) (T₀ := max T₀ 2) hp
    intro T hT
    obtain ⟨E, hE, hgood⟩ := h T ((le_max_left _ _).trans hT)
    refine ⟨E, hE, fun q hq hqT hc hout => ?_⟩
    rcases hgood q hq hqT hc hout with hshort | ⟨k, A, hk, hA, hw⟩
    · obtain ⟨w, hw, hle, hd, hqW⟩ := short_power_at_scale (by decide) hq hshort
      refine ⟨w, hw, hle.trans ?_, hd, hqW⟩
      exact Nat.pow_le_pow_right (by omega) (by norm_num)
    obtain ⟨w, hwpos, hwle, hdig, hdvd⟩ := majority_multiple hp.one_lt hq hc A hA hw
    refine ⟨w, hwpos, hwle.trans ?_, hdig, hdvd⟩
    rw [pow_succ T (a * 2), pow_mul T a 2, mul_comm 2]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hk 2) ((le_max_right _ _).trans hT)
  · have h₄ : p ≠ 4 := by intro h; subst p; norm_num at hp
    have hp₅ : 5 ≤ p := by omega
    obtain ⟨a, d, T₀, h⟩ := h₂ p hp hp₅
    apply uniform_of_exception_bound (a := a * (p - 1)) (d := d) (T₀ := max T₀ 1) hp
    intro T hT
    obtain ⟨E, hE, hgood⟩ := h T ((le_max_left _ _).trans hT)
    refine ⟨E, hE, fun q hq hqT hc hout => ?_⟩
    rcases hgood q hq hqT hc hout with hshort | ⟨w, hw, hle, hd, hqW⟩
    · exact short_power_at_scale (by omega) hq hshort
    · refine ⟨w, hw, hle.trans ?_, hd, hqW⟩
      apply Nat.pow_le_pow_right (by omega)
      exact Nat.le_mul_of_pos_right a (by omega)

end OMA.R_mo_203696_R1
