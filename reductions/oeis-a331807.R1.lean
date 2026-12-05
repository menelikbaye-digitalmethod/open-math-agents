import OMAStatements.S_oeis_a331807

/-!
The prime-modulus hypothesis uses the full leading-one row. The composite-modulus
hypothesis uses a wider window with an explicit divisor filter. The small bases
are checked by kernel evaluation.
-/

namespace OMA.R_oeis_a331807_R1

open OMA.S_oeis_a331807

private theorem step_spec {n : ℕ} {L : List ℕ} (h : step n L ≠ 0) :
    (step n L).Prime ∧ n < step n L ∧ step n L ∉ L ∧
      (Nat.digits n (step n L)).reverse = Nat.digits n (step n L) := by
  exact Nat.sInf_mem (Nat.nonempty_of_pos_sInf (Nat.pos_of_ne_zero h))

private theorem step_le_of_candidate {n p : ℕ} {L : List ℕ} (hp : p.Prime) (hnp : n < p)
    (hnew : p ∉ L) (hpal : (Nat.digits n p).reverse = Nat.digits n p) :
    step n L ≤ p :=
  Nat.sInf_le (s := {p : ℕ | p.Prime ∧ n < p ∧ p ∉ L ∧
    (Nat.digits n p).reverse = Nat.digits n p}) ⟨hp, hnp, hnew, hpal⟩

private theorem mem_f_iff {p k : ℕ} : p ∈ f k ↔ ∃ m, 2 ≤ m ∧ m < k + 2 ∧ a m = p := by
  induction k with
  | zero => simp [f]; omega
  | succ k ih =>
    have ha : step (k + 2) (f k) = a (k + 2) := by simp [a]
    rw [f, List.mem_append, List.mem_singleton, ha, ih]
    constructor
    · rintro (⟨m, hm, hmk, rfl⟩ | h)
      · exact ⟨m, hm, by omega, rfl⟩
      · exact ⟨k + 2, by omega, by omega, h.symm⟩
    · rintro ⟨m, hm, hmk, hmp⟩
      by_cases h : m < k + 2
      · exact Or.inl ⟨m, hm, h, hmp⟩
      · have heq : m = k + 2 := by omega
        exact Or.inr (heq ▸ hmp.symm)

private theorem digits_first_row {n b : ℕ} (hn : 2 ≤ n) (hb : b < n) :
    Nat.digits n (n * (n + b) + 1) = [1, b, 1] := by
  have hdigits := Nat.digits_ofDigits n (by omega) [1, b, 1]
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega)
    (by simp)
  convert hdigits using 2
  simp [Nat.ofDigits]
  ring

private theorem first_row_bound {n b : ℕ} (hn : 2 ≤ n) (hb : b < n) :
    n * (n + b) + 1 < 2 * n ^ 2 := by
  have h := Nat.mul_le_mul_left n (show n + b + 1 ≤ 2 * n by omega)
  nlinarith

private theorem first_row_shape {n b p : ℕ} (hn : 2 ≤ n) (hb : b < n)
    (hlower : n ^ 2 ≤ p) (hupper : p ≤ n * (n + b) + 1)
    (hpal : (Nat.digits n p).reverse = Nat.digits n p) :
    ∃ d ≤ b, p = n * (n + d) + 1 := by
  let q := p / n
  have hqn : n ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 (by simpa [pow_two] using hlower)
  have hq2 : q < 2 * n := (Nat.div_lt_iff_lt_mul (by omega)).2 (by
    have h := hupper.trans_lt (first_row_bound hn hb)
    simpa [pow_two, mul_assoc] using h)
  have hlead : q / n = 1 := (Nat.div_eq_iff (by omega)).2
    ⟨by simpa using hqn, by simp only [one_mul]; omega⟩
  have hp0 : p ≠ 0 := ((pow_pos (by omega : 0 < n) 2).trans_le hlower).ne'
  have hdigits : Nat.digits n p = [p % n, q % n, 1] := by
    rw [Nat.digits_eq_cons_digits_div (by omega) hp0]
    change p % n :: Nat.digits n q = _
    rw [Nat.digits_eq_cons_digits_div (by omega) (by omega), hlead,
      Nat.digits_of_lt _ _ (by decide) (by omega)]
  rw [hdigits] at hpal
  have hend : p % n = 1 := by simpa using (congrArg List.head? hpal).symm
  have hqadd : n + q % n = q := by
    simpa [hlead, add_comm] using Nat.mod_add_div q n
  have hrepr : p = n * (n + q % n) + 1 := by
    rw [hqadd, ← hend, add_comm]
    exact (Nat.mod_add_div p n).symm
  refine ⟨q % n, ?_, hrepr⟩
  rw [hrepr] at hupper
  have hmul : n * (n + q % n) ≤ n * (n + b) := by omega
  have hsum := Nat.le_of_mul_le_mul_left hmul (by omega)
  omega

private theorem eq_of_pos_of_lt_double_of_dvd {p q : ℕ} (hq : 0 < q)
    (hsmall : q < 2 * p) (hd : p ∣ q) : q = p := by
  obtain ⟨d, rfl⟩ := hd
  have hdpos : 0 < d := by
    by_contra! h
    simp [show d = 0 by omega] at hq
  have hdlt : d < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  simp [show d = 1 by omega]

/-- The first rows of different bases cannot overlap if either base is prime. -/
private theorem first_rows_disjoint_of_prime {m n e b : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (he : e < m) (hprime : m.Prime ∨ n.Prime) :
    m * (m + e) ≠ n * (n + b) := by
  intro hprod
  rcases hprime with hp | hp
  · have hhigh : n * (n + b) < 2 * m ^ 2 := by
      rw [← hprod]
      have := first_row_bound hm he
      omega
    have hn₂ : n < 2 * m := by
      by_contra! h
      have h₁ := Nat.pow_le_pow_left h 2
      have h₂ := Nat.mul_le_mul_left n (show n ≤ n + b by omega)
      nlinarith only [h₁, h₂, hhigh, sq_nonneg m]
    have hdiv : m ∣ n * (n + b) := hprod ▸ dvd_mul_right m (m + e)
    rcases hp.dvd_mul.mp hdiv with hd | hd
    · have := eq_of_pos_of_lt_double_of_dvd (by omega) hn₂ hd
      omega
    · have hlarge : 2 * m ≤ n + b := by
        by_contra! h
        have := eq_of_pos_of_lt_double_of_dvd (by omega) h hd
        omega
      have h₁ := Nat.mul_le_mul_left n hlarge
      have h₂ := Nat.mul_le_mul_left (2 * m) hmn.le
      nlinarith only [h₁, h₂, hhigh]
  · have hdiv : n ∣ m * (m + e) := hprod.symm ▸ dvd_mul_right n (n + b)
    rcases hp.dvd_mul.mp hdiv with hd | hd
    · have := Nat.le_of_dvd (by omega) hd
      omega
    · have hs : m + e = n := eq_of_pos_of_lt_double_of_dvd (by omega) (by omega) hd
      rw [hs] at hprod
      have hlt := Nat.mul_lt_mul_of_pos_right (show m < n + b by omega) hp.pos
      nlinarith only [hlt, hprod]

private theorem collision_coordinates {T : ℕ → ℕ} (hT : Monotone T)
    {m n e b : ℕ} (hm : 2 ≤ m) (hmn : m < n)
    (he_width : e ^ 2 < 4 * m * T m) (hprod : m * (m + e) = n * (n + b)) :
    ∃ t k : ℕ, 0 < t ∧ t < T n ∧ 0 < k ∧ k + 2 ≤ n ∧
      n * t = k * (k + b + t) ∧ n - k = m ∧ b + 2 * k + t = e := by
  let k := n - m
  have hk : 0 < k := by dsimp [k]; omega
  have hmk : m + k = n := by dsimp [k]; omega
  have hgap : b + 2 * k < e := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left m (show m + e ≤ m + (b + 2 * k) by omega)
    have hpos : 0 < k * (k + b) := Nat.mul_pos hk (by omega)
    rw [← hmk] at hprod
    nlinarith only [hmul, hprod, hpos]
  let t := e - (b + 2 * k)
  have ht : 0 < t := by dsimp [t]; omega
  have heq : b + 2 * k + t = e := by dsimp [t]; omega
  have heq_prod : n * t = k * (k + b + t) := by
    rw [← hmk, ← heq] at hprod
    rw [← hmk]
    nlinarith only [hprod]
  have hsum : 2 * m + e = 2 * n + b + t := by omega
  have hsq := congrArg (fun x : ℕ => x ^ 2) hsum
  have hsq_expand : e ^ 2 = b ^ 2 + t * (4 * n + 2 * b + t) := by
    nlinarith only [hprod, hsq]
  have hwidth : e ^ 2 < 4 * n * T n :=
    he_width.trans_le (Nat.mul_le_mul (by omega) (hT hmn.le))
  have htt : t < T n := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left (4 * n) h
    have hs := Nat.mul_le_mul_left t (show 4 * n ≤ 4 * n + 2 * b + t by omega)
    nlinarith only [hsq_expand, hmul, hs, hwidth, sq_nonneg b]
  have hnm : n - k = m := by omega
  exact ⟨t, k, ht, htt, hk, by omega, heq_prod, hnm, heq⟩

private theorem target_of_supply (W : ℕ → ℕ → Prop)
    (digit : ∀ {n b}, W n b → b < n)
    (down : ∀ {n b d}, W n b → d ≤ b → W n d)
    (supply : ∀ n, 2 ≤ n → ∃ b, W n b ∧ (n * (n + b) + 1).Prime ∧
      ∀ m e, 2 ≤ m → m < n → W m e → m * (m + e) ≠ n * (n + b)) :
    type_of% @OMA.S_oeis_a331807.main := by
  have bound : ∀ n, 2 ≤ n → ∃ b, W n b ∧ a n ≤ n * (n + b) + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      obtain ⟨b, hb, hp, hsafe⟩ := supply n hn
      let p := n * (n + b) + 1
      have hsq : n ^ 2 ≤ p := by dsimp [p]; nlinarith
      have hnp : n < p := by dsimp [p]; nlinarith
      have hnew : p ∉ f (n - 2) := by
        intro hused
        obtain ⟨m, hm, hmn, hmp⟩ := mem_f_iff.mp hused
        have hmn' : m < n := by omega
        obtain ⟨e, he, hup⟩ := ih m hmn' hm
        have hspec : (a m).Prime ∧ m < a m ∧ a m ∉ f (m - 2) ∧
            (Nat.digits m (a m)).reverse = Nat.digits m (a m) :=
          step_spec (by change a m ≠ 0; omega)
        rw [hmp] at hspec hup
        obtain ⟨d, hde, hshape⟩ := first_row_shape hm (digit he)
          ((Nat.pow_le_pow_left hmn'.le 2).trans hsq) hup hspec.2.2.2
        apply hsafe m d hm hmn' (down he hde)
        dsimp [p] at hshape
        omega
      have hpal : (Nat.digits n p).reverse = Nat.digits n p := by
        dsimp [p]
        rw [digits_first_row hn (digit hb)]
        rfl
      exact ⟨b, hb, step_le_of_candidate hp hnp hnew hpal⟩
  intro n hn
  obtain ⟨b, hb, hbound⟩ := bound n hn
  rw [Nat.digits_length_le_iff (by omega)]
  have hmul := Nat.mul_le_mul_right (n ^ 2) hn
  exact hbound.trans_lt
    ((first_row_bound hn (digit hb)).trans_le (by simpa [pow_succ, mul_assoc] using hmul))

private theorem small_supply (n : Fin 24) (hn : 2 ≤ (n : ℕ)) :
    ∃ b < (n : ℕ), ((n : ℕ).Prime ∨ b ^ 2 < 4 * (n : ℕ) * 3) ∧
      ((n : ℕ) * ((n : ℕ) + b) + 1).Prime ∧
      ∀ m e : ℕ, 2 ≤ m → m < (n : ℕ) → e < m →
        (m.Prime ∨ e ^ 2 < 4 * m * 3) →
        m * (m + e) ≠ (n : ℕ) * ((n : ℕ) + b) := by
  have checked : ∀ q : Fin 24, 2 ≤ (q : ℕ) →
      ∃ b : Fin (q : ℕ), ((q : ℕ).Prime ∨ (b : ℕ) ^ 2 < 4 * (q : ℕ) * 3) ∧
        ((q : ℕ) * ((q : ℕ) + (b : ℕ)) + 1).Prime ∧
        ∀ m : Fin (q : ℕ), ∀ e : Fin (m : ℕ), 2 ≤ (m : ℕ) →
          ((m : ℕ).Prime ∨ (e : ℕ) ^ 2 < 4 * (m : ℕ) * 3) →
          (m : ℕ) * ((m : ℕ) + (e : ℕ)) ≠ (q : ℕ) * ((q : ℕ) + (b : ℕ)) := by
    decide +kernel
  obtain ⟨b, hw, hp, hc⟩ := checked n hn
  exact ⟨b, b.isLt, hw, hp, fun m e hm hmn he hw' => hc ⟨m, hmn⟩ ⟨e, he⟩ hm hw'⟩

def H1 : Prop :=
  ∀ n : ℕ, 24 ≤ n → n.Prime →
    ∃ b < n, (n * (n + b) + 1).Prime

def H2 : Prop :=
  let T := fun m : ℕ => max 3 (Nat.sqrt m / 7)
  ∀ n : ℕ, 24 ≤ n → ¬n.Prime →
    ∃ b < n, b ^ 2 < 4 * n * T n ∧ (n * (n + b) + 1).Prime ∧
      ∀ t k : ℕ, 0 < t → t < T n → 0 < k → k + 2 ≤ n →
        n * t = k * (k + b + t) → ¬(n - k).Prime →
        b + 2 * k + t < n - k →
        4 * (n - k) * T (n - k) ≤ (b + 2 * k + t) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a331807.main := by
  intro hprime hcomposite
  let T := fun m : ℕ => max 3 (Nat.sqrt m / 7)
  have hT : Monotone T := fun _ _ h =>
    max_le_max le_rfl (Nat.div_le_div_right (Nat.sqrt_le_sqrt h))
  have hsmall (m : ℕ) (hm : m < 24) : T m = 3 := by
    have hroot : Nat.sqrt m ≤ 4 := by
      have := Nat.sqrt_le_sqrt (show m ≤ 23 by omega)
      norm_num at this
      exact this
    have hdiv : Nat.sqrt m / 7 = 0 := Nat.div_eq_of_lt (by omega)
    simp [T, hdiv]
  let W := fun m e : ℕ => e < m ∧ (m.Prime ∨ e ^ 2 < 4 * m * T m)
  apply target_of_supply W (fun h => h.1)
    (fun h hd => ⟨hd.trans_lt h.1, h.2.imp_right ((Nat.pow_le_pow_left hd 2).trans_lt)⟩)
  intro n hn
  by_cases hbig : 24 ≤ n
  · by_cases hp : n.Prime
    · obtain ⟨b, hb, hpb⟩ := hprime n hbig hp
      exact ⟨b, ⟨hb, Or.inl hp⟩, hpb, fun m e hm hmn he =>
        first_rows_disjoint_of_prime hm hmn he.1 (Or.inr hp)⟩
    · obtain ⟨b, hb, hw, hpb, hf⟩ := hcomposite n hbig hp
      refine ⟨b, ⟨hb, Or.inr hw⟩, hpb, ?_⟩
      intro m e hm hmn he hprod
      have hmc : ¬m.Prime := fun h => first_rows_disjoint_of_prime hm hmn he.1 (Or.inl h) hprod
      have hew := he.2.resolve_left hmc
      obtain ⟨t, k, ht, htt, hk, hkn, hkp, hm_eq, he_eq⟩ :=
        collision_coordinates hT hm hmn hew hprod
      exact (not_lt_of_ge (hf t k ht htt hk hkn hkp (hm_eq.symm ▸ hmc) (by simpa [hm_eq, he_eq] using he.1)))
        (by simpa [hm_eq, he_eq] using hew)
  · obtain ⟨b, hb, hw, hp, hc⟩ := small_supply ⟨n, by omega⟩ hn
    refine ⟨b, ⟨hb, by simpa [hsmall n (by omega)] using hw⟩, hp, ?_⟩
    intro m e hm hmn he
    exact hc m e hm hmn he.1 (by simpa [hsmall m (by omega)] using he.2)

end OMA.R_oeis_a331807_R1
