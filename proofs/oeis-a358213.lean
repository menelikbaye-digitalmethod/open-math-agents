import OMAStatements.S_oeis_a358213

-- Problem: oeis-a358213
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a358213.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A358213

noncomputable def p (i : ℕ) : ℕ := Nat.nth Nat.Prime i

noncomputable def P (k : ℕ) : ℕ := OMA.S_oeis_a358213.primorial k

noncomputable def M : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => M k n + (if p k ∣ n then 0 else (p k - 1) * P k)

noncomputable def b (k : ℕ) : ℕ := sInf {n : ℕ | M k n < n}

theorem p_prime (i : ℕ) : Nat.Prime (p i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

theorem p_two_le (i : ℕ) : 2 ≤ p i := (p_prime i).two_le

theorem p_strict : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem p_zero : p 0 = 2 := Nat.nth_prime_zero_eq_two

theorem P_zero : P 0 = 1 := by simp [P, OMA.S_oeis_a358213.primorial]

theorem P_succ (k : ℕ) : P (k+1) = P k * p k := by
  simp [P, p, OMA.S_oeis_a358213.primorial, Finset.prod_range_succ]

theorem P_pos (k : ℕ) : 0 < P k := by
  induction k with
  | zero => simp [P_zero]
  | succ k ih => rw [P_succ]; exact Nat.mul_pos ih (p_prime k).pos

theorem P_strict : StrictMono P := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [P_succ]
  simpa using Nat.mul_lt_mul_of_pos_left (p_prime k).one_lt (P_pos k)

theorem P_dvd {i k : ℕ} (h : i ≤ k) : P i ∣ P k := by
  induction k, h using Nat.le_induction with
  | base => exact dvd_rfl
  | succ k _ ih => exact (P_succ k).symm ▸ dvd_mul_of_dvd_left ih _

theorem p_dvd_P {i k : ℕ} (h : i < k) : p i ∣ P k := by
  apply dvd_trans _ (P_dvd (i := i + 1) h)
  rw [P_succ]
  exact dvd_mul_left _ _

theorem M_lt (k n : ℕ) : M k n < P k := by
  induction k with
  | zero => simp [M, P_zero]
  | succ k ih =>
    have hp := p_two_le k
    have hmul : (p k - 1) * P k + P k = P k * p k := by
      have h := Nat.sub_add_cancel (show 1 ≤ p k by omega)
      calc
        _ = (p k - 1 + 1) * P k := by ring
        _ = _ := by rw [h, Nat.mul_comm]
    rw [P_succ, M]
    split <;> omega

theorem M_mono (n : ℕ) : Monotone (fun k => M k n) := by
  apply monotone_nat_of_le_succ
  intro k
  exact Nat.le_add_right _ _

theorem M_congr {k m n : ℕ} (h : ∀ i < k, p i ∣ m ↔ p i ∣ n) : M k m = M k n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [M, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem M_mod (k n : ℕ) : M k (n % P k) = M k n :=
  M_congr (fun _ hi => Nat.dvd_mod_iff (p_dvd_P hi))

theorem M_trunc {i k n : ℕ} (hik : i ≤ k)
    (h : ∀ j, i ≤ j → j < k → p j ∣ n) : M k n = M i n := by
  induction k, hik using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [M, if_pos (h k hk (by omega)), Nat.add_zero]
    exact ih (fun j hj hjk => h j hj (by omega))

theorem b_spec (k : ℕ) : M k (b k) < b k :=
  Nat.sInf_mem (s := {n : ℕ | M k n < n}) ⟨P k, M_lt k _⟩

theorem b_min {k n : ℕ} (h : M k n < n) : b k ≤ n :=
  Nat.sInf_le (s := {n : ℕ | M k n < n}) h

theorem b_pos (k : ℕ) : 0 < b k := Nat.zero_lt_of_lt (b_spec k)

theorem b_le_P (k : ℕ) : b k ≤ P k := b_min (M_lt k _)

theorem p_not_dvd_b (k : ℕ) : ¬ p k ∣ b k := by
  classical
  rintro ⟨u, hu⟩
  have hu0 : 0 < u := by
    by_contra! he
    have h := b_pos k
    simp [show u = 0 by omega] at hu
    omega
  have hul : u < b k := by
    rw [hu]
    simpa using Nat.mul_lt_mul_of_pos_right (p_prime k).one_lt hu0
  have keep {i : ℕ} (hi : i < k) (hd : p i ∣ b k) : p i ∣ u := by
    rw [hu] at hd
    apply ((p_prime i).dvd_mul.mp hd).resolve_left
    exact fun he => (p_strict hi).ne ((Nat.prime_dvd_prime_iff_eq (p_prime i) (p_prime k)).mp he)
  let S := (Finset.range k).filter (fun i => ¬ p i ∣ b k)
  by_cases hs : S.Nonempty
  · let t := S.max' hs
    have ht : t ∈ S := Finset.max'_mem S hs
    have htk : t < k := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    have hno : ¬ p t ∣ b k := (Finset.mem_filter.mp ht).2
    have hafter (j : ℕ) (hj : t < j) (hjk : j < k) : p j ∣ u := by
      apply keep hjk
      by_contra hn
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjk, hn⟩
      exact (not_le_of_gt hj) (Finset.le_max' S j hjS)
    let d := ((p k - 1) / p t) * p t
    have hpt := p_two_le t
    have hpq := p_strict htk
    have hp0 := (p_prime t).pos
    have hd1 : d ≤ p k - 1 := Nat.div_mul_le_self _ _
    have hd2 : p t ≤ d := by
      have hdiv := Nat.div_pos (show p t ≤ p k - 1 by omega) hp0
      simpa [d] using Nat.mul_le_mul_right (p t) (show 1 ≤ (p k - 1) / p t from hdiv)
    have hd3 : p k ≤ d + p t := by
      have he := Nat.mod_add_div (p k - 1) (p t)
      have hr := Nat.mod_lt (p k - 1) hp0
      dsimp [d]
      rw [Nat.mul_comm ((p k - 1) / p t)]
      omega
    have hhalf : p k ≤ 2 * d := by omega
    have hmd : u*d < b k := by
      rw [hu, Nat.mul_comm (p k)]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hu0
    have hsize : P t ≤ u*d := by
      by_cases ht0 : t = 0
      · rw [ht0, P_zero]
        exact Nat.mul_pos hu0 (by omega)
      · have h3 := p_strict (show 0 < t by omega)
        rw [p_zero] at h3
        have hterm : (p t - 1)*P t ≤ M (t+1) (b k) := by
          rw [M, if_neg hno]
          omega
        have hgt := lt_of_le_of_lt (hterm.trans (M_mono (b k) htk)) (b_spec k)
        have hlow := Nat.mul_le_mul_right (P t) (show 2 ≤ p t - 1 by omega)
        have hup := Nat.mul_le_mul_right u hhalf
        rw [← hu] at hup
        rw [Nat.mul_assoc, Nat.mul_comm d u] at hup
        omega
    have htr : M k (u*d) = M t (u*d) := by
      apply M_trunc htk.le
      intro j hj hjk
      rcases hj.eq_or_lt with rfl | hj'
      · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
      · exact dvd_mul_of_dvd_left (hafter j hj' hjk) _
    have hcross : M k (u*d) < u*d := by
      rw [htr]
      exact lt_of_lt_of_le (M_lt t _) hsize
    exact (not_le_of_gt hmd) (b_min hcross)
  · have htr : M k u = M 0 u := by
      apply M_trunc (Nat.zero_le _)
      intro j _ hj
      apply keep hj
      by_contra hn
      exact hs ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hn⟩⟩
    have hcross : M k u < u := by simpa [htr, M] using hu0
    exact (not_le_of_gt hul) (b_min hcross)

theorem b_strict : StrictMono b := by
  apply strictMono_nat_of_lt_succ
  intro k
  have hs := b_spec (k+1)
  have hle : b k ≤ b (k+1) :=
    b_min (lt_of_le_of_lt (M_mono _ (Nat.le_succ k)) hs)
  apply lt_of_le_of_ne hle
  intro he
  rw [← he, M, if_neg (p_not_dvd_b k)] at hs
  have hmul := Nat.mul_le_mul_right (P k) (show 1 ≤ p k - 1 by have := p_two_le k; omega)
  simp only [Nat.one_mul] at hmul
  have := b_le_P k
  omega

theorem b_one : b 1 = 2 := by
  have hu := b_le_P 1
  change b 1 ≤ P (0+1) at hu
  rw [P_succ, P_zero, p_zero] at hu
  have hl := b_strict (show 0 < 1 by decide)
  have := b_pos 0
  omega

theorem b_gap {k : ℕ} (hk : 2 ≤ k) : P (k-1) ≤ P k - b k := by
  let n := P k / 2
  have htwo : 2 ∣ P k := p_zero ▸ p_dvd_P (i := 0) (by omega)
  have he : 2*n = P k := Nat.mul_div_cancel' htwo
  have h6 : 6 ≤ P k := by
    have h := P_strict.monotone hk
    change P ((0+1)+1) ≤ P k at h
    simpa [P_succ, P_zero, p_zero, show p 1 = 3 from Nat.nth_prime_one_eq_three] using h
  have htr : M k n = M 1 n := by
    apply M_trunc (by omega)
    intro j hj hjk
    have hd := p_dvd_P hjk
    rw [← he] at hd
    apply ((p_prime j).dvd_mul.mp hd).resolve_left
    intro hd2
    have h := p_strict (show 0 < j by omega)
    rw [p_zero] at h
    exact (not_le_of_gt h) (Nat.le_of_dvd (by decide) hd2)
  have hM := M_lt 1 n
  change M 1 n < P (0+1) at hM
  rw [P_succ, P_zero, p_zero] at hM
  have hcross : M k n < n := by omega
  have hb := b_min hcross
  have hk' : k - 1 + 1 = k := by omega
  have he' := P_succ (k-1)
  rw [hk'] at he'
  have hdouble := Nat.mul_le_mul_left (P (k-1)) (p_two_le (k-1))
  omega

end A358213

namespace A358213

open OMA.S_oeis_a358213
noncomputable section

def C (i n x : ℕ) : Prop := n.Coprime (expAux (x+1) i x)

theorem exp_zero (f i : ℕ) : expAux f i 0 = 1 := by
  induction f generalizing i with
  | zero => rfl
  | succ f ih => simp [expAux, ih]

theorem exp_stable (x i u v : ℕ) (hu : x ≤ u) (hv : x ≤ v) :
    expAux u i x = expAux v i x := by
  induction x using Nat.strong_induction_on generalizing i u v with
  | h x ih =>
    by_cases hx : x = 0
    · simp [hx, exp_zero]
    cases u with
    | zero => omega
    | succ u =>
      cases v with
      | zero => omega
      | succ v =>
        simp only [expAux]
        congr 1
        have ht : x / p i < x := Nat.div_lt_self (by omega) (p_two_le i)
        exact ih (x / p i) ht (i+1) u v (by omega) (by omega)

theorem C_zero (i n : ℕ) : C i n 0 := by simp [C, exp_zero]

theorem C_step (i n x : ℕ) :
    C i n x ↔ (p i ∣ n → x % p i = 0) ∧ C (i+1) n (x / p i) := by
  unfold C
  rw [expAux]
  change n.Coprime (p i ^ (x % p i) * expAux x (i+1) (x / p i)) ↔ _
  rw [exp_stable (x / p i) (i+1) x (x / p i + 1) (Nat.div_le_self ..) (by omega),
    Nat.coprime_mul_iff_right]
  apply and_congr_left
  intro _
  by_cases hz : x % p i = 0
  · simp [hz]
  · rw [Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hz), Nat.coprime_comm,
      (p_prime i).coprime_iff_not_dvd]
    tauto

theorem C_append (i n h d : ℕ) (hd : d < p i) :
    C i n (p i*h+d) ↔ (p i ∣ n → d=0) ∧ C (i+1) n h := by
  rw [C_step]
  have hp := (p_prime i).pos
  have hm : (p i*h+d) % p i = d := by simp [Nat.add_comm, Nat.mod_eq_of_lt hd]
  have he := Nat.div_add_mod (p i*h+d) (p i)
  rw [hm] at he
  have hq : (p i*h+d) / p i = h := Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel he)
  rw [hm, hq]

theorem C_single (i n d : ℕ) (hd : d < p i) :
    C i n d ↔ (p i ∣ n → d=0) := by
  simpa [C_zero] using C_append i n 0 d hd

theorem C_block (k n h s : ℕ) (hs : s < P k) :
    C 0 n (P k*h+s) ↔ C k n h ∧ C 0 n s := by
  induction k generalizing h s with
  | zero =>
    rw [P_zero] at hs ⊢
    have : s = 0 := by omega
    simp [this, C_zero]
  | succ k ih =>
    rw [P_succ] at hs ⊢
    have hr := Nat.mod_lt s (P_pos k)
    have hd : s / P k < p k := (Nat.div_lt_iff_lt_mul (P_pos k)).2 (by simpa [Nat.mul_comm] using hs)
    have he := Nat.div_add_mod s (P k)
    have he' : P k * p k * h + s =
        P k * (p k*h+s/P k) + s%P k := by
      rw [Nat.mul_add]; nlinarith
    rw [he', ih _ _ hr, C_append _ _ _ _ hd]
    have hsplit := ih (s / P k) (s % P k) hr
    rw [he, C_single _ _ _ hd] at hsplit
    rw [hsplit]
    tauto

theorem C_cut (k n x : ℕ) :
    C 0 n x ↔ C k n (x / P k) ∧ C 0 n (x % P k) := by
  simpa only [Nat.div_add_mod] using
    C_block k n (x / P k) (x % P k) (Nat.mod_lt _ (P_pos k))

theorem M_ok (k n : ℕ) : C 0 n (M k n) := by
  induction k with
  | zero => exact C_zero _ _
  | succ k ih =>
    change C 0 n (M k n + (if p k ∣ n then 0 else (p k-1)*P k))
    split_ifs with h
    · simpa using ih
    · rw [Nat.add_comm, Nat.mul_comm, C_block _ _ _ _ (M_lt _ _)]
      exact ⟨(C_single _ _ _ (by have := p_two_le k; omega)).2 (by tauto), ih⟩

theorem M_max {k n x : ℕ} (hx : x < P k) (hc : C 0 n x) : x ≤ M k n := by
  induction k generalizing x with
  | zero =>
    rw [P_zero] at hx
    omega
  | succ k ih =>
    rw [P_succ] at hx
    have hd : x / P k < p k := (Nat.div_lt_iff_lt_mul (P_pos k)).2 (by simpa [mul_comm] using hx)
    obtain ⟨ht, hr⟩ := (C_cut k n x).1 hc
    have hdv := (C_single _ _ _ hd).1 ht
    have hl := ih (Nat.mod_lt x (P_pos k)) hr
    have he := Nat.div_add_mod x (P k)
    change x ≤ M k n + (if p k ∣ n then 0 else (p k-1)*P k)
    split_ifs with h
    · rw [hdv h, Nat.mul_zero] at he
      omega
    · have := Nat.mul_le_mul_left (P k) (show x/P k ≤ p k - 1 by omega)
      nlinarith

theorem P_ok {k n : ℕ} (hn : ¬ p k ∣ n) : C 0 n (P k) := by
  have ht := (C_single k n 1 (p_two_le k)).2 (by tauto)
  simpa [C_zero] using (C_block k n 1 0 (P_pos k)).2 ⟨ht, C_zero ..⟩

end
end A358213

namespace A358213

open OMA.S_oeis_a358213
noncomputable section

theorem L_le {n x : ℕ} (hx : n ≤ x) (hc : C 0 n x) : A356309 n ≤ x :=
  Nat.sInf_le (show x ∈ {j : ℕ | n ≤ j ∧ Nat.Coprime n (A276086 j)} from ⟨hx, hc⟩)

theorem L_spec (n : ℕ) : n ≤ A356309 n ∧ C 0 n (A356309 n) := by
  apply Nat.sInf_mem (s := {j : ℕ | n ≤ j ∧ Nat.Coprime n (A276086 j)})
  by_cases hn : n=0
  · exact ⟨0, by omega, C_zero 0 n⟩
  · have hp : n < p n := by have := Nat.add_two_le_nth_prime n; change n < Nat.nth Nat.Prime n; omega
    exact ⟨P n, P_strict.id_le n, P_ok (Nat.not_dvd_of_pos_of_lt (by omega) hp)⟩

theorem L_one : A356309 1 = 1 := by
  apply le_antisymm _ (L_spec 1).1
  exact L_le le_rfl (show Nat.Coprime 1 _ from Nat.coprime_one_left _)

theorem jump_floor {k n : ℕ} (hm : M k n < n) : P k ≤ A356309 n := by
  by_contra! hs
  have h := M_max hs (L_spec n).2
  have := (L_spec n).1
  omega

theorem C_middle {i n h g : ℕ} (hh : h < g) (he : h / p i = g / p i)
    (hc : C i n g) :
    C i n h ∧ C i n (h+1) := by
  have ⟨hd, ht⟩ := (C_step i n g).1 hc
  have ha : ¬ p i ∣ n := by
    intro hb
    have h1 := Nat.div_add_mod g (p i)
    have h2 := Nat.div_add_mod h (p i)
    rw [hd hb, Nat.add_zero, ← he] at h1
    omega
  have inner (j : ℕ) (hj : h ≤ j) (hj' : j ≤ g) : C i n j := by
    have : j / p i = g / p i := le_antisymm (Nat.div_le_div_right hj')
      (he ▸ Nat.div_le_div_right hj)
    exact (C_step i n j).2 ⟨by tauto, this ▸ ht⟩
  exact ⟨inner h le_rfl hh.le, inner (h+1) (by omega) hh⟩

theorem jump_projection {n : ℕ} (hn : n < A356309 n) :
    ∃ t, 0 < n % P t ∧ M t n < n % P t ∧
      A356309 n = P t*(n/P t+1) ∧ A356302 n = P t - n%P t := by
  classical
  let y := A356309 n
  have hy : n < y := hn
  have hex : ∃ k, n / P k = y / P k := by
    refine ⟨y+1, ?_⟩
    have hg : y < P (y+1) := P_strict.id_le (y+1)
    rw [Nat.div_eq_of_lt (hy.trans hg), Nat.div_eq_of_lt hg]
  obtain ⟨t, et⟩ : ∃ t, Nat.find hex = t+1 := by
    have hne : Nat.find hex ≠ 0 := by
      intro h
      have he := Nat.find_spec hex
      rw [h, P_zero, Nat.div_one, Nat.div_one] at he
      omega
    exact ⟨Nat.find hex - 1, by omega⟩
  have hdiff : n / P t ≠ y / P t := Nat.find_min hex (by omega)
  have hlt : n / P t < y / P t := lt_of_le_of_ne (Nat.div_le_div_right hy.le) hdiff
  have he := Nat.find_spec hex
  rw [et, P_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at he
  have ⟨ch, ch'⟩ := C_middle hlt he ((C_cut t n y).1 (L_spec n).2).1
  have hM := M_lt t n
  have hnp := Nat.div_add_mod n (P t)
  have hyp := Nat.div_add_mod y (P t)
  have below : P t * (n/P t + 1) ≤ y := by
    have hmul : P t*(n/P t+1) ≤ P t*(y/P t) := Nat.mul_le_mul_left (P t) hlt
    omega
  have hs : M t n < n % P t := by
    by_contra! ha
    have cx := (C_block t n (n/P t) (M t n) hM).2 ⟨ch, M_ok t n⟩
    have hL := L_le (show n ≤ P t*(n/P t)+M t n by omega) cx
    change y ≤ _ at hL
    rw [Nat.mul_add, Nat.mul_one] at below
    omega
  have hr := Nat.mod_lt n (P_pos t)
  have nextC := (C_block t n (n/P t+1) 0 (P_pos t)).2 ⟨ch', C_zero _ _⟩
  rw [Nat.add_zero] at nextC
  have hny : n ≤ P t*(n/P t+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hyEq : y = P t*(n/P t+1) := le_antisymm (L_le hny nextC) below
  refine ⟨t, by omega, hs, hyEq, ?_⟩
  change y - n = _
  rw [hyEq, Nat.mul_add, Nat.mul_one]
  omega

end
end A358213

namespace A358213

open OMA.S_oeis_a358213
noncomputable section

theorem L_b (k : ℕ) : A356309 (b k) = P k :=
  le_antisymm (L_le (b_le_P k) (P_ok (p_not_dvd_b k))) (jump_floor (b_spec k))

theorem L_early {k n : ℕ} (hn : n < b k) : A356309 n < P k := by
  have hm : n ≤ M k n := by
    by_contra! h
    exact hn.not_ge (b_min h)
  exact (L_le hm (M_ok k n)).trans_lt (M_lt k n)

theorem a_eq (k : ℕ) : a k = b k := by
  have hm : b k ∈ {n : ℕ | A356309 n = OMA.S_oeis_a358213.primorial k} := L_b k
  have hs := Nat.sInf_mem (s := {n : ℕ | A356309 n = OMA.S_oeis_a358213.primorial k}) ⟨_, hm⟩
  change A356309 (a k) = P k at hs
  apply le_antisymm (Nat.sInf_le hm)
  by_contra! h
  exact (L_early h).ne hs

theorem record_b {k : ℕ} (hk : 2 ≤ k) : IsRecord (b k) := by
  have hb := b_spec k
  refine ⟨by omega, ?_⟩
  intro n hn he
  have hl := L_early he
  have hg := b_gap hk
  change A356302 n < A356309 (b k) - b k
  rw [L_b]
  by_cases hj : n < A356309 n
  · obtain ⟨t, hs, _, hy, hd⟩ := jump_projection hj
    have hp : P t ≤ A356309 n := by
      rw [hy, Nat.mul_add, Nat.mul_one]; omega
    have htk : t < k := P_strict.lt_iff_lt.mp (hp.trans_lt hl)
    have htw := P_strict.monotone (show t ≤ k-1 by omega)
    have hr := Nat.mod_lt n (P_pos t)
    omega
  · change A356309 n - n < _
    have := P_pos (k-1)
    omega

theorem record_cases {n : ℕ} (hr : IsRecord n) : n=1 ∨ ∃ t, 2 ≤ t ∧ n=b t := by
  have hn := hr.1
  by_cases h1 : n=1
  · exact Or.inl h1
  right
  have hd1 := hr.2 1 (by omega) (by omega)
  change A356309 1 - 1 < A356309 n - n at hd1
  rw [L_one] at hd1
  have hj : n < A356309 n := by omega
  obtain ⟨t, hs, hm, hy, hd⟩ := jump_projection hj
  have hms : M t (n % P t) < n % P t := by rwa [M_mod]
  have hf := jump_floor hms
  have he : n % P t = n := by
    have hle := Nat.mod_le n (P t)
    by_contra! hne
    have hrec := hr.2 (n % P t) hs (by omega)
    change A356309 (n % P t) - n % P t < A356302 n at hrec
    omega
  have hnp : n < P t := by have := Nat.mod_lt n (P_pos t); omega
  rw [Nat.div_eq_of_lt hnp, Nat.zero_add, Nat.mul_one] at hy
  have hbt : n = b t := by
    have hb := b_min (show M t n < n by omega)
    by_contra! hne
    have bp := b_spec t
    have hh := hr.2 (b t) (by omega) (by omega)
    change A356309 (b t) - b t < A356309 n - n at hh
    rw [L_b, hy] at hh
    omega
  refine ⟨t, ?_, hbt⟩
  by_contra! h
  interval_cases t
  · rw [P_zero] at hnp
    omega
  · rw [b_one] at hbt
    have hp1 : P 1 = 2 := by change P (0+1) = 2; rw [P_succ, P_zero, p_zero, Nat.one_mul]
    rw [hp1] at hnp
    omega

def r : ℕ → ℕ
  | 0 => 1
  | i+1 => b (i+2)

theorem r_strict : StrictMono r := by
  apply strictMono_nat_of_lt_succ
  intro i
  cases i with
  | zero =>
    change 1 < b 2
    have := b_strict (show 1<2 by decide)
    rw [b_one] at this
    omega
  | succ i => exact b_strict (show i+2 < i+1+2 by omega)

theorem r_range (n : ℕ) : n ∈ Set.range r ↔ IsRecord n := by
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | zero => exact ⟨le_rfl, fun j hj hj' => by change j < 1 at hj'; omega⟩
    | succ i => exact record_b (by omega : 2 ≤ i+2)
  · intro hr
    rcases record_cases hr with h | ⟨t, ht, hn⟩
    · exact ⟨0, h.symm⟩
    · refine ⟨(t-2)+1, ?_⟩
      change b (t-2+2)=n
      rw [Nat.sub_add_cancel ht, hn]

theorem nth_record (i : ℕ) : Nat.nth IsRecord i = r i := by
  classical
  have hinf : (Set.ofPred IsRecord).Infinite := by
    have he : Set.range r = Set.ofPred IsRecord := Set.ext r_range
    rw [← he]
    exact Set.infinite_range_of_injective r_strict.injective
  have ha (j : ℕ) : ∀ hf : (Set.ofPred IsRecord).Finite, j < hf.toFinset.card :=
    fun hf => False.elim (hinf hf)
  symm
  exact Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn r
    (by
      intro x hx
      obtain ⟨j,hj⟩ := (r_range x).2 hx
      exact ⟨j, ha j, hj⟩)
    (by
      intro x _
      exact (r_range _).1 ⟨x,rfl⟩)
    (by
      intro x hx y hy h
      exact r_strict h)
    (ha i)

end
end A358213

theorem OMA.solution : type_of% @OMA.S_oeis_a358213.main := by
  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = i+2 := ⟨n-2, by omega⟩
  rw [A358213.nth_record, A358213.a_eq]
  rfl
