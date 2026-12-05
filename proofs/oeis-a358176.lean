import OMAStatements.S_oeis_a358176

namespace OMA.S_oeis_a358176

open ArithmeticFunction

private noncomputable abbrev head (k : ℕ) := (terms k).getD 0 0

private theorem list_bound (L : List ℕ) : ∃ B, ∀ x ∈ L, x ≤ B := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons y L ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max y B, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left ..
    · exact (hB x hx).trans (le_max_right ..)

private theorem gcd_gt {d x y : ℕ} (hd : 1 < d) (hx : 0 < x)
    (h₁ : d ∣ x) (h₂ : d ∣ y) : 1 < x.gcd y :=
  hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx) (Nat.dvd_gcd h₁ h₂))

private theorem next_spec {L : List ℕ} (hh : 1 < L.getD 0 0) :
    0 < next L ∧ next L ∉ L ∧ 1 < (next L).gcd (sigma 1 (L.getD 0 0)) := by
  have hs : 1 < sigma 1 (L.getD 0 0) := by
    have hp := sigma_pos (k := 1) (n := L.getD 0 0) (by omega)
    have hn : sigma 1 (L.getD 0 0) ≠ 1 := fun h => by
      have := (sigma_eq_one_iff 1 _).mp h
      omega
    omega
  obtain ⟨B, hB⟩ := list_bound L
  let x := sigma 1 (L.getD 0 0) * (B + 1)
  have hx : B < x := by dsimp [x]; nlinarith
  apply Nat.sInf_mem (s := {m | 0 < m ∧ m ∉ L ∧ 1 < m.gcd (sigma 1 (L.getD 0 0))})
  exact ⟨x, by omega, fun h => (not_le_of_gt hx) (hB x h),
    gcd_gt hs (by omega) (dvd_mul_right ..) dvd_rfl⟩

private theorem next_le {L : List ℕ} {x : ℕ} (hx : 0 < x) (hn : x ∉ L)
    (hg : 1 < x.gcd (sigma 1 (L.getD 0 0))) : next L ≤ x :=
  Nat.sInf_le (s := {m | 0 < m ∧ m ∉ L ∧ 1 < m.gcd (sigma 1 (L.getD 0 0))})
    ⟨hx, hn, hg⟩

private theorem head_succ (k : ℕ) : head (k + 1) = next (terms k) := by
  simp [terms]

private theorem terms_spec (k : ℕ) :
    1 < head k ∧ 1 ∈ terms k ∧ (terms k).Nodup ∧ ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero => norm_num [terms]
  | succ k ih =>
    obtain ⟨hh, ho, hd, hp⟩ := ih
    obtain ⟨hn, hf, _⟩ := next_spec hh
    rw [head_succ, terms]
    refine ⟨by by_contra! h; exact hf (by rwa [show next (terms k) = 1 by omega]),
      List.mem_cons_of_mem _ ho, List.nodup_cons.mpr ⟨hf, hd⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hn
    · exact hp x hx

private theorem steps (k : ℕ) :
    0 < head (k + 1) ∧ head (k + 1) ∉ terms k ∧
      1 < (head (k + 1)).gcd (sigma 1 (head k)) := by
  rw [head_succ]
  exact next_spec (terms_spec k).1

private theorem terms_mono {k l : ℕ} (h : k ≤ l) : terms k ⊆ terms l := by
  induction l, h using Nat.le_induction with
  | base => exact fun _ h => h
  | succ l _ ih => exact fun _ h => List.mem_cons_of_mem _ (ih h)

-- Every bounded value that ever appears has appeared by some common stage.
private theorem stable (B : ℕ) :
    ∃ k, ∀ l ≥ k, ∀ x ≤ B, x ∈ terms l → x ∈ terms k := by
  induction B with
  | zero => exact ⟨0, fun l _ x hx hm => by have := (terms_spec l).2.2.2 x hm; omega⟩
  | succ B ih =>
    obtain ⟨k, hk⟩ := ih
    by_cases h : ∃ j, B + 1 ∈ terms j
    · obtain ⟨j, hj⟩ := h
      refine ⟨max k j, fun l hl x hx hm => ?_⟩
      by_cases he : x = B + 1
      · exact he ▸ terms_mono (le_max_right ..) hj
      · exact terms_mono (le_max_left ..) (hk l ((le_max_left ..).trans hl) x (by omega) hm)
    · exact ⟨k, fun l hl x hx hm => hk l hl x (by
        by_contra! hn
        exact h ⟨l, (show x = B + 1 by omega) ▸ hm⟩) hm⟩

private theorem eventually_large (B : ℕ) : ∃ k, ∀ l ≥ k, B < head (l + 1) := by
  obtain ⟨k, hk⟩ := stable B
  refine ⟨k, fun l hl => lt_of_not_ge fun hb => (steps l).2.1 ?_⟩
  exact terms_mono hl (hk (l + 1) (by omega) _ hb (by simp [terms]))

private theorem even_sigma {p t : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hc : p.Coprime t) : 2 ∣ sigma 1 (p * t) := by
  have hn : ¬ 2 ∣ p := fun h => hodd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have hs : sigma 1 p = 1 + p := by
    simpa [Finset.sum_range_succ] using (sigma_one_apply_prime_pow (i := 1) hp)
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, hs]
  exact dvd_mul_of_dvd_left (by omega) _

private theorem all_even {x : ℕ} (hx : 0 < x) (he : 2 ∣ x) : ∃ k, x ∈ terms k := by
  by_contra! hm
  obtain ⟨k, hk⟩ := eventually_large x
  have hodd : ∀ l ≥ k, ¬ 2 ∣ sigma 1 (head l) := by
    intro l hl hd
    exact (not_le_of_gt (hk l hl)) (by
      rw [head_succ]
      exact next_le hx (hm l) (gcd_gt (by decide) hx he hd))
  obtain ⟨B, hB⟩ := list_bound (terms k)
  -- Products of distinct odd primes have even divisor sum. Choose two primes
  -- large enough to keep their products out of the initial list.
  obtain ⟨q, hqB, hq⟩ := Nat.exists_infinite_primes (B + 3)
  obtain ⟨r, hqr, hr⟩ := Nat.exists_infinite_primes (q + 1)
  have candidate {p : ℕ} (hp : 1 < p) (l : ℕ) (hl : k ≤ l)
      {s : ℕ} (hs : s.Prime) (hsB : B < s) (hs2 : s ≠ 2) (hsp : p.Prime)
      (hne : s ≠ p) : s * p ∉ terms l := by
    intro h
    have hcop : s.Coprime p :=
      hs.coprime_iff_not_dvd.mpr (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hs hsp).mp hd))
    have hev := even_sigma hs hs2 hcop
    have hinit : s * p ∉ terms k := fun hmem => by
      have := hB _ hmem
      nlinarith
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
    induction d with
    | zero => exact hinit (by simpa using h)
    | succ d ih =>
      rw [Nat.add_succ, terms, List.mem_cons] at h
      rcases h with h | h
      · apply hodd (k + d + 1) (by omega)
        rwa [head_succ, ← h]
      · exact ih (by omega) h
  obtain ⟨j, hj⟩ := eventually_large (r * r)
  let l := max k j
  obtain ⟨p, hp, hg⟩ := Nat.exists_prime_and_dvd (n := (head (l + 1)).gcd (sigma 1 (head l)))
    (ne_of_gt (steps l).2.2)
  have hpl : p ∣ head (l + 1) := hg.trans (Nat.gcd_dvd_left ..)
  have hps : p ∣ sigma 1 (head l) := hg.trans (Nat.gcd_dvd_right ..)
  have hp2 : p ≠ 2 := fun h => hodd l (le_max_left ..) (h ▸ hps)
  have hbound : head (l + 1) ≤ r * p := by
    have bound {s : ℕ} (hs : s.Prime) (hsB : B < s) (hs2 : s ≠ 2) (hne : s ≠ p) :
        head (l + 1) ≤ s * p := by
      rw [head_succ]
      have hpos := Nat.mul_pos hs.pos hp.pos
      exact next_le hpos (candidate hp.one_lt l (le_max_left ..) hs hsB hs2 hp hne)
        (gcd_gt hp.one_lt hpos (dvd_mul_left ..) hps)
    by_cases h : q = p
    · exact bound hr (by omega) (by omega) (by omega)
    · exact (bound hq (by omega) (by omega) h).trans (Nat.mul_le_mul_right _ (by omega))
  -- The bound on the greedy choice forces p > r, so p occurs exactly once.
  have hlarge := hj l (le_max_right ..)
  have hpr : r < p := by
    by_contra! h
    exact (not_le_of_gt hlarge) (hbound.trans (Nat.mul_le_mul_left r h))
  obtain ⟨t, ht⟩ := hpl
  have htpos : 0 < t := by
    by_contra! h
    have := (steps l).1
    have hzero : t = 0 := by omega
    rw [hzero, mul_zero] at ht
    omega
  have htr : t ≤ r := by
    rw [ht, mul_comm p t] at hbound
    exact Nat.le_of_mul_le_mul_right hbound hp.pos
  have hc : p.Coprime t :=
    hp.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd htpos hd; omega
  exact hodd (l + 1) (by dsimp [l]; omega) (ht ▸ even_sigma hp hp2 hc)

private theorem two_pow_trigger {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (B : ℕ) :
    ∃ x > B, 0 < x ∧ 2 ∣ x ∧ p ∣ sigma 1 x := by
  -- The divisor sum of 2 ^ (e - 1) is 2 ^ e - 1.
  let e := (p - 1) * (B + 2)
  have he : B + 2 ≤ e := by
    dsimp [e]
    have hpge := hp.two_le
    simpa using Nat.mul_le_mul_right (B + 2) (show 1 ≤ p - 1 by omega)
  have he' : e - 1 + 1 = e := by omega
  have hpow : B < 2 ^ (e - 1) := by
    have := Nat.lt_two_pow_self (n := e - 1)
    omega
  refine ⟨2 ^ (e - 1), hpow, by positivity, dvd_pow dvd_rfl (by omega), ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hz : (2 : ZMod p) ^ e = 1 := by
    simp [e, pow_mul, ZMod.pow_card_sub_one_eq_one h2]
  have hs : sigma 1 (2 ^ (e - 1)) + 1 = 2 ^ e := by
    rw [sigma_one_apply_prime_pow Nat.prime_two, he']
    simpa using (geom_sum_mul_add (1 : ℕ) e)
  have hs' := congrArg (fun n : ℕ => (n : ZMod p)) hs
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, hz] at hs'
  exact (ZMod.natCast_eq_zero_iff ..).mp (add_right_cancel (hs'.trans (zero_add 1).symm))

private theorem all_positive {x : ℕ} (hx : 0 < x) : ∃ k, x ∈ terms k := by
  by_cases h₂ : 2 ∣ x
  · exact all_even hx h₂
  by_cases h₁ : x = 1
  · exact ⟨0, h₁ ▸ (terms_spec 0).2.1⟩
  by_contra! hm
  obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd h₁
  have hp2 : p ≠ 2 := fun h => h₂ (h ▸ hpx)
  obtain ⟨k, hk⟩ := eventually_large x
  obtain ⟨B, hB⟩ := list_bound (terms k)
  obtain ⟨y, hyB, hy, hy2, hyp⟩ := two_pow_trigger hp hp2 B
  have hex := all_even hy hy2
  let l := Nat.find hex
  have hl : y ∈ terms l := Nat.find_spec hex
  have hmin : ∀ i < l, y ∉ terms i := fun i hi => Nat.find_min hex hi
  have hkl : k < l := by
    by_contra! h
    exact (not_le_of_gt hyB) (hB y (terms_mono h hl))
  obtain ⟨d, hd⟩ : ∃ d, l = d + 1 := ⟨l - 1, by omega⟩
  have hyhead : y = head l := by
    rw [hd, terms, List.mem_cons] at hl
    exact (hl.resolve_right (hmin d (by omega))).trans (head_succ d).symm |>.trans
      (congrArg head hd.symm)
  apply (not_le_of_gt (hk l (by omega)))
  rw [head_succ]
  exact next_le hx (hm l) (gcd_gt hp.one_lt hx hpx (by change p ∣ sigma 1 (head l); rwa [← hyhead]))

private theorem terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private theorem read_mono {k l i : ℕ} (hkl : k ≤ l) (hi : i < (terms k).length) :
    (terms l).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction l, hkl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    rw [terms, List.reverse_cons, List.getD_append]
    · exact ih
    · simp only [List.length_reverse, terms_length] at *
      omega

private theorem read_a {n k : ℕ} (hn : n - 1 < (terms k).length) :
    a n = (terms k).reverse.getD (n - 1) 0 := by
  unfold a
  have hi : n - 1 < (terms n).length := by rw [terms_length]; omega
  rcases le_total n k with h | h
  · exact (read_mono h hi).symm
  · exact read_mono h hn

end OMA.S_oeis_a358176

open OMA.S_oeis_a358176 in
theorem OMA.solution : type_of% @OMA.S_oeis_a358176.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n _
    have hi : n - 1 < (terms n).reverse.length := by
      simp [terms_length]; omega
    change 1 ≤ a n
    rw [a, List.getD_eq_getElem _ _ hi]
    exact (terms_spec n).2.2.2 _ (List.mem_reverse.mp (List.getElem_mem hi))
  · intro n hn m hm he
    change 1 ≤ n at hn
    change 1 ≤ m at hm
    let k := max n m
    have hi : n - 1 < (terms k).length := by
      rw [terms_length]; dsimp [k]; omega
    have hj : m - 1 < (terms k).length := by
      rw [terms_length]; dsimp [k]; omega
    rw [read_a hi, read_a hj, List.getD_eq_getElem _ _ (by simpa using hi),
      List.getD_eq_getElem _ _ (by simpa using hj)] at he
    have hd : (terms k).reverse.Nodup := List.nodup_reverse.mpr (terms_spec k).2.2.1
    have he' := hd.getElem_inj_iff.mp he
    omega
  · intro x hx
    obtain ⟨k, hk⟩ := all_positive (show 0 < x from hx)
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hk)
    refine ⟨i + 1, by simp, ?_⟩
    have hi' : (i + 1) - 1 < (terms k).length := by simpa using hi
    rw [read_a hi', List.getD_eq_getElem _ _ (by simpa using hi')]
    simpa using he
