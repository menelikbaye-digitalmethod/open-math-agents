import OMAStatements.S_oeis_a373860

/-!
The permutation claim for OEIS A373860 is proved below. Only the fixed-point
classification remains as hypotheses. Credit: @johnmorrow; tool: Codex.

Proof outline: a permanently missing number is eventually coprime to every
partner. If only finitely many even values occurred, choose a missing even
factorial multiple. Eventually each partner's least prime factor q exceeds
all even values seen. The unused candidate 2*q forces each subsequent odd
term to be prime. Three consecutive odd prime terms would repeat the first,
contradicting freshness. Thus even terms occur infinitely often. This forces
every positive even value to occur. Every such value eventually becomes a
partner, so even multiples of any missing number give the final contradiction.

Source: https://oeis.org/A373860 (permutation conjecture in the June 2024 entry).
The two remaining hypotheses cover the listed fixed points and exclude others.
-/

namespace OMA.R_oeis_a373860_R2

open OMA.S_oeis_a373860
open Filter

@[simp] lemma b_zero : ((terms 0).headD 0) = 4 := rfl

@[simp] lemma b_succ (n : ℕ) : ((terms (n + 1)).headD 0) = next (terms n) := rfl

lemma terms_succ (n : ℕ) : terms (n + 1) = ((terms (n + 1)).headD 0) :: terms n := rfl

lemma lastParity_cons (x : ℕ) (l : List ℕ) (r : ℕ) :
    ((x :: l).find? fun x ↦ x % 2 == r).getD 0 =
      if x % 2 = r then x else (l.find? fun x ↦ x % 2 == r).getD 0 := by
  by_cases h : x % 2 = r <;> simp [h]

lemma partner_succ (n : ℕ) :
    partner (terms (n + 1)) =
      ((terms n).find? fun x ↦ x % 2 == (terms (n + 1)).headD 0 % 2).getD 0 := rfl

lemma next_spec (l : List ℕ) (hp : 2 ≤ partner l) :
    0 < next l ∧ next l ∉ l ∧ 1 < Nat.gcd (next l) (partner l) := by
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (partner l)})
  refine ⟨(l.sum + 1) * partner l, ?_, ?_, ?_⟩
  · positivity
  · intro hm
    have hle : (l.sum + 1) * partner l ≤ l.sum :=
      List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ hm
    have hmul := Nat.mul_le_mul_left (l.sum + 1) (show 1 ≤ partner l by omega)
    simp only [Nat.mul_one] at hmul
    omega
  · simpa only [Nat.gcd_mul_left_left] using (show 1 < partner l by omega)

lemma next_le (l : List ℕ) {m : ℕ} (hm : 0 < m) (hnew : m ∉ l)
    (hg : 1 < Nat.gcd m (partner l)) : next l ≤ m :=
  Nat.sInf_le ⟨hm, hnew, hg⟩

lemma basic (n : ℕ) :
    (terms n).Nodup ∧ (∀ x ∈ terms n, 0 < x) ∧ 2 ≤ ((terms n).headD 0) ∧
      (∀ r < 2, 2 ≤ (((terms n).find? fun x ↦ x % 2 == r).getD 0)) ∧ 2 ≤ partner (terms n) := by
  induction n with
  | zero =>
    refine ⟨by decide, by decide, by decide, ?_, by decide⟩
    intro r hr
    interval_cases r <;> decide
  | succ n ih =>
    obtain ⟨hpos, hnew, hg⟩ := next_spec (terms n) ih.2.2.2.2
    have hb : 2 ≤ ((terms (n + 1)).headD 0) := by
      have hle := Nat.gcd_le_left (partner (terms n)) hpos
      simp only [b_succ]
      omega
    refine ⟨?_, ?_, hb, ?_, ?_⟩
    · simpa only [terms, List.nodup_cons] using And.intro hnew ih.1
    · intro x hx
      rw [terms_succ, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact lt_of_lt_of_le (by decide) hb
      · exact ih.2.1 x hx
    · intro r hr
      rw [terms_succ, lastParity_cons]
      split <;> first | exact hb | exact ih.2.2.2.1 r hr
    · rw [partner_succ]
      exact ih.2.2.2.1 _ (Nat.mod_lt _ (by decide))

lemma terms_length (n : ℕ) : (terms n).length = n + 4 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

lemma terms_mono {i j : ℕ} (h : i ≤ j) : terms i ⊆ terms j := by
  induction j, h using Nat.le_induction with
  | base => exact fun _ h ↦ h
  | succ j h ih =>
    intro x hx
    rw [terms_succ]
    exact List.mem_cons_of_mem _ (ih hx)

lemma b_mem (n : ℕ) : ((terms n).headD 0) ∈ terms n := by
  cases n with
  | zero => decide
  | succ n => rw [terms_succ]; exact List.mem_cons_self

lemma b_injective : Function.Injective (fun n : ℕ ↦ (terms n).headD 0) := by
  intro i j he
  change (terms i).headD 0 = (terms j).headD 0 at he
  wlog hij : i < j generalizing i j
  · by_cases hji : j < i
    · exact (this he.symm hji).symm
    · omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hm : ((terms i).headD 0) ∈ terms j := terms_mono (by omega) (b_mem i)
  rw [he, b_succ] at hm
  exact False.elim ((next_spec (terms j) (basic j).2.2.2.2).2.1 hm)

lemma b_tendsto : Tendsto (fun n : ℕ ↦ (terms n).headD 0) atTop atTop := by
  simpa only [Nat.cofinite_eq_atTop] using b_injective.tendsto_cofinite

lemma missing_coprime (m : ℕ) (hm : 0 < m) (hmiss : ∀ n, m ∉ terms n) :
    ∀ᶠ n in atTop, Nat.Coprime m (partner (terms n)) := by
  have hlarge : ∀ᶠ n : ℕ in atTop, m < ((terms (n + 1)).headD 0) :=
    (b_tendsto.comp (tendsto_add_atTop_nat 1)).eventually (eventually_gt_atTop m)
  filter_upwards [hlarge] with n hn
  by_contra hc
  have hg : 1 < Nat.gcd m (partner (terms n)) :=
    lt_of_le_of_ne (Nat.gcd_pos_of_pos_left _ hm) (Ne.symm hc)
  have := next_le (terms n) hm (hmiss n) hg
  simp only [← b_succ] at this
  omega

lemma lastParity_head (n : ℕ) :
    ((terms n).find? fun x ↦ x % 2 == (terms n).headD 0 % 2).getD 0 =
      (terms n).headD 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [terms_succ, lastParity_cons]; simp

lemma partner_of_same (n : ℕ) (h : ((terms (n + 1)).headD 0) % 2 = ((terms n).headD 0) % 2) :
    partner (terms (n + 1)) = ((terms n).headD 0) := by
  rw [partner_succ, h, lastParity_head]

lemma prime_of_odd_le_twice_minFac {p x : ℕ} (hx : 0 < x)
    (hodd : x % 2 ≠ 0) (hg : 1 < Nat.gcd x p) (hle : x ≤ 2 * p.minFac) :
    Nat.Prime x := by
  let r := (Nat.gcd x p).minFac
  have hr : Nat.Prime r := Nat.minFac_prime (by omega)
  have hrd : r ∣ Nat.gcd x p := Nat.minFac_dvd _
  have hrx : r ∣ x := hrd.trans (Nat.gcd_dvd_left _ _)
  have hrp : r ∣ p := hrd.trans (Nat.gcd_dvd_right _ _)
  have hqr : p.minFac ≤ r := Nat.minFac_le_of_dvd hr.two_le hrp
  obtain ⟨d, hd⟩ := hrx
  have hdle : d ≤ 2 := by
    by_contra h
    have hmul := Nat.mul_le_mul_left r (show 3 ≤ d by omega)
    have := hr.two_le
    nlinarith
  have hdvals : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hdvals with rfl | rfl | rfl
  · simp at hd; omega
  · rw [hd, Nat.mul_one]; exact hr
  · simp [hd] at hodd

lemma bounded_even_of_eventually_odd
    (hodd : ∀ᶠ n in atTop, ((terms n).headD 0) % 2 ≠ 0) :
    ∃ B ≥ 2, ∀ n x, x ∈ terms n → x % 2 = 0 → x ≤ B := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hodd
  refine ⟨(terms N).sum + 2, by omega, ?_⟩
  have hsum : ∀ x ∈ terms N, x ≤ (terms N).sum + 2 := by
    intro x hx
    have := List.single_le_sum (fun _ _ ↦ Nat.zero_le _) x hx
    omega
  intro n
  induction n with
  | zero => exact fun x hx _ ↦ hsum x (terms_mono (Nat.zero_le N) hx)
  | succ n ih =>
    intro x hx he
    rw [terms_succ, List.mem_cons] at hx
    rcases hx with rfl | hx
    · by_cases hn : N ≤ n + 1
      · exact False.elim (hN _ hn he)
      · exact hsum _ (terms_mono (by omega) (b_mem _))
    · exact ih x hx he

lemma eventually_prime_of_eventually_odd
    (hodd : ∀ᶠ n in atTop, ((terms n).headD 0) % 2 ≠ 0) :
    ∀ᶠ n in atTop, Nat.Prime (((terms (n + 1)).headD 0)) := by
  obtain ⟨B, hB, hbound⟩ := bounded_even_of_eventually_odd hodd
  let M := 2 * (B + 1).factorial
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hMB : B < M := by
    have := Nat.self_le_factorial (B + 1)
    dsimp [M]
    omega
  have hMmiss : ∀ n, M ∉ terms n := by
    intro n hm
    have := hbound n M hm (by simp [M])
    omega
  have hcop := missing_coprime M hMpos hMmiss
  have hodd' : ∀ᶠ n in atTop, ((terms (n + 1)).headD 0) % 2 ≠ 0 :=
    (tendsto_add_atTop_nat 1).eventually hodd
  filter_upwards [hcop, hodd'] with n hcop hodd
  let p := partner (terms n)
  let q := p.minFac
  have hp : 2 ≤ p := (basic n).2.2.2.2
  have hq : Nat.Prime q := Nat.minFac_prime (by omega)
  have hqp : q ∣ p := Nat.minFac_dvd _
  have hqB : B < q := by
    by_contra h
    have hqM : q ∣ M :=
      dvd_mul_of_dvd_right (Nat.dvd_factorial hq.pos (by omega)) 2
    have heq : Nat.gcd M p = 1 := hcop
    have hd : q ∣ 1 := by
      simpa only [heq] using Nat.dvd_gcd hqM hqp
    exact hq.not_dvd_one hd
  have hnew : 2 * q ∉ terms n := by
    intro hm
    have := hbound n (2 * q) hm (by omega)
    omega
  have hg : 1 < Nat.gcd (2 * q) p := by
    have hd : q ∣ Nat.gcd (2 * q) p := Nat.dvd_gcd (dvd_mul_left _ _) hqp
    have hpos : 0 < Nat.gcd (2 * q) p :=
      Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (by decide) hq.pos)
    have := Nat.le_of_dvd hpos hd
    have := hq.two_le
    omega
  have hle : ((terms (n + 1)).headD 0) ≤ 2 * q :=
    next_le (terms n) (Nat.mul_pos (by decide) hq.pos) hnew hg
  exact prime_of_odd_le_twice_minFac
    (by have := (basic (n + 1)).2.2.1; omega) hodd
    (next_spec (terms n) hp).2.2 hle

lemma infinitely_many_even (N : ℕ) : ∃ n ≥ N, ((terms n).headD 0) % 2 = 0 := by
  by_contra! h
  have hodd : ∀ᶠ n in atTop, ((terms n).headD 0) % 2 ≠ 0 := eventually_atTop.2 ⟨N, h⟩
  obtain ⟨K, hK⟩ := eventually_atTop.1 (eventually_prime_of_eventually_odd hodd)
  let k := max N K
  have h1 : Nat.Prime (((terms (k + 1)).headD 0)) := hK k (le_max_right _ _)
  have h3 : Nat.Prime (((terms (k + 2 + 1)).headD 0)) := hK (k + 2) (by dsimp [k]; omega)
  have hsame : ((terms (k + 1 + 1)).headD 0) % 2 = ((terms (k + 1)).headD 0) % 2 := by
    have := h (k + 1 + 1) (by dsimp [k]; omega)
    have := h (k + 1) (by dsimp [k]; omega)
    omega
  have hp : partner (terms (k + 2)) = ((terms (k + 1)).headD 0) := partner_of_same (k + 1) hsame
  have hg := (next_spec (terms (k + 2)) (basic (k + 2)).2.2.2.2).2.2
  rw [hp, ← b_succ] at hg
  have hne : ((terms (k + 2 + 1)).headD 0) ≠ ((terms (k + 1)).headD 0) := by
    intro he
    have := b_injective he
    omega
  have hc : Nat.Coprime (((terms (k + 2 + 1)).headD 0)) (((terms (k + 1)).headD 0)) :=
    (Nat.coprime_primes h3 h1).2 hne
  rw [hc.gcd_eq_one] at hg
  omega

lemma lastParity_mod (n r : ℕ) (hr : r < 2) :
    ((terms n).find? fun x ↦ x % 2 == r).getD 0 % 2 = r := by
  induction n with
  | zero => interval_cases r <;> rfl
  | succ n ih =>
    rw [terms_succ, lastParity_cons]
    split <;> assumption

lemma partner_mod (n : ℕ) : partner (terms n) % 2 = ((terms n).headD 0) % 2 := by
  cases n with
  | zero => rfl
  | succ n => exact lastParity_mod n _ (Nat.mod_lt _ (by decide))

lemma even_occurs (m : ℕ) (hm : 0 < m) (he : m % 2 = 0) :
    ∃ n, m ∈ terms n := by
  by_contra! hmiss
  obtain ⟨N, hN⟩ := eventually_atTop.1 (missing_coprime m hm hmiss)
  obtain ⟨n, hn, hb⟩ := infinitely_many_even N
  have hp : partner (terms n) % 2 = 0 := (partner_mod n).trans hb
  have hd : 2 ∣ Nat.gcd m (partner (terms n)) :=
    Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero he) (Nat.dvd_of_mod_eq_zero hp)
  rw [(hN n hn).gcd_eq_one] at hd
  norm_num at hd

lemma lastParity_stable {i j r : ℕ} (hij : i ≤ j)
    (havoid : ∀ k, i < k → k ≤ j → ((terms k).headD 0) % 2 ≠ r) :
    ((terms j).find? fun x ↦ x % 2 == r).getD 0 =
      ((terms i).find? fun x ↦ x % 2 == r).getD 0 := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [terms_succ, lastParity_cons, if_neg (havoid (j + 1) (by omega) le_rfl)]
    exact ih (fun k hk hkj ↦ havoid k hk (by omega))

lemma next_even_partner (i : ℕ) (hi : ((terms i).headD 0) % 2 = 0) :
    ∃ j > i, partner (terms j) = ((terms i).headD 0) := by
  have hex : ∃ j, i + 1 ≤ j ∧ ((terms j).headD 0) % 2 = 0 := infinitely_many_even (i + 1)
  let J := Nat.find hex
  have hJ : i < J := by have := (Nat.find_spec hex).1; omega
  have hbJ : ((terms J).headD 0) % 2 = 0 := (Nat.find_spec hex).2
  have hbetween : ∀ k, i < k → k < J → ((terms k).headD 0) % 2 ≠ 0 := by
    intro k hik hkJ he
    exact Nat.find_min hex hkJ ⟨by omega, he⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : J ≠ 0)
  change J = j + 1 at hj
  refine ⟨J, hJ, ?_⟩
  rw [hj, partner_succ, ← hj, hbJ]
  rw [lastParity_stable (i := i) (by omega)]
  · simpa only [hi] using lastParity_head i
  · intro k hik hkj
    exact hbetween k hik (by omega)

lemma mem_terms_cases {x n : ℕ} (hx : x ∈ terms n) :
    x ∈ terms 0 ∨ ∃ i ≤ n, ((terms i).headD 0) = x := by
  induction n with
  | zero => exact Or.inl hx
  | succ n ih =>
    rw [terms_succ, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Or.inr ⟨n + 1, le_rfl, rfl⟩
    · rcases ih hx with hx | ⟨i, hi, he⟩
      · exact Or.inl hx
      · exact Or.inr ⟨i, by omega, he⟩

lemma positive_occurs (m : ℕ) (hm : 0 < m) : ∃ n, m ∈ terms n := by
  by_contra! hmiss
  have hm2 : 2 ≤ m := by
    have hm1 : m ≠ 1 := by
      intro he
      subst m
      exact hmiss 0 (by decide)
    omega
  obtain ⟨N, hN⟩ := eventually_atTop.1 (missing_coprime m hm hmiss)
  let x := 2 * m * ((terms N).sum + 1)
  have hxpos : 0 < x := by dsimp [x]; positivity
  have hxlarge : (terms N).sum < x := by
    have h := Nat.mul_le_mul_right ((terms N).sum + 1) (show 1 ≤ 2 * m by omega)
    simp only [Nat.one_mul] at h
    dsimp [x]
    omega
  have hxeven : x % 2 = 0 := by simp [x, Nat.mul_mod]
  obtain ⟨n, hxn⟩ := even_occurs x hxpos hxeven
  have hxnot : x ∉ terms N := by
    intro hx
    have := List.single_le_sum (fun _ _ ↦ Nat.zero_le _) x hx
    omega
  obtain hx0 | ⟨i, hin, hix⟩ := mem_terms_cases hxn
  · exact hxnot (terms_mono (Nat.zero_le N) hx0)
  have hi : N < i := by
    by_contra h
    exact hxnot (hix ▸ terms_mono (by omega : i ≤ N) (b_mem i))
  obtain ⟨j, hij, hj⟩ := next_even_partner i (by rwa [hix])
  have hc : Nat.Coprime m x := by simpa only [hj, hix] using hN j (by omega)
  have hmx : m ∣ x := by dsimp [x]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hdiv : m ∣ 1 := by
    simpa only [hc.gcd_eq_one] using Nat.dvd_gcd (dvd_refl m) hmx
  have := Nat.le_of_dvd (by decide : 0 < 1) hdiv
  omega

lemma read_stable {i j k : ℕ} (hij : i ≤ j) (hk : k < i + 4) :
    (terms j).reverse.getD k 0 = (terms i).reverse.getD k 0 := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [terms_succ, List.reverse_cons, List.getD_append]
    · exact ih
    · simp only [List.length_reverse, terms_length]
      omega

lemma a_as_getD {n k : ℕ} (hn : n ≤ k) :
    a n = (terms k).reverse.getD (n - 1) 0 := by
  exact (read_stable hn (by omega)).symm

lemma a_positive {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  have hi : n - 1 < (terms n).reverse.length := by
    simp only [List.length_reverse, terms_length]
    omega
  rw [a, List.getD_eq_getElem _ _ hi]
  have hm : (terms n).reverse[n - 1] ∈ terms n :=
    List.mem_reverse.mp (List.getElem_mem hi)
  exact (basic n).2.1 _ hm

lemma a_injective : Set.InjOn a {n | 1 ≤ n} := by
  intro n hn m hm he
  let k := max n m
  have hn' : n ≤ k := le_max_left _ _
  have hm' : m ≤ k := le_max_right _ _
  have hni : n - 1 < (terms k).reverse.length := by
    simp only [List.length_reverse, terms_length]
    omega
  have hmi : m - 1 < (terms k).reverse.length := by
    simp only [List.length_reverse, terms_length]
    omega
  rw [a_as_getD hn', a_as_getD hm', List.getD_eq_getElem _ _ hni,
    List.getD_eq_getElem _ _ hmi] at he
  have hnodup : (terms k).reverse.Nodup := by simpa using (basic k).1
  have he' : n - 1 = m - 1 := hnodup.getElem_inj_iff.1 he
  change 1 ≤ n at hn
  change 1 ≤ m at hm
  omega

lemma a_surjective : Set.SurjOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  intro m hm
  obtain ⟨n, hmn⟩ := positive_occurs m hm
  have hmrev : m ∈ (terms n).reverse := List.mem_reverse.mpr hmn
  obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp hmrev
  refine ⟨i + 1, by simp, ?_⟩
  let k := max n (i + 1)
  rw [a_as_getD (show i + 1 ≤ k from le_max_right _ _)]
  simp only [Nat.add_sub_cancel]
  rw [read_stable (show n ≤ k from le_max_left _ _)
    (by simpa only [List.length_reverse, terms_length] using hi)]
  simpa only [List.getD_eq_getElem _ _ hi] using hie

/-- The permutation component of the A373860 conjecture. -/
theorem permutation : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} :=
  ⟨fun _ hn ↦ a_positive hn, a_injective, a_surjective⟩

/-- Each of the seven reported fixed points is a fixed point. -/
def H1 : Prop :=
  ∀ n ∈ ({1, 2, 3, 4, 16, 32, 124} : Set ℕ), a n = n

/-- There are no additional positive fixed points. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → a n = n → n ∈ ({1, 2, 3, 4, 16, 32, 124} : Set ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373860.main := by
  intro h1 h2
  refine ⟨permutation, Set.ext fun n ↦ ?_⟩
  constructor
  · exact fun hn ↦ h2 n hn.1 hn.2
  · intro hn
    refine ⟨?_, h1 n hn⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    omega

end OMA.R_oeis_a373860_R2
