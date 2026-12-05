import OMAStatements.S_oeis_a258076

namespace OMA.R_oeis_a258076_R1

open OMA.S_oeis_a258076

variable {a : ℕ → ℕ}

theorem earlier_ne (h : IsA258076 a) {i j : ℕ} (hij : i < j) : a i ≠ a j := by
  by_cases hj : 2 ≤ j
  · exact (h.2.2 j hj).1.2.1 i hij
  · have hi : i = 0 := by omega
    have hj' : j = 1 := by omega
    rw [hi, hj', h.1, h.2.1]
    decide

theorem injective_terms (h : IsA258076 a) : Function.Injective a := by
  intro i j he
  rcases lt_trichotomy i j with hl | heq | hr
  · exact False.elim (earlier_ne h hl he)
  · exact heq
  · exact False.elim (earlier_ne h hr he.symm)

/-- A permanently available value eventually loses every comparison to the next term.
Its coprimality with the current term then determines the next transition. -/
theorem missing_switch (h : IsA258076 a) {m : ℕ} (hm : 0 < m) (miss : ∀ i, a i ≠ m) :
    ∃ N, ∀ i ≥ N, Nat.Coprime m (a i) ↔ thueMorse i = thueMorse (i + 1) := by
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp (injective_terms h).nat_tendsto_atTop (m + 1)
  refine ⟨N + 1, ?_⟩
  intro i hi
  have step := h.2.2 (i + 1) (by omega)
  simp only [Nat.add_sub_cancel] at step
  have small := hN (i + 1) (by omega)
  have cannot (s : thueMorse i = thueMorse (i + 1) → ¬ Nat.Coprime m (a i))
      (c : thueMorse i ≠ thueMorse (i + 1) → Nat.Coprime m (a i)) : False := by
    have := step.2 (show m ∈ _ from ⟨hm, fun j _ => miss j, s, c⟩)
    omega
  constructor
  · intro hc
    by_contra ht
    exact cannot (fun e => (ht e).elim) (fun _ => hc)
  · intro ht
    by_contra hc
    exact cannot (fun _ => hc) (fun e => (e ht).elim)

theorem digit_sum_double (n : ℕ) : (Nat.digits 2 (2*n)).sum = (Nat.digits 2 n).sum := by
  cases n with
  | zero => simp
  | succ k =>
    rw [show 2 * (k + 1) = 0 + 2 * (k + 1) by omega,
      Nat.digits_add 2 (by decide) 0 (k + 1) (by decide) (Or.inr (Nat.succ_ne_zero k))]
    simp

theorem digit_sum_double_add_one (n : ℕ) :
    (Nat.digits 2 (2*n+1)).sum = (Nat.digits 2 n).sum + 1 := by
  have hd := Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide))
  simpa [Nat.add_comm] using congrArg List.sum hd

theorem switches (n : ℕ) :
    thueMorse (8*n+2) ≠ thueMorse (8*n+3) ∧ thueMorse (8*n+3) ≠ thueMorse (8*n+4) := by
  have h2 : 8*n+2 = 2*(2*(2*n)+1) := by omega
  have h3 : 8*n+3 = 2*(2*(2*n)+1)+1 := by omega
  have h4 : 8*n+4 = 2*(2*(2*n+1)) := by omega
  simp only [thueMorse, h2, h3, h4, digit_sum_double, digit_sum_double_add_one]
  omega

/-- Two adjacent coprime transitions force a contradiction if a prime power is missing. -/
theorem prime_power_occurs (h : IsA258076 a) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∃ i, a i = p ^ e := by
  by_contra! miss
  obtain ⟨N, hN⟩ := missing_switch h (pow_pos hp.pos e) miss
  have cs := switches N
  have first := mt (hN (8*N+2) (by omega)).mp cs.1
  have second := mt (hN (8*N+3) (by omega)).mp cs.2
  have dp {v : ℕ} (hv : ¬ Nat.Coprime (p^e) v) : p ∣ v := by
    by_contra hn
    exact hv ((hp.coprime_iff_not_dvd.mpr hn).pow_left e)
  have adj := (h.2.2 (8*N+3) (by omega)).1.2.2.2
  rw [show 8*N+3-1 = 8*N+2 by omega] at adj
  have co := adj cs.1
  exact hp.not_dvd_one (co ▸ Nat.dvd_gcd (dp second) (dp first))

theorem double_switch (n : ℕ) : thueMorse (2*n) ≠ thueMorse (2*n+1) := by
  simp only [thueMorse, digit_sum_double, digit_sum_double_add_one]
  omega

theorem isolated_repeat (i : ℕ) (hi : thueMorse i = thueMorse (i+1)) :
    thueMorse (i+1) ≠ thueMorse (i+2) := by
  by_cases he : i % 2 = 0
  · obtain ⟨n, rfl⟩ : ∃ n, i = 2*n := ⟨i/2, by omega⟩
    exact (double_switch n hi).elim
  · obtain ⟨n, hn⟩ : ∃ n, i+1 = 2*n := ⟨(i+1)/2, by omega⟩
    simpa only [show i+2 = 2*n+1 by omega, hn] using double_switch n

theorem prime_divisor_at_change (h : IsA258076 a) {j p : ℕ} (hj : 2 ≤ j)
    (hc : thueMorse (j-1) ≠ thueMorse j) (hp : p.Prime) (hd : p ∣ a j)
    (fresh : ∀ l < j, a l ≠ p) : a j = p := by
  have step := h.2.2 j hj
  have co := step.1.2.2.2 hc
  have sp := step.2 (show p ∈ _ from ⟨hp.pos, fresh, fun he => (hc he).elim,
    fun _ => co.coprime_dvd_left hd⟩)
  exact le_antisymm sp (Nat.le_of_dvd step.1.1 hd)

/-- If an odd value were missing, a sufficiently large prime and its double would
both have to precede sharing transitions. Greediness makes these two terms consecutive. -/
theorem odd_occurs (h : IsA258076 a) {m : ℕ} (hm : Odd m) : ∃ i, a i = m := by
  have hmpos : 0 < m := by obtain ⟨u, hu⟩ := hm; omega
  by_contra! miss
  obtain ⟨N, rule⟩ := missing_switch h hmpos miss
  let bound := (Finset.range (N+2)).sup a
  obtain ⟨q, hq, qp⟩ := Nat.exists_infinite_primes (bound + m + 2)
  have qpos := qp.pos
  have qm : Nat.Coprime m q := by
    apply Nat.Coprime.symm
    apply qp.coprime_iff_not_dvd.mpr
    intro hd
    have := Nat.le_of_dvd hmpos hd
    omega
  have qm2 : Nat.Coprime m (2*q) := hm.coprime_two_right.mul_right qm
  have late {j : ℕ} (hj : q ≤ a j) : N+2 ≤ j := by
    by_contra! hn
    have sub : a j ≤ bound := Finset.le_sup (f := a) (Finset.mem_range.mpr hn)
    omega
  obtain ⟨i, hi⟩ : ∃ i, a i = q := by simpa using prime_power_occurs h qp 1
  have il := late (j := i) hi.ge
  have rep : thueMorse i = thueMorse (i+1) := (rule i (by omega)).mp (hi ▸ qm)
  have fresh : ∀ j < i+1, a j ≠ 2*q := by
    intro j hj hjq
    have jl := late (j := j) (by omega)
    have repj := (rule j (by omega)).mp (hjq ▸ qm2)
    have change : thueMorse (j-1) ≠ thueMorse j := by
      intro eq
      have bad := isolated_repeat (j-1)
      rw [show j-1+1=j by omega, show j-1+2=j+1 by omega] at bad
      exact bad eq repj
    have first : ∀ l < j, a l ≠ q := by
      intro l hl
      exact hi ▸ earlier_ne h (by omega : l < i)
    have hd : q ∣ a j := by rw [hjq]; exact dvd_mul_left _ _
    have tmp := prime_divisor_at_change h (by omega) change qp hd first
    have := qp.pos
    omega
  have step := h.2.2 (i+1) (by omega)
  simp only [Nat.add_sub_cancel] at step
  have qnc : ¬ Nat.Coprime (2*q) (a i) := by
    rw [hi, Nat.coprime_comm, qp.coprime_iff_not_dvd]
    exact not_not.mpr (dvd_mul_left _ _)
  have hu := step.2 (show 2*q ∈ _ from ⟨by positivity, fresh, fun _ => qnc,
    fun e => (e rep).elim⟩)
  have hd := step.1.2.2.1 rep
  rw [hi, Nat.coprime_comm, qp.coprime_iff_not_dvd, not_not] at hd
  have hne : a (i+1) ≠ q := by rw [← hi]; exact (earlier_ne h (Nat.lt_succ_self i)).symm
  have hv := step.1.1
  obtain ⟨t, ht⟩ := hd
  have tq : t = 2 := by
    by_cases h0 : t = 0
    · simp [h0] at ht; omega
    by_cases h1 : t = 1
    · simp [h1] at ht; omega
    have prod : q*t ≤ q*2 := by omega
    have := Nat.le_of_mul_le_mul_left prod qp.pos
    omega
  have val : a (i+1) = 2*q := by rw [ht,tq,Nat.mul_comm]
  have rep' := (rule (i+1) (by omega)).mp (val ▸ qm2)
  exact isolated_repeat i rep rep'

/-- The indicator of a sharing transition has a recurrence in blocks of four. -/
theorem repeat_four (i : ℕ) :
    (thueMorse (4*i+3) = thueMorse (4*i+4)) ↔ (thueMorse i = thueMorse (i+1)) := by
  rw [show 4*i+3 = 2*(2*i+1)+1 by omega, show 4*i+4 = 2*(2*(i+1)) by omega]
  simp only [thueMorse, digit_sum_double, digit_sum_double_add_one]
  omega

theorem repeat_block (i : ℕ) :
    thueMorse (4*i) ≠ thueMorse (4*i+1) ∧ thueMorse (4*i+1) = thueMorse (4*i+2) ∧
      thueMorse (4*i+2) ≠ thueMorse (4*i+3) := by
  have h0 : thueMorse (4*i) = (Nat.digits 2 i).sum % 2 := by
    rw [show 4*i = 2*(2*i) by omega, thueMorse, digit_sum_double, digit_sum_double]
  have h1 : thueMorse (4*i+1) = ((Nat.digits 2 i).sum+1) % 2 := by
    rw [show 4*i+1 = 2*(2*i)+1 by omega, thueMorse, digit_sum_double_add_one, digit_sum_double]
  have h2 : thueMorse (4*i+2) = ((Nat.digits 2 i).sum+1) % 2 := by
    rw [show 4*i+2 = 2*(2*i+1) by omega, thueMorse, digit_sum_double, digit_sum_double_add_one]
  have h3 : thueMorse (4*i+3) = ((Nat.digits 2 i).sum+1+1) % 2 := by
    rw [show 4*i+3 = 2*(2*i+1)+1 by omega, thueMorse, digit_sum_double_add_one, digit_sum_double_add_one]
  rw [h0,h1,h2,h3]
  omega

/-- If n < 4^e, three times the number of sharing
transitions in the prefix of length n is at most n plus e. -/
theorem scheduled_count (n e : ℕ) (h : n < 4^e) :
    3 * ((Finset.range n).filter (fun i => thueMorse i = thueMorse (i+1))).card ≤ n+e := by
  let S := fun j : ℕ => ((Finset.range j).filter (fun i => thueMorse i = thueMorse (i+1))).card
  change 3*S n ≤ n+e
  have step (i : ℕ) : S (i+1) = S i + if thueMorse i = thueMorse (i+1) then 1 else 0 := by
    simp only [S, Finset.range_add_one, Finset.filter_insert]
    split <;> simp_all
  have blocks (i : ℕ) : S (4*i) = i + S i := by
    induction i with
    | zero => simp [S]
    | succ i ih =>
      have b := repeat_block i
      have b0 := step (4*i)
      have b1 := step (4*i+1)
      have b2 := step (4*i+2)
      have b3 := step (4*i+3)
      rw [if_neg b.1] at b0
      rw [if_pos b.2.1] at b1
      change S (4*i+2) = S (4*i+1) + 1 at b1
      rw [if_neg b.2.2] at b2
      change S (4*i+3) = S (4*i+2) + 0 at b2
      change S (4*i+4) = S (4*i+3) + if thueMorse (4*i+3) = thueMorse (4*i+4) then 1 else 0 at b3
      simp only [repeat_four i] at b3
      rw [show 4*(i+1)=4*i+4 by omega, step i]
      omega
  induction e generalizing n with
  | zero =>
    have : n=0 := by simpa using h
    simp [this,S]
  | succ e ih =>
    let i := n/4
    have h4 : n < 4^e * 4 := by simpa [pow_succ] using h
    have hi := ih i (by dsimp [i]; omega)
    have b := repeat_block i
    have hn : n = 4*i ∨ n = 4*i+1 ∨ n = 4*i+2 ∨ n = 4*i+3 := by dsimp [i]; omega
    rcases hn with hn | hn | hn | hn
    · calc
        3*S n = 3*(i+S i) := congrArg (3*·) ((congrArg S hn).trans (blocks i))
        _ ≤ n+(e+1) := by omega
    · have b0 := step (4*i); rw [if_neg b.1, blocks] at b0
      have := congrArg S hn; omega
    · have b0 := step (4*i); rw [if_neg b.1, blocks] at b0
      have b1 := step (4*i+1); rw [if_pos b.2.1] at b1
      change S (4*i+2) = S (4*i+1) + 1 at b1
      have := congrArg S hn; omega
    · have b0 := step (4*i); rw [if_neg b.1, blocks] at b0
      have b1 := step (4*i+1); rw [if_pos b.2.1] at b1
      change S (4*i+2) = S (4*i+1) + 1 at b1
      have b2 := step (4*i+2); rw [if_neg b.2.2] at b2
      change S (4*i+3) = S (4*i+2) + 0 at b2
      have := congrArg S hn; omega

/-- Certify the first eight greedy choices by checking their finite candidate sets. -/
theorem starting_values (h : IsA258076 a) (i : ℕ) (hi : i < 8) :
    a i = [1,2,4,3,5,6,8,7].getD i 0 := by
  let b : ℕ → ℕ := fun k => [1,2,4,3,5,6,8,7].getD k 0
  change a i = b i
  have cert : ∀ j : Fin 8, 2 ≤ j.val →
      let ok (v : ℕ) := 0 < v ∧ (∀ k : Fin j.val, b k.val ≠ v) ∧
        (thueMorse (j.val-1) = thueMorse j.val ↔ ¬ Nat.Coprime v (b (j.val-1)))
      ok (b j.val) ∧ ∀ v : Fin (b j.val), ¬ ok v.val := by decide +kernel
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases i with _ | i
    · exact h.1
    rcases i with _ | i
    · exact h.2.1
    let j := i+2
    change a j = b j
    have hj : 2 ≤ j := by omega
    have old (k : ℕ) (hk : k < j) := ih k hk (by omega)
    have pred := old (j-1) (by omega)
    have good := (cert ⟨j,hi⟩ hj)
    have rule := h.2.2 j hj
    rw [pred] at rule
    apply le_antisymm
    · exact rule.2 ⟨good.1.1, fun k hk => old k hk ▸ good.1.2.1 ⟨k,hk⟩,
        good.1.2.2.mp, fun hn => by_contra fun hn' => hn (good.1.2.2.mpr hn')⟩
    · by_contra! hl
      apply good.2 ⟨a j,hl⟩
      exact ⟨rule.1.1, fun k => old k.val k.isLt ▸ rule.1.2.1 k.val k.isLt,
        ⟨rule.1.2.2.1, fun hn => by_contra fun he => hn (rule.1.2.2.2 he)⟩⟩

/-- A multiple of the preceding term above the prefix maximum and its successor
provide candidates for the two possible transitions. -/
theorem exponential_bound (h : IsA258076 a) (j : ℕ) : a j < 2^(j+1) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases j with _ | j
    · simp [h.1]
    rcases j with _ | j
    · simp [h.2.1]
    let n := j+1
    let M := 2^(n+1)-1
    let x := a n
    have npos : 0 < n := by omega
    have hx : 1 < x := by
      have ne := earlier_ne h npos
      rw [h.1] at ne
      have x0 : 0 < x := by
        by_cases hn : 2 ≤ n
        · exact (h.2.2 n hn).1.1
        · have : n=1 := by omega
          simp [x,this,h.2.1]
      change 1 ≠ x at ne
      omega
    have power : 0 < 2^(n+1) := by positivity
    have hm (k : ℕ) (hk : k ≤ n) : a k ≤ M := by
      have hk' := ih k (by omega)
      have inc : 2^(k+1) ≤ 2^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp [M]; omega
    have hxM : x ≤ M := hm n le_rfl
    let z := x * (M/x+1)
    have hz : M < z := by
      have := Nat.mod_add_div M x
      have := Nat.mod_lt M (by omega : 0<x)
      dsimp [z]; rw [Nat.mul_add_one]; omega
    have hzM : z ≤ M+x := by
      have := Nat.mod_add_div M x
      dsimp [z]; rw [Nat.mul_add_one]; omega
    have step := h.2.2 (n+1) (by omega)
    simp only [Nat.add_sub_cancel] at step
    change a (n+1) < 2^(n+1+1)
    rw [pow_succ]
    by_cases hs : thueMorse n = thueMorse (n+1)
    · have nc : ¬ Nat.Coprime z (a n) := by
        change ¬ Nat.Coprime (x*(M/x+1)) x
        simp [Nat.Coprime, show x ≠ 1 by omega]
      have small := step.2 (show z ∈ _ from ⟨by omega, fun k hk => by have := hm k (by omega); omega,
        fun _ => nc, fun hn => (hn hs).elim⟩)
      dsimp [M] at *; omega
    · have co : Nat.Coprime (z+1) (a n) := by
        change Nat.Coprime (x*(M/x+1)+1) x
        simp [Nat.coprime_comm]
      have small := step.2 (show z+1 ∈ _ from ⟨by omega, fun k hk => by have := hm k (by omega); omega,
        fun he => (hs he).elim, fun _ => co⟩)
      dsimp [M] at *; omega
theorem positive_terms (h : IsA258076 a) (i : ℕ) : 0 < a i := by
  rcases i with _ | _ | i
  · simp [h.1]
  · simp [h.2.1]
  · exact (h.2.2 (i+2) (by omega)).1.1

/-- While a prime is still absent as a divisor, a prefix cannot already contain
all multiples of r with multipliers from one through p minus one.
Write B for the indices of large terms, S for the sharing steps and V for the
small sharing steps. The interval available to small terms and the upper half
of the multiples together give 3 * B.card ≥ n + 1. The block count and the
early small sharing steps give 3 * B.card ≤ n. -/
theorem no_full_multiples (h : IsA258076 a) {p r n : ℕ} (hp : p.Prime) (hp7 : 8 < p)
    (hr : 2 ≤ r) (hn : 6 ≤ n) (absent : ∀ j ≤ n, ¬ p ∣ a j)
    (covered : ∀ t, 0 < t → t < p → ∃ j ≤ n, a j = r*t) : False := by
  classical
  let I := Finset.range n
  let S := I.filter (fun i => thueMorse i = thueMorse (i+1))
  let B := I.filter (fun i => p ≤ a (i+1))
  let V := S \ B
  have inj : Function.Injective (fun i => a (i+1)) :=
    (injective_terms h).comp (fun _ _ he => by omega)
  have small_change {i : ℕ} (hi : i < n) (ht : thueMorse i ≠ thueMorse (i+1)) : a (i+1) < p := by
    by_cases iz : i=0
    · simp [iz,h.2.1]; omega
    have step := h.2.2 (i+1) (by omega)
    simp only [Nat.add_sub_cancel] at step
    have le := step.2 (show p ∈ _ from ⟨hp.pos, fun j hj eq => absent j (by omega) (eq ▸ dvd_refl p),
      fun he => (ht he).elim, fun _ => hp.coprime_iff_not_dvd.mpr (absent i (by omega))⟩)
    have ne : a (i+1) ≠ p := fun eq => absent (i+1) (by omega) (eq ▸ dvd_refl p)
    omega
  -- Before p occurs as a divisor, every term at least p must enter at a sharing step.
  have bS : B ⊆ S := by
    intro i hi
    obtain ⟨hin, hbig⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hin, ?_⟩
    by_contra ht
    exact (small_change (Finset.mem_range.mp hin) ht).not_ge hbig
  have split : V.card + B.card = S.card := Finset.card_sdiff_add_card_eq_card bS
  -- Every term outside B fits in the interval from two up to p.
  have below : (I \ B).card ≤ p-2 := by
    have enc : (I \ B).card ≤ (Finset.Ico 2 p).card :=
      Finset.card_le_card_of_injOn (fun i => a (i+1)) (by
        intro i hi
        obtain ⟨hin, hnb⟩ := Finset.mem_sdiff.mp hi
        have hlt : a (i+1) < p := by
          by_contra! hb
          exact hnb (Finset.mem_filter.mpr ⟨hin,hb⟩)
        have hv := positive_terms h (i+1)
        have hne := earlier_ne h (Nat.zero_lt_succ i)
        rw [h.1] at hne
        change 1 ≠ a (i+1) at hne
        exact Finset.mem_Ico.mpr ⟨by change 2 ≤ a (i+1); omega,hlt⟩) inj.injOn
    simpa using enc
  have bI : B ⊆ I := Finset.filter_subset _ _
  have size := Finset.card_sdiff_add_card_eq_card bI
  have cI : I.card = n := Finset.card_range _
  have even_limit : B.card ≤ n/2 := by
    have par {i : ℕ} (hi : i ∈ B) : i%2=1 := by
      have rep := (Finset.mem_filter.mp (bS hi)).2
      by_contra hn'
      obtain ⟨k, rfl⟩ : ∃ k, i=2*k := ⟨i/2, by omega⟩
      exact double_switch k rep
    have enc : B.card ≤ (Finset.range (n/2)).card :=
      Finset.card_le_card_of_injOn (fun i => i/2) (by
        intro i hi
        have hm := par hi
        have il := Finset.mem_range.mp (bI hi)
        apply Finset.mem_range.mpr
        change i/2 < n/2
        omega) (by
          intro i hi j hj hij
          have := par hi
          have := par hj
          change i/2=j/2 at hij
          omega)
    simpa using enc
  let u := p/2
  have hpform : p=2*u+1 := by
    have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    dsimp [u]; omega
  -- The upper half of the multipliers gives distinct large terms.
  have cover : (Finset.range u).image (fun t => r*(u+1+t)) ⊆ B.image (fun i => a (i+1)) := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    have ht' := Finset.mem_range.mp ht
    obtain ⟨j,hjn,hj⟩ := covered (u+1+t) (by omega) (by omega)
    have mul := Nat.mul_le_mul_right (u+1+t) hr
    have jpos : 0 < j := by
      by_contra! hz
      have : j=0 := by omega
      rw [this,h.1] at hj
      omega
    have sub : j-1+1=j := by omega
    refine Finset.mem_image.mpr ⟨j-1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
    · rw [sub,hj]; omega
    · rw [sub,hj]
  have cinj : Function.Injective (fun t : ℕ => r*(u+1+t)) := by
    intro t w he
    have he' := Nat.eq_of_mul_eq_mul_left (by omega : 0<r) he
    omega
  have many := (Finset.card_le_card cover).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ cinj, Finset.card_range] at many
  have v2 : 2 ≤ V.card := by
    have sub : ({1,5} : Finset ℕ) ⊆ V := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide⟩,?_⟩
        intro hb
        have big := (Finset.mem_filter.mp hb).2
        have eq := starting_values h 2 (by decide)
        change a 2 = 4 at eq
        change p ≤ a 2 at big
        omega
      · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by decide⟩,?_⟩
        intro hb
        have big := (Finset.mem_filter.mp hb).2
        have eq := starting_values h 6 (by decide)
        change a 6 = 8 at eq
        change p ≤ a 6 at big
        omega
    simpa using Finset.card_le_card sub
  -- Early forced sharing transitions use small terms. Their number absorbs
  -- the logarithmic error in the count of all sharing transitions.
  have nbound : n < 4^(3*V.card) := by
    by_contra! far
    have scale : (2:ℕ)^(4*V.card+4) ≤ 4^(3*V.card) := by
      rw [show (4:ℕ)=2^2 by decide, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have nsmall : n < 2*p := by omega
    have subset : (Finset.range (V.card+1)).image (fun t => 4*t+1) ⊆ V := by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
      have tv := Finset.mem_range.mp ht
      have idxbound : 4*t+1 < n := by
        have : 4*t+1 < 2^(4*t+1) := Nat.lt_two_pow_self
        have inc : 2^(4*t+1) ≤ 2^(4*V.card+4) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr idxbound, (repeat_block t).2.1⟩, ?_⟩
      intro hb
      have large := (Finset.mem_filter.mp hb).2
      have val := exponential_bound h (4*t+2)
      have inc : 2^(4*t+2+1) ≤ 2^(4*V.card+3) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [show 4*V.card+4=4*V.card+3+1 by omega, pow_succ] at scale
      change p ≤ a (4*t+2) at large
      omega
    have enc := Finset.card_le_card subset
    have fi : Function.Injective (fun t : ℕ => 4*t+1) := by
      intro i j he
      change 4*i+1 = 4*j+1 at he
      omega
    rw [Finset.card_image_of_injective _ fi, Finset.card_range] at enc
    omega
  have count : 3*S.card ≤ n+3*V.card := scheduled_count n (3*V.card) nbound
  omega

/-- A prime is the first of its multiples to occur. -/
theorem first_multiple (h : IsA258076 a) {p : ℕ} (hp : p.Prime) (j : ℕ) (hd : p ∣ a j) :
    ∃ i ≤ j, a i = p := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let b := fun k => [1,2,4,3,5,6,8,7].getD k 0
    have start (i : Fin 8) : a i.val = b i.val := starting_values h _ i.isLt
    by_cases small : j < 8
    · let k : Fin 8 := ⟨j,small⟩
      have pre : a j = b k.val := start k
      have lim : ∀ t : Fin 8, b t.val ≤ 8 := by decide +kernel
      have pk : p < 9 := by
        have := Nat.le_of_dvd (positive_terms h j) hd
        have le := lim k
        omega
      have cert : ∀ t : Fin 8, ∀ q : Fin 9, q.val.Prime → q.val ∣ b t.val →
          ∃ i : Fin 8, i.val ≤ t.val ∧ b i.val = q.val := by decide +kernel
      obtain ⟨i,il,eq⟩ := cert k ⟨p,pk⟩ hp (pre ▸ hd)
      exact ⟨i.val,il,(start i).trans eq⟩
    by_cases low : p ≤ 8
    · have cert : ∀ q : Fin 9, q.val.Prime → ∃ i : Fin 8, b i.val = q.val := by decide +kernel
      obtain ⟨i,eq⟩ := cert ⟨p,by omega⟩ hp
      exact ⟨i.val, by have := i.isLt; omega,(start i).trans eq⟩
    by_cases prev : ∃ l < j, p ∣ a l
    · obtain ⟨l,lj,ld⟩ := prev
      obtain ⟨i,il,eq⟩ := ih l lj ld
      exact ⟨i, by omega, eq⟩
    push Not at prev
    have fresh : ∀ l < j, a l ≠ p := fun l hl eq => prev l hl (eq ▸ dvd_refl p)
    have j2 : 2 ≤ j := by omega
    by_cases change : thueMorse (j-1) ≠ thueMorse j
    · exact ⟨j,le_rfl,prime_divisor_at_change h j2 change hp hd fresh⟩
    have rep := not_not.mp change
    have step := h.2.2 j j2
    obtain ⟨r,hr,ry,rx⟩ := Nat.Prime.not_coprime_iff_dvd.mp (step.1.2.2.1 rep)
    have rp : r ≠ p := fun eq => prev (j-1) (by omega) (eq ▸ rx)
    have div := Nat.Prime.dvd_mul_of_dvd_ne rp hr hp ry hd
    have large := Nat.le_of_dvd (positive_terms h j) div
    exfalso
    apply no_full_multiples h hp (by omega) hr.two_le (show 6 ≤ j-1 by omega)
      (fun i hi => prev i (by omega))
    intro t ht tp
    by_contra! earlier
    have co : ¬ Nat.Coprime (r*t) (a (j-1)) :=
      Nat.Prime.not_coprime_iff_dvd.mpr ⟨r,hr,dvd_mul_right r t,rx⟩
    have bound := step.2 (show r*t ∈ _ from ⟨Nat.mul_pos hr.pos ht,
      fun i hi => earlier i (by omega), fun _ => co, fun e => (e rep).elim⟩)
    exact (Nat.mul_lt_mul_of_pos_left tp hr.pos).not_ge (large.trans bound)

/-- At the insertion of a prime, each smaller unused prime would be eligible. -/
theorem primes_in_order (h : IsA258076 a) {i j : ℕ} (ij : i < j) (qi : (a i).Prime)
    (pj : (a j).Prime) : a i < a j := by
  have diff := earlier_ne h ij
  by_cases base : i < 2
  · rcases i with _ | i
    · rw [h.1] at qi; exact (Nat.not_prime_one qi).elim
    · have iz : i=0 := by omega
      subst i
      rw [h.2.1] at diff ⊢
      have := pj.two_le
      omega
  have step := h.2.2 i (by omega)
  have nq : ¬ a i ∣ a (i-1) := by
    intro hd
    obtain ⟨k, ki, eq⟩ := first_multiple h qi (i-1) hd
    exact earlier_ne h (by omega : k < i) eq
  have np : ¬ a j ∣ a (i-1) := by
    intro hd
    obtain ⟨k, ki, eq⟩ := first_multiple h pj (i-1) hd
    exact earlier_ne h (by omega : k < j) eq
  have change : thueMorse (i-1) ≠ thueMorse i := by
    intro hr
    exact step.1.2.2.1 hr (qi.coprime_iff_not_dvd.mpr nq)
  have le := step.2 (show a j ∈ _ from ⟨pj.pos,fun k hk => earlier_ne h (by omega),
    fun e => (change e).elim,fun _ => pj.coprime_iff_not_dvd.mpr np⟩)
  exact lt_of_le_of_ne le diff

/-- Any two missing positive values have exactly the same prime divisors. To test a
prime, look at a power large enough to occur after both missing values constrain the rule. -/
theorem missing_prime_divisors (h : IsA258076 a) {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hm' : ∀ i, a i ≠ m) (hk' : ∀ i, a i ≠ k) {p : ℕ} (hp : p.Prime) :
    p ∣ m ↔ p ∣ k := by
  obtain ⟨M, mstep⟩ := missing_switch h hm hm'
  obtain ⟨K, kstep⟩ := missing_switch h hk hk'
  let limit := (Finset.range (max M K)).sup a
  obtain ⟨i, value⟩ := prime_power_occurs h hp (limit+1)
  have high : limit+1 < p^(limit+1) := Nat.lt_pow_self hp.one_lt
  have late : max M K ≤ i := by
    by_contra! hi
    have bound : a i ≤ limit := Finset.le_sup (f := a) (Finset.mem_range.mpr hi)
    omega
  have same := (mstep i (le_trans (le_max_left _ _) late)).trans
    (kstep i (le_trans (le_max_right _ _) late)).symm
  rw [value] at same
  have test (v : ℕ) : Nat.Coprime v (p^(limit+1)) ↔ ¬ p ∣ v := by
    constructor
    · intro co
      exact hp.coprime_iff_not_dvd.mp (co.coprime_dvd_right (dvd_pow_self p (by omega))).symm
    · intro nd
      exact (hp.coprime_iff_not_dvd.mpr nd).symm.pow_right _
  exact not_iff_not.mp ((test m).symm.trans (same.trans (test k)))

/-- Removing a prime factor from a squarefree term preserves occurrence when the
remaining factor is even. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsA258076 a → ∀ r p : ℕ,
  2 ∣ r → Squarefree r → p.Prime → ¬ p ∣ r →
  (∃ i, a i = r*p) → ∃ j, a j = r

/-- The square of each occurring even term occurs. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsA258076 a → ∀ i, 2 ∣ a i → ∃ j, a j = (a i)^2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258076.main := by
  intro remove square a h
  refine ⟨⟨injective_terms h, ?_⟩, fun i j hij => primes_in_order h hij⟩
  intro m hm
  by_cases even : 2 ∣ m
  · by_contra! miss
    let r := UniqueFactorizationMonoid.radical m
    have rm : r ∣ m := UniqueFactorizationMonoid.radical_dvd_self
    have er : 2 ∣ r := (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible
      (Nat.prime_iff.mp Nat.prime_two).irreducible hm.ne').mpr even
    obtain ⟨q, large, prime⟩ := Nat.exists_infinite_primes (m+1)
    have qnd : ¬ q ∣ m := fun d => by have := Nat.le_of_dvd hm d; omega
    have multiple : ∃ i, a i = r*q := by
      by_contra! mq
      have pos : 0 < r*q := Nat.mul_pos (Nat.radical_pos m) prime.pos
      exact qnd ((missing_prime_divisors h hm pos miss mq prime).mpr (dvd_mul_left _ _))
    obtain ⟨s, seed⟩ := remove a h r q er UniqueFactorizationMonoid.squarefree_radical
      prime (fun d => qnd (d.trans rm)) multiple
    have grow (B : ℕ) : ∃ i, B < a i ∧ 2 ∣ a i ∧
        ∀ z, Nat.Coprime (a i) z ↔ Nat.Coprime r z := by
      induction B with
      | zero => exact ⟨s,seed ▸ Nat.radical_pos m,seed ▸ er,fun z => by rw [seed]⟩
      | succ B ih =>
        obtain ⟨i, bound, parity, same⟩ := ih
        obtain ⟨j, val⟩ := square a h i parity
        have two := Nat.le_of_dvd (positive_terms h i) parity
        have more : a i < (a i)^2 := by nlinarith
        refine ⟨j, by omega, val ▸ parity.trans (dvd_pow_self _ (by decide : 2 ≠ 0)), ?_⟩
        intro z
        rw [val]
        exact Iff.trans ⟨fun c => c.coprime_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)),
          fun c => c.pow_left 2⟩ (same z)
    obtain ⟨i, bound, _, same⟩ := grow (m+2)
    have late : 2 ≤ i := by
      by_contra! early
      interval_cases i
      · rw [h.1] at bound; omega
      · rw [h.2.1] at bound; omega
    have rule := h.2.2 i late
    have co (z : ℕ) : Nat.Coprime (a i) z ↔ Nat.Coprime m z :=
      (same z).trans ⟨fun c => (c.pow_left m).coprime_dvd_left (Nat.dvd_radical_pow_self hm.ne'),
        fun c => c.coprime_dvd_left rm⟩
    have lower := rule.2 (show m ∈ _ from ⟨hm,fun j _ => miss j,
      fun e c => rule.1.2.2.1 e ((co _).mpr c), fun e => (co _).mp (rule.1.2.2.2 e)⟩)
    omega
  · exact odd_occurs h (Nat.not_even_iff_odd.mp (fun e => even (even_iff_two_dvd.mp e)))

end OMA.R_oeis_a258076_R1
