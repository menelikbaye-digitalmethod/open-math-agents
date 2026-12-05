import OMAStatements.S_oeis_a347313
import Mathlib

-- Credit: @jsnider3

namespace OMAproof
open OMA.S_oeis_a347313 Filter

noncomputable abbrev x (n : ℕ) := (aux n).1
noncomputable abbrev used (n : ℕ) := (aux n).2
noncomputable abbrev j (n : ℕ) := x n + 1
def OK (n k : ℕ) := 0 < k ∧ k ∉ used n ∧ k ≠ j n ∧ Nat.gcd k (j n) ≠ 1

lemma common {p k b : ℕ} (hp : 1 < p) (hk : p ∣ k) (hb : p ∣ b) : Nat.gcd k b ≠ 1 := by
  intro h
  have := Nat.dvd_gcd hk hb
  rw [h, Nat.dvd_one] at this
  omega

lemma step (n : ℕ) (h : 1 < j n) : IsLeast {k | OK n k} (x (n+1)) := by
  let t := (used n).sup id + 2
  have ht : 1 < t := by dsimp [t]; omega
  have hb : (used n).sup id < j n * t := by
    have := Nat.le_mul_of_pos_left t (by omega : 0 < j n)
    dsimp [t] at *; omega
  have hn : j n * t ∉ used n := fun hm => (not_le_of_gt hb) (Finset.le_sup (f := id) hm)
  have hx : OK n (j n * t) := by
    refine ⟨by positivity, hn, ?_, common h (dvd_mul_right ..) (dvd_refl _)⟩
    nlinarith
  exact ⟨Nat.sInf_mem ⟨_, hx⟩, fun _ hk => Nat.sInf_le hk⟩

lemma pos (n : ℕ) : 0 < x n := by
  induction n with
  | zero => decide
  | succ n ih => exact (step n (by change 1 < x n + 1; omega)).1.1

lemma choice (n : ℕ) : IsLeast {k | OK n k} (x (n+1)) :=
  step n (by have := pos n; change 1 < x n + 1; omega)

lemma mem_used (n k : ℕ) : k ∈ used n ↔ ∃ i ≤ n, x i = k := by
  induction n with
  | zero => simp [used, x, aux, eq_comm]
  | succ n ih =>
    change k ∈ insert (x (n+1)) (used n) ↔ _
    rw [Finset.mem_insert, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨_, le_rfl, rfl⟩
      · exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases e : i = n+1
      · exact Or.inl (congrArg x e)
      · exact Or.inr ⟨i, by omega, rfl⟩

lemma inj : Function.Injective x := by
  have h : ∀ i k, i < k → x i ≠ x k := by
    intro i k hik e
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact (choice l).1.2.1 ((mem_used ..).2 ⟨i, by omega, e⟩)
  intro i k e
  rcases lt_trichotomy i k with hl | he | hg
  · exact (h i k hl e).elim
  · exact he
  · exact (h k i hg e.symm).elim

lemma grows : Tendsto x atTop atTop := by
  simpa only [Nat.cofinite_eq_atTop] using inj.tendsto_cofinite

lemma large (b : ℕ) : ∀ᶠ n in atTop, b < x n := grows.eventually_gt_atTop b

lemma eligible {m : ℕ} (hm : 0 < m) (h : ∃ᶠ n in atTop, Nat.gcd m (j n) ≠ 1) :
    ∃ i, x i = m := by
  by_contra! hn
  obtain ⟨n, ⟨hg, hb⟩, hc⟩ := ((h.and_eventually (large m)).and_eventually
    ((tendsto_add_atTop_nat 1).eventually (large m))).exists
  have hOK : OK n m := ⟨hm, fun he => by
    obtain ⟨i, _, hi⟩ := (mem_used ..).1 he
    exact hn i hi, by change m ≠ x n + 1; omega, hg⟩
  exact (not_le_of_gt hc) ((choice n).2 hOK)

lemma freq_multiple {p : ℕ} (hp : 1 < p) (h : ∃ᶠ n in atTop, p ∣ j n)
    {m : ℕ} (hm : 0 < m) (hd : p ∣ m) : ∃ i, x i = m :=
  eligible hm (h.mono fun _ ht => common hp hd ht)

lemma odd_unbounded (B : ℕ) : ∃ i, B < x i ∧ Odd (x i) := by
  by_contra! bound
  have fresh {k n : ℕ} (hk : Odd k) (hb : B < k) : k ∉ used n := by
    intro he
    obtain ⟨i, _, rfl⟩ := (mem_used ..).1 he
    exact bound i hb hk
  have avoid (p : ℕ) (hp : 1 < p) (ho : Odd p) :
      ∀ᶠ n in atTop, ¬ p ∣ j n := by
    by_contra! hf
    let m := p * (2*B+1)
    have hgt : B < m := by dsimp [m]; nlinarith
    obtain ⟨i, hi⟩ := freq_multiple hp hf (by omega : 0 < m) (dvd_mul_right p _)
    have hh : Odd m := ho.mul ⟨B, rfl⟩
    exact bound i (hi ▸ hgt) (hi ▸ hh)
  have small : ∀ᶠ n in atTop, ∀ p ∈ Finset.range (B+1), 1 < p → Odd p → ¬ p ∣ j n := by
    apply (eventually_all_finset _).2
    intro p _
    by_cases h : 1 < p ∧ Odd p
    · exact (avoid p h.1 h.2).mono fun _ ht _ _ => ht
    · exact Eventually.of_forall fun _ hp ho => (h ⟨hp, ho⟩).elim
  have tail : ∀ᶠ n in atTop, (j n).Prime ∧ j (n+1) = 2*j n+1 := by
    filter_upwards [small, large (B+2), (tendsto_add_atTop_nat 1).eventually (large B)]
      with n hs hx hy
    have he := bound n (by omega)
    have he' := bound (n+1) hy
    have hj : Odd (j n) := by simp only [Nat.odd_iff] at he ⊢; change (x n + 1) % 2 = 1; omega
    have hjg : B+2 < j n := by change _ < x n + 1; omega
    let p := (j n).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hd : p ∣ j n := Nat.minFac_dvd _
    have ho : Odd p := hj.of_dvd_nat hd
    have hpB : B < p := by
      by_contra! h
      exact hs p (Finset.mem_range.mpr (by omega)) hp.one_lt ho hd
    obtain ⟨hpos, _, hne, hg⟩ := (choice n).1
    have hprime : p = j n := by
      by_contra h
      have hle := (choice n).2 (show OK n p from ⟨hp.pos, fresh ho hpB, h, common hp.one_lt (dvd_refl _) hd⟩)
      let g := Nat.gcd (x (n+1)) (j n)
      have hgp : 0 < g := Nat.gcd_pos_of_pos_left _ hpos
      have hgl : 2 ≤ g := by change g ≠ 1 at hg; omega
      have h1 : p ≤ g := Nat.minFac_le_of_dvd hgl (Nat.gcd_dvd_right ..)
      have h2 : g ≤ x (n+1) := Nat.le_of_dvd hpos (Nat.gcd_dvd_left ..)
      have eq : x (n+1) = p := by omega
      exact he' (eq ▸ ho)
    have hjp : (j n).Prime := hprime ▸ hp
    have hc : OK n (3*j n) := ⟨by omega, fresh ((by decide : Odd 3).mul hj) (by omega),
      by omega, common hjp.one_lt (dvd_mul_left ..) (dvd_refl _)⟩
    have hle := (choice n).2 hc
    have hdvd : j n ∣ x (n+1) := hjp.dvd_iff_not_coprime.2 (by
      change Nat.gcd (j n) (x (n+1)) ≠ 1
      rwa [Nat.gcd_comm])
    obtain ⟨c, hc'⟩ := hdvd
    have hc3 : c ≤ 3 := by nlinarith
    refine ⟨hjp, ?_⟩
    have hc0 : c ≠ 0 := by intro h; simp [h] at hc'; omega
    have hc1 : c ≠ 1 := by intro h; simp [h] at hc'; exact hne hc'
    have hcodd : c ≠ 3 := by
      intro h
      exact he' (hc' ▸ (h ▸ hj.mul (by decide : Odd 3)))
    have : c = 2 := by omega
    change x (n+1)+1 = _
    rw [hc', this, Nat.mul_comm]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tail.and (large 2))
  have hN' (n : ℕ) (hn : N ≤ n) := (hN n hn).1
  let q := j N
  have hq : q.Prime := (hN' N le_rfl).1
  have form (t : ℕ) : j (N+t)+1 = 2^t*(q+1) := by
    induction t with
    | zero => simp [q]
    | succ t ih =>
      change j ((N+t)+1)+1 = _
      rw [(hN' (N+t) (by omega)).2, pow_succ]
      nlinarith
  have big : 2 < q := by
    have := (hN N le_rfl).2
    change 2 < x N + 1
    omega
  let t := q-1
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hq
    (show Nat.Coprime 2 q from Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hd
      rcases (Nat.dvd_prime hq).mp hd with h | h <;> omega))
  have hmod : j (N+t)+1 ≡ 0+1 [MOD q] := by
    rw [form]
    simpa using hf.mul ((Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)).add_right 1)
  have hd := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 hmod)
  have lt : q < j (N+t) := by
    have ht : 0 < t := by dsimp [t]; omega
    have hh : 1 < (2:ℕ)^t := one_lt_pow₀ (by decide) (by omega)
    have := form t
    nlinarith
  rcases (Nat.dvd_prime (hN' (N+t) (by omega)).1).mp hd with h | h <;> omega

lemma even_hits {m : ℕ} (hm : 0 < m) (he : 2 ∣ m) : ∃ i, x i = m := by
  apply freq_multiple (p := 2) (by decide) _ hm he
  apply frequently_atTop.2
  intro n
  obtain ⟨i, hi, ho⟩ := odd_unbounded ((used n).sup id)
  refine ⟨i, ?_, ?_⟩
  · by_contra! h
    have hu := (mem_used n (x i)).2 ⟨i, by omega, rfl⟩
    exact (not_le_of_gt hi) (Finset.le_sup (f := id) hu)
  · change 2 ∣ x i + 1
    obtain ⟨k, hk⟩ := ho
    exact ⟨k+1, by omega⟩

lemma hits (m : ℕ) (hm : 0 < m) : ∃ i, x i = m := by
  by_cases h : m = 1
  · exact ⟨0, by subst m; rfl⟩
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime h
  by_cases h2 : p = 2
  · exact even_hits hm (h2 ▸ Nat.minFac_dvd m)
  apply freq_multiple hp.one_lt _ hm (Nat.minFac_dvd m)
  apply frequently_atTop.2
  intro n
  let b := (used n).sup id
  let v := p*(2*b+1)-1
  have ho := hp.odd_of_ne_two h2
  have hv : v+1 = p*(2*b+1) := by have := hp.pos; dsimp [v]; apply Nat.sub_add_cancel; nlinarith
  have hev : 2 ∣ v := by
    have hh := ho.mul (show Odd (2*b+1) from ⟨b,rfl⟩)
    rw [← hv, Nat.odd_iff] at hh
    omega
  have gt : b < v := by have := hp.two_le; nlinarith
  obtain ⟨i, hi⟩ := even_hits (by omega : 0 < v) hev
  refine ⟨i, ?_, ?_⟩
  · by_contra! hl
    have hu := (mem_used n v).2 ⟨i, by omega, hi⟩
    exact (not_le_of_gt gt) (Finset.le_sup (f := id) hu)
  · change p ∣ x i + 1
    rw [hi, hv]
    exact dvd_mul_right ..

end OMAproof

theorem OMA.solution : type_of% @OMA.S_oeis_a347313.main := by
  have H (m : ℕ) (hm : 0 < m) : ∃ n ≥ 1, OMA.S_oeis_a347313.a n = m := by
    obtain ⟨i, hi⟩ := OMAproof.hits m hm
    exact ⟨i+1, by omega, hi⟩
  exact ⟨fun p hp => H p hp.pos, H⟩
