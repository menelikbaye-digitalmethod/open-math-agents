import OMAStatements.S_oeis_a256618

namespace OMA.S_oeis_a256618

private lemma list_bound (l : List ℕ) : ∃ B, ∀ x ∈ l, x ≤ B := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max a B, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact (hB x hx).trans (le_max_right _ _)

private lemma gcd_gt_one {p x y : ℕ} (hp : 1 < p) (hx0 : 0 < x)
    (hx : p ∣ x) (hy : p ∣ y) : 1 < Nat.gcd x y :=
  hp.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hx0) (Nat.dvd_gcd hx hy))

private lemma next_spec (l : List ℕ) (h : 1 < l.getD 1 0) :
    0 < next l ∧ next l ∉ l ∧ 1 < Nat.gcd (next l) (l.getD 1 0) := by
  obtain ⟨B, hB⟩ := list_bound l
  change next l ∈ {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getD 1 0)}
  apply Nat.sInf_mem
  let a := l.getD 1 0
  have hbig : B < a * (B + 1) := by
    have := Nat.mul_le_mul_right (B + 1) (show 1 ≤ a from by omega)
    simp only [one_mul] at this
    omega
  have ha : 0 < a * (B + 1) := by omega
  exact ⟨a * (B + 1), ha, fun hm => (not_le_of_gt hbig) (hB _ hm),
    gcd_gt_one h ha (dvd_mul_right a _) dvd_rfl⟩

private lemma terms_front (k : ℕ) :
    1 < (terms k).getD 0 0 ∧ 1 < (terms k).getD 1 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hp, _, hg⟩ := next_spec (terms k) ih.2
    have hd := Nat.le_of_dvd hp (Nat.gcd_dvd_left (next (terms k)) ((terms k).getD 1 0))
    exact ⟨lt_of_lt_of_le hg hd, ih.1⟩

private lemma terms_length (k : ℕ) : (terms k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private lemma terms_nodup (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero => decide
  | succ k ih => exact List.nodup_cons.mpr ⟨(next_spec _ (terms_front k).2).2.1, ih⟩

private lemma terms_pos {k x : ℕ} (hx : x ∈ terms k) : 0 < x := by
  induction k with
  | zero => simp [terms] at hx; omega
  | succ k ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (next_spec _ (terms_front k).2).1
    · exact ih hx

private noncomputable def f (i : ℕ) : ℕ := A121217 (i + 1)

private lemma f_eq_getD {k i : ℕ} (hi : i < k + 3) :
    (terms k).reverse.getD i 0 = f i := by
  have stable (a b : ℕ) (hab : a ≤ b) (hia : i < a + 3) :
      (terms b).reverse.getD i 0 = (terms a).reverse.getD i 0 := by
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b hab ih =>
      rw [terms, List.reverse_cons, List.getD_append, ih]
      rw [List.length_reverse, terms_length]
      omega
  have hf : f i = (terms i).reverse.getD i 0 := by simp [f, A121217]
  rw [hf]
  rcases le_total k i with h | h
  · exact (stable k i h hi).symm
  · exact stable i k h (by omega)

private lemma mem_terms {k x : ℕ} : x ∈ terms k ↔ ∃ i < k + 3, f i = x := by
  rw [← List.mem_reverse, List.mem_iff_getElem]
  have hl : (terms k).reverse.length = k + 3 := by simp [terms_length]
  constructor
  · rintro ⟨i, hi, hix⟩
    refine ⟨i, by omega, ?_⟩
    rw [← f_eq_getD (k := k) (by omega : i < k + 3), List.getD_eq_getElem _ _ hi]
    exact hix
  · rintro ⟨i, hi, hix⟩
    have hi' : i < (terms k).reverse.length := by omega
    refine ⟨i, hi', ?_⟩
    rwa [← List.getD_eq_getElem _ 0 hi', f_eq_getD hi]

private lemma f_injective : Function.Injective f := by
  intro i j h
  let k := max i j
  have hi : i < k + 3 := by have := le_max_left i j; omega
  have hj : j < k + 3 := by have := le_max_right i j; omega
  have hi' : i < (terms k).reverse.length := by simpa [terms_length]
  have hj' : j < (terms k).reverse.length := by simpa [terms_length]
  have hn : (terms k).reverse.Nodup := List.nodup_reverse.mpr (terms_nodup k)
  apply (hn.getElem_inj_iff (hi := hi') (hj := hj')).mp
  rwa [← List.getD_eq_getElem _ 0 hi', ← List.getD_eq_getElem _ 0 hj',
    f_eq_getD hi, f_eq_getD hj]

private lemma f_pos (i : ℕ) : 0 < f i :=
  terms_pos (mem_terms.mpr ⟨i, by omega, rfl⟩ : f i ∈ terms i)

private lemma f_step (i : ℕ) : f (i + 3) = next (terms i) := by
  rw [← f_eq_getD (k := i + 1) (by omega : i + 3 < i + 1 + 3)]
  rw [terms, List.reverse_cons, List.getD_append_right]
  · simp [terms_length]
  · simp [terms_length]

private lemma f_two_back (i : ℕ) : (terms i).getD 1 0 = f (i + 1) := by
  rw [← f_eq_getD (k := i) (by omega : i + 1 < i + 3),
    List.getD_reverse _ (by rw [terms_length]; omega), terms_length]
  congr 1
  omega

private lemma f_gcd (i : ℕ) : 1 < Nat.gcd (f (i + 3)) (f (i + 1)) := by
  rw [f_step, ← f_two_back]
  exact (next_spec _ (terms_front i).2).2.2

private lemma f_le (i m : ℕ) (hm : 0 < m) (hu : ∀ j, f j ≠ m)
    (hg : 1 < Nat.gcd m (f (i + 1))) : f (i + 3) ≤ m := by
  rw [f_step]
  apply Nat.sInf_le
  exact ⟨hm, fun h => by obtain ⟨j, _, hj⟩ := mem_terms.mp h; exact hu j hj,
    by rwa [f_two_back]⟩

private lemma small_values (m : ℕ) : ∃ N, ∀ i, f i ≤ m → i ≤ N := by
  have hf : (f ⁻¹' Set.Iic m).Finite :=
    (Set.finite_Iic m).preimage f_injective.injOn
  exact hf.bddAbove

-- An omitted multiple of p bounds the indices where p can divide a term.
private lemma divisor_bound {p m : ℕ} (hp : 1 < p) (hm : 0 < m) (hd : p ∣ m)
    (hu : ∀ j, f j ≠ m) : ∃ N, ∀ j, p ∣ f j → j ≤ N := by
  obtain ⟨N, hN⟩ := small_values m
  refine ⟨N, ?_⟩
  intro j hj
  by_cases h : j = 0
  · omega
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hb := hN (i + 3) (f_le i m hm hu (gcd_gt_one hp hm hd hj))
  omega

private lemma prefix_bound (N : ℕ) : ∃ B, ∀ j ≤ N, f j ≤ B := by
  obtain ⟨B, hB⟩ := (Set.finite_Iic N).image f |>.bddAbove
  exact ⟨B, fun j hj => hB ⟨j, hj, rfl⟩⟩

private lemma large_even_multiple (p B : ℕ) (hp : 0 < p) :
    ∃ m > B, 2 ∣ m ∧ p ∣ m := by
  refine ⟨p * (2 * (B + 1)), ?_, ⟨p * (B + 1), by ac_rfl⟩, dvd_mul_right p _⟩
  have hb := Nat.mul_le_mul_right (2 * (B + 1)) (show 1 ≤ p from hp)
  simp only [one_mul] at hb
  omega

private lemma even_indices_unbounded (N : ℕ) : ∃ j > N, 2 ∣ f j := by
  by_contra! h
  obtain ⟨B, hB⟩ := prefix_bound N
  have he : ∀ m, B < m → 2 ∣ m → ∀ j, f j ≠ m := by
    intro m hm hd j hj
    have hjN : j ≤ N := by
      by_contra! hjN
      exact h j hjN (hj ▸ hd)
    have hb := hB j hjN
    omega
  have hpBound (p : ℕ) (hp : 1 < p) : ∃ M, ∀ j, p ∣ f j → j ≤ M := by
    obtain ⟨m, hbig, heven, hdvd⟩ := large_even_multiple p B (by omega)
    exact divisor_bound hp (by omega) hdvd (he m hbig heven)
  have hSmall (b : ℕ) : ∃ M, ∀ p ≤ b, 1 < p → ∀ j, p ∣ f j → j ≤ M := by
    induction b with
    | zero => exact ⟨0, by omega⟩
    | succ b ih =>
      obtain ⟨M, hM⟩ := ih
      by_cases hb : 1 < b + 1
      · obtain ⟨K, hK⟩ := hpBound (b + 1) hb
        refine ⟨max M K, ?_⟩
        intro p hp hp' j hj
        by_cases e : p = b + 1
        · subst p
          exact (hK j hj).trans (le_max_right _ _)
        · exact (hM p (by omega) hp' j hj).trans (le_max_left _ _)
      · exact ⟨M, by omega⟩
  obtain ⟨M, hM⟩ := hSmall B
  have prime_late (i : ℕ) (hi : max M N < i + 1) : Nat.Prime (f (i + 3)) := by
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show _ ≠ 1 from ne_of_gt (f_gcd i))
    have hd₁ := hd.trans (Nat.gcd_dvd_left (f (i + 3)) (f (i + 1)))
    have hd₂ := hd.trans (Nat.gcd_dvd_right (f (i + 3)) (f (i + 1)))
    have hpB : B < p := by
      by_contra! hb
      have hj := hM p hb hp.one_lt _ hd₂
      have := le_max_left M N
      omega
    have hodd : ¬ 2 ∣ f (i + 3) := by
      apply h
      have := le_max_right M N
      omega
    have h2p : 0 < 2 * p := by have := hp.one_lt; omega
    have hle := f_le i (2 * p) h2p
      (he _ (by omega) (dvd_mul_right 2 p))
      (gcd_gt_one hp.one_lt h2p (dvd_mul_left p 2) hd₂)
    obtain ⟨q, hq⟩ := hd₁
    have hqle : q ≤ 2 := by
      rw [hq, Nat.mul_comm 2 p] at hle
      exact Nat.le_of_mul_le_mul_left hle hp.pos
    have hq0 : q ≠ 0 := by
      intro e
      have hf := f_pos (i + 3)
      simp [e] at hq
      omega
    have hq2 : q ≠ 2 := fun e => hodd (by rw [hq, e]; exact dvd_mul_left 2 p)
    have hq1 : q = 1 := by omega
    simpa [hq, hq1] using hp
  let i := max M N + 2
  have hp₁ := prime_late (i - 2) (by dsimp [i]; omega)
  have hp₂ := prime_late i (by dsimp [i]; omega)
  rw [show i - 2 + 3 = i + 1 by dsimp [i]; omega] at hp₁
  let g := Nat.gcd (f (i + 3)) (f (i + 1))
  have hg : 2 ≤ g := f_gcd i
  have e₁ := (Nat.dvd_prime_two_le hp₁ hg).mp (Nat.gcd_dvd_right (f (i + 3)) (f (i + 1)))
  have e₂ := (Nat.dvd_prime_two_le hp₂ hg).mp (Nat.gcd_dvd_left (f (i + 3)) (f (i + 1)))
  have eq := f_injective (e₁.symm.trans e₂)
  omega

private lemma all_evens {m : ℕ} (hm : 0 < m) (he : 2 ∣ m) : ∃ j, f j = m := by
  by_contra! hu
  obtain ⟨N, hN⟩ := divisor_bound (by decide : 1 < 2) hm he hu
  obtain ⟨j, hj, hd⟩ := even_indices_unbounded N
  exact (not_le_of_gt hj) (hN j hd)

private lemma f_surj {m : ℕ} (hm : 0 < m) : ∃ j, f j = m := by
  by_cases h : m = 1
  · exact ⟨0, by rw [h]; rfl⟩
  by_contra! hu
  obtain ⟨N, hN⟩ := divisor_bound (show 1 < m by omega) hm (dvd_refl m) hu
  obtain ⟨B, hB⟩ := prefix_bound N
  obtain ⟨v, hv, heven, hdvd⟩ := large_even_multiple m B hm
  obtain ⟨j, hj⟩ := all_evens (show 0 < v by omega) heven
  have hjN := hN j (show m ∣ f j by rwa [hj])
  have hb := hB j hjN
  omega

end OMA.S_oeis_a256618

open OMA.S_oeis_a256618 in
theorem OMA.solution : type_of% @OMA.S_oeis_a256618.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by change 1 ≤ n at hn; omega⟩
    exact f_pos i
  · intro n hn m hm h
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by change 1 ≤ n at hn; omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by change 1 ≤ m at hm; omega⟩
    exact congrArg (· + 1) (f_injective h)
  · intro m hm
    obtain ⟨i, hi⟩ := f_surj (show 0 < m from hm)
    exact ⟨i + 1, Nat.succ_pos _, hi⟩
