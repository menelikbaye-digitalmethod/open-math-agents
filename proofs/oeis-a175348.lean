import OMAStatements.S_oeis_a175348
import Mathlib

/-!
OEIS A175348, assuming Dickson's conjecture as stated.

Words. For a digit `d ∈ {1, 3, 7, 9}` let `σ(d) ∈ {1, 13, 37, 49}`: a number `r ≡ σ(d) (mod 60)`
is `1 (mod 4)` and `d (mod 10)`, so `r ^ r` ends in `d`. Given a word of length `L`, put
`D = 60 (L + 1)!` and offsets `o_j = j D + σ(w_j)`. Choose distinct large primes `q_g` for the
integers `g` between the offsets, `M` their product, and `c ≡ 0 (mod 60)`, `c ≡ -g (mod q_g)` by
the Chinese remainder theorem. The forms `60 M x + c + o_j` have no fixed prime divisor: `2, 3, 5`
divide none of the `σ`; a prime `q_g` divides none of the `o_j - g`; a prime `p ≤ L + 1` not
dividing `60` sees only the four residues `σ`, and a larger prime sees `L < p` residues. Dickson
gives `x ≥ 1` with all values prime; the numbers in between are proper multiples of the `q_g`, so
these are consecutive primes and their last digits of `r ^ r` spell the word.

Irrationality. If `N = P / Q`, then for every `n` the tail `T_n = 0.a(n+1)a(n+2)...` satisfies
`Q T_n ∈ ℤ`. Take occurrences of the words `1^Q 3` and `1^Q 7`: the two tails differ by
`(4 + θ) / 10 ^ (Q + 1)` with `|θ| ≤ 1`, so `Q` times the difference is an integer strictly
between `0` and `1`.
-/

namespace OMA.A175348

open OMA.S_oeis_a175348

/-- A residue modulo 60 that forces the last digit of `r ^ r` to be `d`. -/
def sig (d : ℕ) : ℕ := if d = 1 then 1 else if d = 3 then 13 else if d = 7 then 37 else 49

lemma sig_cases (d : ℕ) : sig d = 1 ∨ sig d = 13 ∨ sig d = 37 ∨ sig d = 49 := by
  unfold sig
  split_ifs <;> simp

lemma digit_pow (d r : ℕ) (hd : d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9) (hr : r % 60 = sig d) :
    r ^ r % 10 = d := by
  have h10 : r % 10 = d := by
    rcases hd with rfl | rfl | rfl | rfl <;> simp [sig] at hr <;> omega
  have h4 : r % 4 = 1 := by
    rcases hd with rfl | rfl | rfl | rfl <;> simp [sig] at hr <;> omega
  obtain ⟨z, hz⟩ : ∃ z, r = 4 * z + 1 := ⟨r / 4, by omega⟩
  have hd4 : d ^ 4 % 10 = 1 := by
    rcases hd with rfl | rfl | rfl | rfl <;> norm_num
  have hd10 : d % 10 = d := by
    rcases hd with rfl | rfl | rfl | rfl <;> norm_num
  calc r ^ r % 10 = (r % 10) ^ r % 10 := Nat.pow_mod r r 10
    _ = d ^ (4 * z + 1) % 10 := by rw [h10, hz]
    _ = ((d ^ 4) ^ z * d) % 10 := by rw [pow_succ, pow_mul]
    _ = ((d ^ 4 % 10) ^ z % 10 * (d % 10)) % 10 := by rw [Nat.mul_mod, Nat.pow_mod]
    _ = d := by rw [hd4, one_pow, hd10]; rcases hd with rfl | rfl | rfl | rfl <;> norm_num

lemma prime_dvd_60 (p : ℕ) (hp : p.Prime) (h : p ∣ 60) : p = 2 ∨ p = 3 ∨ p = 5 := by
  have h1 : p ∣ 4 * 15 := h
  rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
  · have h3 : p ∣ 2 * 2 := h2
    rcases (Nat.Prime.dvd_mul hp).1 h3 with h4 | h4 <;>
      exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h4)
  · have h3 : p ∣ 3 * 5 := h2
    rcases (Nat.Prime.dvd_mul hp).1 h3 with h4 | h4
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h4))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).1 h4))

noncomputable def q (G g : ℕ) : ℕ := Nat.nth Nat.Prime (g + G + 61)

lemma q_prime (G g : ℕ) : (q G g).Prime := Nat.prime_nth_prime _

lemma q_gt (G g : ℕ) : g + G + 60 < q G g := by
  have h1 : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h2 : g + G + 61 ≤ Nat.nth Nat.Prime (g + G + 61) := h1.le_apply
  unfold q
  omega

lemma q_inj (G : ℕ) : Function.Injective (q G) := by
  intro a b h
  have h1 := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
  omega

lemma pigeon (p k : ℕ) (hk : k < p) (h : Fin k → ℤ) :
    ∃ t : ℤ, ∀ i, ¬ (p : ℤ) ∣ t + h i := by
  by_contra hcon
  have hcon' : ∀ t : ℤ, ∃ i, (p : ℤ) ∣ t + h i := by
    intro t
    by_contra h'
    exact hcon ⟨t, fun i hi => h' ⟨i, hi⟩⟩
  choose f hf using hcon'
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun s : Fin (k + 1) => f ((s : ℕ) : ℤ)) (by simp)
  have hfab' : f ((a : ℕ) : ℤ) = f ((b : ℕ) : ℤ) := hfab
  have h1 := hf ((a : ℕ) : ℤ)
  have h2 := hf ((b : ℕ) : ℤ)
  rw [hfab'] at h1
  have ha := a.isLt
  have hb := b.isLt
  have hab' : (a : ℕ) ≠ (b : ℕ) := fun h0 => hab (Fin.ext h0)
  rcases Nat.lt_or_gt_of_ne hab' with hlt | hgt
  · have h3 := dvd_sub h2 h1
    have e : (((b : ℕ) : ℤ) + h (f ((b : ℕ) : ℤ))) - (((a : ℕ) : ℤ) + h (f ((b : ℕ) : ℤ))) =
        ((b : ℕ) : ℤ) - ((a : ℕ) : ℤ) := by ring
    rw [e] at h3
    have h4 := Int.le_of_dvd (by omega) h3
    omega
  · have h3 := dvd_sub h1 h2
    have e : (((a : ℕ) : ℤ) + h (f ((b : ℕ) : ℤ))) - (((b : ℕ) : ℤ) + h (f ((b : ℕ) : ℤ))) =
        ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ) := by ring
    rw [e] at h3
    have h4 := Int.le_of_dvd (by omega) h3
    omega

lemma exists_setup (G : ℕ) (offs : Finset ℕ) : ∃ M c : ℕ, 0 < M ∧ c % 60 = 0 ∧
    (∀ g, 0 < g → g < G → g ∉ offs → ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ p ∣ c + g) ∧
    (∀ p : ℕ, p.Prime → p ∣ M →
      G + 60 < p ∧ ∃ g, 0 < g ∧ g < G ∧ g ∉ offs ∧ p ∣ c + g) := by
  classical
  obtain ⟨J, hJ⟩ : ∃ J : Finset ℕ, J = (Finset.Ioo 0 G).filter (fun g => g ∉ offs) := ⟨_, rfl⟩
  have hJmem : ∀ g, g ∈ J ↔ (0 < g ∧ g < G) ∧ g ∉ offs := by
    intro g
    rw [hJ, Finset.mem_filter, Finset.mem_Ioo]
  have hJ0 : (0 : ℕ) ∉ J := fun h => by
    have h1 := ((hJmem 0).1 h).1.1
    omega
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℕ → ℕ, s 0 = 60 ∧ ∀ g, g ≠ 0 → s g = q G g :=
    ⟨fun g => if g = 0 then 60 else q G g, by simp, fun g hg => by simp [hg]⟩
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℕ → ℕ, r 0 = 0 ∧ ∀ g, g ≠ 0 → r g = q G g - g :=
    ⟨fun g => if g = 0 then 0 else q G g - g, by simp, fun g hg => by simp [hg]⟩
  have hq60 : ∀ g, Nat.Coprime (q G g) 60 := by
    intro g
    refine (Nat.Prime.coprime_iff_not_dvd (q_prime G g)).2 (fun hd => ?_)
    have h1 := Nat.le_of_dvd (by norm_num) hd
    have h2 := q_gt G g
    omega
  have hne : ∀ g ∈ insert 0 J, s g ≠ 0 := by
    intro g _
    by_cases h0 : g = 0
    · rw [h0, hs0]
      norm_num
    · rw [hs g h0]
      exact (q_prime G g).ne_zero
  have hco : Set.Pairwise (↑(insert 0 J) : Set ℕ) (Function.onFun Nat.Coprime s) := by
    intro x _ y _ hxy
    show Nat.Coprime (s x) (s y)
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun h => hxy (hx.trans h.symm)
      rw [hx, hs0, hs y hy]
      exact (hq60 y).symm
    · by_cases hy : y = 0
      · rw [hy, hs0, hs x hx]
        exact hq60 x
      · rw [hs x hx, hs y hy]
        exact (Nat.coprime_primes (q_prime G x) (q_prime G y)).2 (fun h => hxy (q_inj G h))
  obtain ⟨c, hc⟩ := Nat.chineseRemainderOfFinset r s (insert 0 J) hne hco
  have hc60 : c % 60 = 0 := by
    have h1 : c ≡ r 0 [MOD s 0] := hc 0 (Finset.mem_insert_self 0 J)
    rw [hr0, hs0] at h1
    exact h1
  have hdiv : ∀ g ∈ J, q G g ∣ c + g := by
    intro g hg
    have hg0 : g ≠ 0 := fun h => hJ0 (h ▸ hg)
    have h1 : c ≡ r g [MOD s g] := hc g (Finset.mem_insert_of_mem hg)
    rw [hr g hg0, hs g hg0] at h1
    have h2 := q_gt G g
    have h3 : c + g ≡ q G g - g + g [MOD q G g] := Nat.ModEq.add_right _ h1
    rw [Nat.sub_add_cancel (by omega)] at h3
    exact Nat.modEq_zero_iff_dvd.1 (h3.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl))
  refine ⟨∏ g ∈ J, q G g, c, Finset.prod_pos (fun g _ => (q_prime G g).pos), hc60, ?_, ?_⟩
  · intro g hg0 hgG hgo
    have hgJ : g ∈ J := (hJmem g).2 ⟨⟨hg0, hgG⟩, hgo⟩
    exact ⟨q G g, q_prime G g, Finset.dvd_prod_of_mem _ hgJ, hdiv g hgJ⟩
  · intro p hp hpM
    obtain ⟨g, hgJ, hpg⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hpM
    have hpq : p = q G g := (Nat.prime_dvd_prime_iff_eq hp (q_prime G g)).1 hpg
    have hgJ' := (hJmem g).1 hgJ
    subst hpq
    have h2 := q_gt G g
    exact ⟨by omega, g, hgJ'.1.1, hgJ'.1.2, hgJ'.2, hdiv g hgJ⟩

lemma count_next {p : ℕ} (hp : p.Prime) :
    ∀ d : ℕ, (∀ m, p < m → m < p + 1 + d → ¬ m.Prime) →
      Nat.count Nat.Prime (p + 1 + d) = Nat.count Nat.Prime p + 1 := by
  intro d
  induction d with
  | zero =>
    intro _
    rw [add_zero, Nat.count_succ, if_pos hp]
  | succ d ih =>
    intro h
    have h1 := ih (fun m hm1 hm2 => h m hm1 (by omega))
    have h2 : ¬ (p + 1 + d).Prime := h _ (by omega) (by omega)
    rw [← add_assoc, Nat.count_succ, if_neg h2, h1]

lemma words (hD : Dickson) (w : List ℕ) (hw : ∀ x ∈ w, x = 1 ∨ x = 3 ∨ x = 7 ∨ x = 9) :
    ∃ i : ℕ, ∀ j : ℕ, (hj : j < w.length) → a (i + 1 + j) = w.get ⟨j, hj⟩ := by
  classical
  obtain ⟨L, hL⟩ : ∃ L, L = w.length := ⟨_, rfl⟩
  rcases Nat.eq_zero_or_pos L with hL0 | hLpos
  · exact ⟨0, fun j hj => by omega⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = (L + 1).factorial := ⟨_, rfl⟩
  have hD'pos : 1 ≤ D' := by
    rw [hD']
    exact Nat.factorial_pos _
  obtain ⟨o, ho⟩ : ∃ o : ℕ → ℕ, ∀ j, o j = 60 * (j * D') + sig (w.getD j 1) :=
    ⟨fun j => 60 * (j * D') + sig (w.getD j 1), fun j => rfl⟩
  have ho_lo : ∀ j, 60 * (j * D') + 1 ≤ o j := by
    intro j
    have h1 := sig_cases (w.getD j 1)
    rw [ho]
    omega
  have ho_hi : ∀ j, o j ≤ 60 * (j * D') + 49 := by
    intro j
    have h1 := sig_cases (w.getD j 1)
    rw [ho]
    omega
  have ho_lt : ∀ i j, i < j → o i < o j := by
    intro i j hij
    have h1 := ho_hi i
    have h2 := ho_lo j
    have h3 : (i + 1) * D' ≤ j * D' := Nat.mul_le_mul_right D' hij
    have h4 : (i + 1) * D' = i * D' + D' := by ring
    omega
  obtain ⟨G, hGdef⟩ : ∃ G, G = 60 * (L * D') + 60 := ⟨_, rfl⟩
  have ho_G : ∀ j, j < L → o j < G := by
    intro j hj
    have h1 := ho_hi j
    have h3 : j * D' ≤ L * D' := Nat.mul_le_mul_right D' hj.le
    omega
  obtain ⟨M, c, hM, hc60, hcomp, hprimes⟩ := exists_setup G ((Finset.range L).image o)
  have hoffs : ∀ g, g ∈ (Finset.range L).image o ↔ ∃ j, j < L ∧ o j = g := by
    intro g
    simp [Finset.mem_image, Finset.mem_range]
  have hloc : ∀ p : ℕ, p.Prime → ∃ x : ℤ,
      ¬ (p : ℤ) ∣ ∏ i : Fin L, (((60 * M : ℕ) : ℤ) * x + ((c + o i : ℕ) : ℤ)) := by
    intro p hp
    have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    suffices h : ∃ x : ℤ, ∀ j, j < L →
        ¬ (p : ℤ) ∣ ((60 * M : ℕ) : ℤ) * x + ((c + o j : ℕ) : ℤ) by
      obtain ⟨x, hx⟩ := h
      refine ⟨x, fun hdvd => ?_⟩
      obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hpi _).1 hdvd
      exact hx i i.isLt hi
    by_cases hpS : p ∣ 60 * M
    · refine ⟨0, ?_⟩
      intro j hj hdv
      have h1 : p ∣ c + o j := by
        have e : ((60 * M : ℕ) : ℤ) * 0 + ((c + o j : ℕ) : ℤ) = ((c + o j : ℕ) : ℤ) := by ring
        rw [e] at hdv
        exact_mod_cast hdv
      rcases (Nat.Prime.dvd_mul hp).1 hpS with h60 | hpM
      · have hpc : p ∣ c := dvd_trans h60 (Nat.dvd_of_mod_eq_zero hc60)
        have hpD : p ∣ 60 * (j * D') := Dvd.dvd.mul_right h60 _
        have h2 : p ∣ sig (w.getD j 1) := by
          rw [ho] at h1
          have h4 := (Nat.dvd_add_right hpc).1 h1
          exact (Nat.dvd_add_right hpD).1 h4
        have hsig := sig_cases (w.getD j 1)
        rcases prime_dvd_60 p hp h60 with rfl | rfl | rfl <;>
          rcases hsig with h | h | h | h <;> rw [h] at h2 <;> omega
      · obtain ⟨hbig, g, hg0, hgG, hgo, hpg⟩ := hprimes p hp hpM
        have hne : g ≠ o j := fun h => hgo ((hoffs g).2 ⟨j, hj, h.symm⟩)
        have hoj := ho_G j hj
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have h2 := Nat.dvd_sub h1 hpg
          have e2 : c + o j - (c + g) = o j - g := by omega
          rw [e2] at h2
          have h3 := Nat.le_of_dvd (by omega) h2
          omega
        · have h2 := Nat.dvd_sub hpg h1
          have e2 : c + g - (c + o j) = g - o j := by omega
          rw [e2] at h2
          have h3 := Nat.le_of_dvd (by omega) h2
          omega
    · have hcop : Nat.Coprime (60 * M) p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hpS).symm
      obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
      have hp60 : ¬ p ∣ 60 := fun h => hpS (Dvd.dvd.mul_right h M)
      have ht : ∃ t : ℤ, ∀ j, j < L → ¬ (p : ℤ) ∣ t + ((o j : ℕ) : ℤ) := by
        by_cases hpD : p ∣ D'
        · have hp5 : 5 ≤ p := by
            have h2 := hp.two_le
            by_contra hlt
            have h3 : p = 2 ∨ p = 3 ∨ p = 4 := by omega
            rcases h3 with rfl | rfl | rfl
            · exact hp60 (by norm_num)
            · exact hp60 (by norm_num)
            · norm_num at hp
          obtain ⟨t, ht⟩ := pigeon p 4 (by omega) ![1, 13, 37, 49]
          refine ⟨t, fun j hj hdv => ?_⟩
          have hsig := sig_cases (w.getD j 1)
          have hpD' : (p : ℤ) ∣ ((60 * (j * D') : ℕ) : ℤ) := by
            exact_mod_cast Dvd.dvd.mul_left (Dvd.dvd.mul_left hpD j) 60
          have h3 : (p : ℤ) ∣ t + ((sig (w.getD j 1) : ℕ) : ℤ) := by
            have e : t + ((o j : ℕ) : ℤ) =
                (t + ((sig (w.getD j 1) : ℕ) : ℤ)) + ((60 * (j * D') : ℕ) : ℤ) := by
              rw [ho]
              push_cast
              ring
            rw [e] at hdv
            exact (dvd_add_left hpD').1 hdv
          rcases hsig with h | h | h | h
          · rw [h] at h3
            exact ht 0 (by simpa using h3)
          · rw [h] at h3
            exact ht 1 (by simpa using h3)
          · rw [h] at h3
            exact ht 2 (by simpa using h3)
          · rw [h] at h3
            exact ht 3 (by simpa using h3)
        · have hpL : L < p := by
            by_contra hle
            have hle' : p ≤ L + 1 := by omega
            apply hpD
            rw [hD']
            exact Nat.dvd_factorial hp.pos hle'
          obtain ⟨t, ht⟩ := pigeon p L hpL (fun i : Fin L => ((o i : ℕ) : ℤ))
          exact ⟨t, fun j hj => ht ⟨j, hj⟩⟩
      obtain ⟨t, ht⟩ := ht
      have hdm := Nat.div_add_mod (60 * M * m) p
      rw [hm] at hdm
      obtain ⟨d, hd⟩ : ∃ d : ℕ, p * d + 1 = 60 * M * m := ⟨60 * M * m / p, hdm⟩
      have hMm : (p : ℤ) ∣ ((60 * M : ℕ) : ℤ) * m - 1 := by
        refine ⟨(d : ℤ), ?_⟩
        have h5 := congrArg (Nat.cast : ℕ → ℤ) hd
        push_cast at h5
        push_cast
        linarith
      refine ⟨m * (t - c), fun j hj hdv => ht j hj ?_⟩
      have e : ((60 * M : ℕ) : ℤ) * (m * (t - c)) + ((c + o j : ℕ) : ℤ) =
          (((60 * M : ℕ) : ℤ) * m - 1) * (t - c) + (t + ((o j : ℕ) : ℤ)) := by
        push_cast
        ring
      rw [e] at hdv
      exact (dvd_add_right (Dvd.dvd.mul_right hMm _)).1 hdv
  have hslope : ∀ i : Fin L, 1 ≤ (fun _ : Fin L => ((60 * M : ℕ) : ℤ)) i := by
    intro i
    have h1 : 0 < 60 * M := Nat.mul_pos (by norm_num) hM
    show (1 : ℤ) ≤ ((60 * M : ℕ) : ℤ)
    exact_mod_cast h1
  have hinf := hD L (fun _ => ((60 * M : ℕ) : ℤ)) (fun i => ((c + o i : ℕ) : ℤ)) hslope hloc
  obtain ⟨x, hx, hx1⟩ := hinf.exists_gt 0
  obtain ⟨B, hB⟩ : ∃ B, B = 60 * (M * x) + c := ⟨_, rfl⟩
  have hBp : ∀ j, j < L → (B + o j).Prime := by
    intro j hj
    have h1 : (((60 * M : ℕ) : ℤ) * (x : ℤ) + ((c + o j : ℕ) : ℤ)).natAbs.Prime :=
      (hx ⟨j, hj⟩).2
    have e : ((60 * M : ℕ) : ℤ) * (x : ℤ) + ((c + o j : ℕ) : ℤ) = ((B + o j : ℕ) : ℤ) := by
      rw [hB]
      push_cast
      ring
    rw [e, Int.natAbs_natCast] at h1
    exact h1
  have hB60 : B % 60 = 0 := by
    rw [hB]
    omega
  have hcompB : ∀ g, 0 < g → g < G → g ∉ (Finset.range L).image o → ¬ (B + g).Prime := by
    intro g hg0 hgG hgo hpr
    obtain ⟨p, hp, hpM, hpg⟩ := hcomp g hg0 hgG hgo
    have hdvd : p ∣ B + g := by
      rw [hB, Nat.add_assoc]
      exact dvd_add (Dvd.dvd.mul_left (Dvd.dvd.mul_right hpM x) 60) hpg
    have hpe := (Nat.prime_dvd_prime_iff_eq hp hpr).1 hdvd
    have hpM' : p ≤ M := Nat.le_of_dvd hM hpM
    have hMx : M ≤ M * x := Nat.le_mul_of_pos_right M hx1
    omega
  have hcount : ∀ j, j < L →
      Nat.count Nat.Prime (B + o j) = Nat.count Nat.Prime (B + o 0) + j := by
    intro j
    induction j with
    | zero =>
      intro _
      rfl
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have hlt := ho_lt j (j + 1) (by omega)
      obtain ⟨d, hd⟩ : ∃ d, o (j + 1) = o j + 1 + d := ⟨o (j + 1) - o j - 1, by omega⟩
      have h4 := count_next (hBp j (by omega)) d (by
        intro m hm1 hm2
        obtain ⟨g, hg⟩ : ∃ g, m = B + g := ⟨m - B, by omega⟩
        rw [hg]
        have hlo := ho_lo j
        have hG' := ho_G (j + 1) hj
        apply hcompB g (by omega) (by omega)
        rw [hoffs]
        rintro ⟨j', hj', hj'g⟩
        rcases Nat.lt_or_ge j' (j + 1) with h1 | h1
        · rcases Nat.lt_or_ge j' j with h2 | h2
          · have h3 := ho_lt j' j h2
            omega
          · have h3 : j' = j := by omega
            subst h3
            omega
        · rcases Nat.lt_or_ge (j + 1) j' with h2 | h2
          · have h3 := ho_lt (j + 1) j' h2
            omega
          · have h3 : j' = j + 1 := by omega
            subst h3
            omega)
      have e : B + o (j + 1) = B + o j + 1 + d := by omega
      rw [e, h4, ih']
      omega
  refine ⟨Nat.count Nat.Prime (B + o 0), ?_⟩
  intro j hj
  have hjL : j < L := hL ▸ hj
  have hnth : prime (Nat.count Nat.Prime (B + o 0) + 1 + j) = B + o j := by
    unfold prime
    have e : Nat.count Nat.Prime (B + o 0) + 1 + j - 1 = Nat.count Nat.Prime (B + o j) := by
      rw [hcount j hjL]
      omega
    rw [e, Nat.nth_count (hBp j hjL)]
  have hget : w.getD j 1 = w.get ⟨j, hj⟩ := by
    rw [List.getD_eq_getElem _ _ hj]
    rfl
  have hmod : (B + o j) % 60 = sig (w.getD j 1) := by
    have hs := sig_cases (w.getD j 1)
    rw [ho]
    omega
  unfold a
  rw [hnth, ← hget]
  exact digit_pow _ _ (hw _ (by rw [hget]; exact List.get_mem w ⟨j, hj⟩)) hmod

/-- The real number with decimal digits `e 0, e 1, ...` after the point. -/
noncomputable def tail (e : ℕ → ℕ) : ℝ := ∑' i, (e i : ℝ) / 10 ^ (i + 1)

lemma term_le (e : ℕ → ℕ) (he : ∀ i, e i ≤ 9) (i : ℕ) :
    (e i : ℝ) / 10 ^ (i + 1) ≤ 9 / 10 * (1 / 10 : ℝ) ^ i := by
  have h1 : (e i : ℝ) ≤ 9 := by exact_mod_cast he i
  have h2 : (9 / 10 * (1 / 10 : ℝ) ^ i) = 9 / 10 ^ (i + 1) := by
    rw [one_div_pow, pow_succ]
    field_simp
  rw [h2]
  gcongr

lemma geo_summable : Summable (fun i : ℕ => 9 / 10 * (1 / 10 : ℝ) ^ i) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

lemma tail_summable (e : ℕ → ℕ) (he : ∀ i, e i ≤ 9) :
    Summable (fun i => (e i : ℝ) / 10 ^ (i + 1)) :=
  Summable.of_nonneg_of_le (fun i => by positivity) (term_le e he) geo_summable

lemma tail_nonneg (e : ℕ → ℕ) : 0 ≤ tail e := tsum_nonneg (fun i => by positivity)

lemma tail_le_one (e : ℕ → ℕ) (he : ∀ i, e i ≤ 9) : tail e ≤ 1 := by
  have h1 : tail e ≤ ∑' i : ℕ, (9 / 10 * (1 / 10 : ℝ) ^ i) :=
    (tail_summable e he).tsum_le_tsum (term_le e he) geo_summable
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h1
  norm_num at h1
  exact h1

lemma tail_split (e : ℕ → ℕ) (he : ∀ i, e i ≤ 9) (k : ℕ) :
    tail e = ∑ i ∈ Finset.range k, (e i : ℝ) / 10 ^ (i + 1) +
      tail (fun i => e (i + k)) / 10 ^ k := by
  have h1 := (tail_summable e he).sum_add_tsum_nat_add k
  have h2 : ∑' i : ℕ, ((e (i + k) : ℝ) / 10 ^ (i + k + 1)) =
      tail (fun i => e (i + k)) / 10 ^ k := by
    unfold tail
    rw [← tsum_div_const]
    apply tsum_congr
    intro i
    rw [div_div, ← pow_add]
    congr 2
    ring
  rw [← h2]
  exact h1.symm

lemma a_le (n : ℕ) : a n ≤ 9 := by
  unfold a
  omega

lemma irr_of_words
    (hwords : ∀ w : List ℕ, (∀ x ∈ w, x = 1 ∨ x = 3 ∨ x = 7 ∨ x = 9) →
      ∃ i : ℕ, ∀ j : ℕ, (hj : j < w.length) → a (i + 1 + j) = w.get ⟨j, hj⟩) :
    Irrational N := by
  rintro ⟨r, hr⟩
  have hNt : N = tail (fun i => a (i + 1)) := rfl
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℕ, Q = r.den := ⟨_, rfl⟩
  have hQpos : 0 < Q := by
    rw [hQdef]
    exact r.den_pos
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQpos
  have hQN : (Q : ℝ) * N = (r.num : ℝ) := by
    rw [← hr, hQdef]
    have h1 := Rat.mul_den_eq_num r
    have h2 : ((r * (r.den : ℚ) : ℚ) : ℝ) = ((r.num : ℚ) : ℝ) := by rw [h1]
    push_cast at h2
    linarith
  -- the tails are multiples of `1 / Q`
  have hint : ∀ n : ℕ, ∃ z : ℤ, (Q : ℝ) * tail (fun i => a (i + n + 1)) = z := by
    intro n
    have h1 := tail_split (fun i => a (i + 1)) (fun i => a_le _) n
    rw [← hNt] at h1
    have hS : ∃ t : ℕ, (10 : ℝ) ^ n * ∑ i ∈ Finset.range n, (a (i + 1) : ℝ) / 10 ^ (i + 1) = t := by
      refine ⟨∑ i ∈ Finset.range n, a (i + 1) * 10 ^ (n - (i + 1)), ?_⟩
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i + 1 ≤ n := Finset.mem_range.1 hi
      obtain ⟨u, hu⟩ : ∃ u, n = u + (i + 1) := ⟨n - (i + 1), by omega⟩
      rw [hu, Nat.add_sub_cancel, pow_add]
      field_simp
    obtain ⟨t, ht⟩ := hS
    refine ⟨10 ^ n * r.num - Q * t, ?_⟩
    have h10 : (0 : ℝ) < 10 ^ n := by positivity
    have h3 : tail (fun i => a (i + n + 1)) =
        10 ^ n * N - 10 ^ n * ∑ i ∈ Finset.range n, (a (i + 1) : ℝ) / 10 ^ (i + 1) := by
      rw [h1]
      field_simp
      ring
    rw [h3, ht]
    push_cast
    linear_combination (10 : ℝ) ^ n * hQN
  -- two words
  obtain ⟨i3, h3⟩ := hwords (List.replicate Q 1 ++ [3]) (by
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact Or.inl (List.eq_of_mem_replicate h)
    · exact Or.inr (Or.inl (List.mem_singleton.1 h)))
  obtain ⟨i7, h7⟩ := hwords (List.replicate Q 1 ++ [7]) (by
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact Or.inl (List.eq_of_mem_replicate h)
    · exact Or.inr (Or.inr (Or.inl (List.mem_singleton.1 h))))
  have key : ∀ (i0 v : ℕ), (∀ j : ℕ, (hj : j < (List.replicate Q 1 ++ [v]).length) →
      a (i0 + 1 + j) = (List.replicate Q 1 ++ [v]).get ⟨j, hj⟩) →
      ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ tail (fun i => a (i + i0 + 1)) =
        ∑ i ∈ Finset.range Q, (1 : ℝ) / 10 ^ (i + 1) + (v : ℝ) / 10 ^ (Q + 1) +
          θ / 10 ^ (Q + 1) := by
    intro i0 v hv
    have hsplit := tail_split (fun i => a (i + i0 + 1)) (fun i => a_le _) (Q + 1)
    refine ⟨tail (fun i => a (i + (Q + 1) + i0 + 1)), tail_nonneg _,
      tail_le_one _ (fun i => a_le _), ?_⟩
    rw [hsplit, Finset.sum_range_succ]
    have hlen : (List.replicate Q 1 ++ [v]).length = Q + 1 := by simp
    have e1 : ∑ i ∈ Finset.range Q, (a (i + i0 + 1) : ℝ) / 10 ^ (i + 1) =
        ∑ i ∈ Finset.range Q, (1 : ℝ) / 10 ^ (i + 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hiQ : i < Q := Finset.mem_range.1 hi
      have h1 := hv i (by rw [hlen]; omega)
      have h2 : (List.replicate Q 1 ++ [v]).get ⟨i, by rw [hlen]; omega⟩ = 1 := by
        simp [List.getElem_append_left, hiQ]
      have h4 : a (i + i0 + 1) = 1 := by
        rw [show i + i0 + 1 = i0 + 1 + i by omega, h1, h2]
      rw [h4]
      norm_num
    have e2 : a (Q + i0 + 1) = v := by
      have h1 := hv Q (by rw [hlen]; omega)
      have h2 : (List.replicate Q 1 ++ [v]).get ⟨Q, by rw [hlen]; omega⟩ = v := by
        simp
      rw [show Q + i0 + 1 = i0 + 1 + Q by omega, h1, h2]
    rw [e1, e2]
  obtain ⟨θ3, hθ3a, hθ3b, hT3⟩ := key i3 3 h3
  obtain ⟨θ7, hθ7a, hθ7b, hT7⟩ := key i7 7 h7
  obtain ⟨z3, hz3⟩ := hint i3
  obtain ⟨z7, hz7⟩ := hint i7
  have hpow : (5 : ℝ) * Q < 10 ^ (Q + 1) := by
    have h1 : Q < 10 ^ Q := Nat.lt_pow_self (by norm_num)
    have h2 : (Q : ℝ) < 10 ^ Q := by exact_mod_cast h1
    rw [pow_succ]
    linarith
  have h10 : (0 : ℝ) < 10 ^ (Q + 1) := by positivity
  have hdiff : (Q : ℝ) * tail (fun i => a (i + i7 + 1)) - (Q : ℝ) * tail (fun i => a (i + i3 + 1)) =
      (Q : ℝ) * ((4 + θ7 - θ3) / 10 ^ (Q + 1)) := by
    rw [hT3, hT7]
    push_cast
    ring
  rw [hz3, hz7] at hdiff
  have hlow : (0 : ℝ) < (Q : ℝ) * ((4 + θ7 - θ3) / 10 ^ (Q + 1)) := by
    apply mul_pos hQR
    apply div_pos _ h10
    linarith
  have hhigh : (Q : ℝ) * ((4 + θ7 - θ3) / 10 ^ (Q + 1)) < 1 := by
    rw [← mul_div_assoc, div_lt_one h10]
    nlinarith
  rw [← hdiff] at hlow hhigh
  have h1 : (0 : ℤ) < z7 - z3 := by exact_mod_cast hlow
  have h2 : z7 - z3 < 1 := by exact_mod_cast hhigh
  omega

end OMA.A175348

open OMA.S_oeis_a175348 OMA.A175348 in
theorem OMA.solution : type_of% @OMA.S_oeis_a175348.main := by
  intro hD
  exact ⟨words hD, irr_of_words (words hD)⟩
