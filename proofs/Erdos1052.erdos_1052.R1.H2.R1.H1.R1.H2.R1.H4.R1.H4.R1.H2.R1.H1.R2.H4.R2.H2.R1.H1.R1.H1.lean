import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H1_R1
import Mathlib

/-! Forcing 271 when 15493 supplies 61 and 127.

The engine below is the path-weight certificate of Nassim LOUISSI's reduction
reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R2.H2.R1.lean
(the lemma forced_core with its inner step exclude), copied here with one change: consumers are pinned.
By uniqueness, each of 3, 7, 11, 13, 31, 61, 127 divides p+1 for exactly one p in P, namely
11, 13, 43, 103, 61, 15493, 15493. So a pinned prime has no other child, and 127 has no child at all,
because 15493 hangs below 61, its least odd prime factor of 15494 = 2*61*127. With 271 absent the
weights then close below 2 with one table (found by a search that replays every decided check). -/

namespace OMA.D1R16

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen one_add_le_B
  two_pow_mul_pow_of_odd_primes_eq fiber_bound zleaf_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (far_step kk_le table_close)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem force271 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17 : 17 ∉ P)
    (E : (2^a+1)*(1+17^e)* ∏ p ∈ P, (p+1) = 2^(a+1)*17^e* ∏ p ∈ P, p)
    (ha : 20 ≤ a) (he : 4 ≤ e)
    (sub : ({3,7,11,13,31,43,61,67,103,127,15493} : Finset ℕ) ⊆ P) : 271 ∈ P := by
  -- Copied from Nassim LOUISSI (see the header), up to the end of exclude, with the pin change.
  let roots : Finset ℕ := {3,7,31,67,127,271,577,1087,2311,8191,78607}
  let cut (j : ℕ) := 16 - 4*j
  let tailPart (j : ℕ) : ℚ :=
    if j < 4 then let u : ℚ := 2^(cut j)*17^j; u/(u-2)
    else 17^4/(17^4-3)
  let tail : ℚ := ∏ j ∈ Finset.range 5, tailPart j

  have short_leaf {k j q : ℕ} (hj : j < 4) (hk : 1 ≤ k) (hcut : k ≤ cut j)
      (hp : q.Prime) (eq : q+1 = 2^k*17^j) : q ∈ roots := by
    have hq : q = 2^k*17^j-1 := by omega
    subst q
    interval_cases j <;> norm_num [cut] at hcut <;> interval_cases k <;>
      first | decide | (exfalso; norm_num at hp)

  have leaves {L : Finset ℕ} (β : ℕ → ℚ)
      (hp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
      (hl : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x+1 → c = 17)
      (hw : ∀ x ∈ L, 0 ≤ β x ∧ β x ≤ ((x : ℚ)+1)/(x-1))
      (hr : ∀ x ∈ roots, 1 ≤ β x) :
      ∏ x ∈ L, β x ≤ (∏ x ∈ roots, β x) * tail := by
    classical
    have rep (x : ℕ) (hx : x ∈ L) : ∃ k j : ℕ, 1 ≤ k ∧ x+1 = 2^k*17^j := by
      obtain ⟨k,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega : x+1 ≠ 0) (hl x hx)
      refine ⟨k,j,?_,h⟩
      by_contra! small
      have hk : k = 0 := by omega
      simp only [hk, pow_zero, one_mul] at h
      have hodd := (hp x hx).1.odd_of_ne_two (hp x hx).2
      have ho : Odd (17^j : ℕ) := (by decide : Odd (17 : ℕ)).pow
      rw [← h] at ho
      rw [Nat.odd_iff] at hodd ho
      omega
    choose! K J H using rep
    let S := L.filter (fun x => x ∉ roots)
    have hs (x : ℕ) (hx : x ∈ S) := (Finset.mem_filter.mp hx)
    have fiber (j : ℕ) (hj : j ∈ Finset.range 5) :
        ∏ x ∈ S.filter (fun x => min (J x) 4 = j), β x ≤ tailPart j := by
      let T := S.filter (fun x => min (J x) 4 = j)
      have ht (x : ℕ) (hx : x ∈ T) := Finset.mem_filter.mp hx
      have major := Finset.prod_le_prod (fun x (hx : x ∈ T) => (hw x (hs x (ht x hx).1).1).1)
        (fun x (hx : x ∈ T) => (hw x (hs x (ht x hx).1).1).2)
      apply major.trans
      by_cases low : j < 4
      · let u := 2^(cut j)*17^j
        have hu : 3 ≤ u := by dsimp [u]; interval_cases j <;> decide
        have b := fiber_bound hu T (fun x hx => by
          obtain ⟨hS,hj'⟩ := ht x hx
          have hxL := (hs x hS).1
          have hxJ : J x = j := by omega
          obtain ⟨hk,eq⟩ := H x hxL
          rw [hxJ] at eq
          have wide : cut j < K x := by
            by_contra! small
            exact (hs x hS).2 (short_leaf low hk small (hp x hxL).1 eq)
          obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt wide)
          refine ⟨d, by omega, ?_⟩
          rw [eq, hd, pow_add]
          dsimp [u]
          ring)
        simpa [u,tailPart,low] using b
      · have hj4 : j = 4 := by have := Finset.mem_range.mp hj; omega
        have b := zleaf_bound (z := 17) (by decide) 4 (by decide) T (fun x hx => by
          obtain ⟨hS,hj'⟩ := ht x hx
          obtain ⟨hk, eq⟩ := H x (hs x hS).1
          exact ⟨K x,J x,hk,by omega,eq⟩)
        simpa [tailPart,low] using b
    have hsmall : ∏ x ∈ L.filter (fun x => x ∈ roots), β x ≤ ∏ x ∈ roots, β x := by
      apply Finset.prod_le_prod_of_subset_of_one_le
      · exact fun x hx => (Finset.mem_filter.mp hx).2
      · exact fun x hx => (hw x (Finset.mem_filter.mp hx).1).1
      · exact fun x hx _ => hr x hx
    have htail : ∏ x ∈ S, β x ≤ tail := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun x => min (J x) 4) (t := Finset.range 5)
        (fun x _ => Finset.mem_range.mpr (by omega))]
      exact Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun x hx =>
        (hw x (hs x (Finset.mem_filter.mp hx).1).1).1) fiber
    have hmult := mul_le_mul hsmall htail
      (Finset.prod_nonneg fun x hx => (hw x (hs x hx).1).1)
      (Finset.prod_nonneg fun x hx => (zero_le_one.trans (hr x hx)))
    simpa only [S,Finset.prod_filter_mul_prod_filter_not] using hmult

  let trial : Finset ℕ := {2,3,5,7,11,13,17,23,29,37,41,59,67,71,73,97,191}
  let Screen (p : ℕ) : Prop := 2 ≤ p ∧ ∀ d ∈ trial, d ∣ p → d = p
  have screen_of_prime {p : ℕ} (hp : p.Prime) : Screen p := by
    have ok : ∀ d ∈ trial, d ≠ 1 := by decide
    exact ⟨hp.two_le,fun d hd h => ((Nat.dvd_prime hp).mp h).resolve_left (ok d hd)⟩



  let B (p : ℕ) : ℚ := ((p : ℚ)+1)/(p-1)
  let step (c : ℕ) : ℚ := 1+1/(c : ℚ)
  let tested : Finset ℕ := {3,7,11,13,19,23,29,31,37,41,43,47,53,59,61,67}
  let pk : Finset ℕ := {3,7,11,13,31,61,127}
  let pin : ℕ → ℕ := fun
    | 3 => 11
    | 7 => 13
    | 11 => 43
    | 13 => 103
    | 31 => 61
    | 61 => 15493
    | 127 => 15493
    | _ => 0
  let Eligible (f c p : ℕ) : Prop :=
    p ≠ 17 ∧ p ≠ 5 ∧ p ≠ 2 ∧ p ≠ f ∧ ¬ 5 ∣ p+1 ∧ ¬ f ∣ p+1 ∧
    (∀ d ∈ pk, d ∣ p+1 → p = pin d) ∧
    (∀ d ∈ tested, ¬ d*d ∣ p+1 ∧ (d ∣ p+1 → c ≤ d)) ∧ Screen p

  let weight (f : ℕ) (S : Finset ℕ) (w : ℕ → ℚ) (p : ℕ) : ℚ :=
    if p = f then 1 else if p ∈ S then w p else B p

  have exclude
      (f : ℕ) (hf : f.Prime ∧ f ≠ 2 ∧ f ≠ 17)
      (S : Finset ℕ) (w : ℕ → ℚ) (cutoff : ℕ → ℕ)
      (base : ∀ c ∈ S, step c ≤ w c ∧ w c ≤ B c)
      (rootOK : ∀ c ∈ roots, 1 ≤ weight f S w c)
      (pinned : ∀ d ∈ pk, d ∈ S → (∀ t ∈ tested, t ∣ pin d + 1 → d ≤ t) →
        step d * weight f S w (pin d) ≤ weight f S w d)
      (far : ∀ c ∈ S, c ∉ pk → 2 ≤ c * cutoff c - 1 ∧
        step c * B (c * cutoff c - 1) ≤ weight f S w c)
      (near : ∀ c ∈ S, c ∉ pk → ∀ k : Fin (cutoff c), Eligible f c (c*k.val-1) →
        step c * weight f S w (c*k.val-1) ≤ weight f S w c)
      (cap : (1+1/(2:ℚ)^20)*(((1+17^4:ℕ):ℚ)/(17^4:ℕ))*
        ((∏ c ∈ roots, weight f S w c) * tail) < 2) : f ∈ P := by
    classical
    by_contra absent
    let β := weight f S w
    have hK : ∀ c : ℕ, c.Prime → c ∣ 17^e → c ∈ ({17} : Finset ℕ) :=
      fun c hc hd => Finset.mem_singleton.mpr
        ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
    obtain ⟨close,_,uniq,_,_,square,_,_⟩ := facts hP hK E
    have pinFacts : ∀ d ∈ pk, (d.Prime ∧ d ≠ 2 ∧ d ∉ ({17} : Finset ℕ) ∧ d ∣ pin d + 1) ∧
        pin d ∈ ({3,7,11,13,31,43,61,67,103,127,15493} : Finset ℕ) := by decide
    have onlyPin (p : ℕ) (hp : p ∈ P) (d : ℕ) (hd : d ∈ pk) (hdp : d ∣ p+1) : p = pin d := by
      obtain ⟨⟨h1,h2,h3,h4⟩,h5⟩ := pinFacts d hd
      exact uniq d h1 h2 h3 p hp (pin d) (sub h5) hdp h4
    have no5 : 5 ∉ P := fun h5 => by
      have h := onlyPin 5 h5 3 (by decide) (by decide)
      exact absurd h (by decide)
    have bounds (p : ℕ) (hp : p ∈ P) :
        1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/(p-1) := by
      have hp' : p ≠ f := fun h => absent (h ▸ hp)
      by_cases hS : p ∈ S
      · simpa [β,weight,hp',hS,step,B] using base p hS
      · simpa [β,weight,hp',hS,B] using
          (show 1+1/(p:ℚ) ≤ ((p:ℚ)+1)/(p-1) ∧ _ ≤ _ from
            ⟨one_add_le_B (hP p hp).1.two_le, le_refl (((p:ℚ)+1)/(p-1))⟩)
    have td : ∀ d ∈ tested, d.Prime ∧ d ≠ 2 ∧ d ∉ ({17} : Finset ℕ) := by decide
    have edge : ∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 →
        (∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({17} : Finset ℕ) → d ∣ p+1 → c ≤ d) →
        β c ≠ ((c:ℚ)+1)/(c-1) → (1+1/(c:ℚ))*β p ≤ β c := by
      intro p hp c hc hd least changed
      have hS : c ∈ S := by
        by_contra hn
        exact changed (by simp [β,weight,B,hn,show c ≠ f from fun eq => absent (eq ▸ hc)])
      by_cases pinc : c ∈ pk
      · have ep : p = pin c := onlyPin p hp c pinc hd
        have lt : ∀ t ∈ tested, t ∣ pin c + 1 → c ≤ t := fun t ht htd => by
          obtain ⟨h1,h2,h3⟩ := td t ht
          exact least t h1 h2 h3 (by rw [ep]; exact htd)
        change step c * weight f S w p ≤ weight f S w c
        rw [ep]
        exact pinned c pinc hS lt
      obtain ⟨k,hk⟩ := hd
      have farrow := far c hS pinc
      by_cases high : cutoff c ≤ k
      · have bound := Nat.mul_le_mul_left c high
        exact far_step farrow.1 (show c*cutoff c-1 ≤ p by omega) (bounds p hp).2 farrow.2
      have eligible : Eligible f c p := by
        refine ⟨fun h => h17 (h ▸ hp),fun h => no5 (h ▸ hp),(hP p hp).2,
          fun h => absent (h ▸ hp),fun h => no5 (close 5 (by decide) (by decide) (by decide) p hp h),
          fun h => absent (close f hf.1 hf.2.1 (by simpa using hf.2.2) p hp h),onlyPin p hp,?_,
          screen_of_prime (hP p hp).1⟩
        intro d h
        obtain ⟨hpr,h2,hn⟩ := td d h
        exact ⟨square d hpr h2 hn p hp,least d hpr h2 hn⟩
      have ep : c*k-1 = p := by omega
      change step c * weight f S w p ≤ weight f S w c
      simpa only [ep] using near c hS pinc ⟨k,by omega⟩ (by simpa only [ep] using eligible)
    obtain ⟨L,subL,hl,hm⟩ := master_gen hP hK (by positivity) E β bounds edge
    have bound := leaves β (fun p hp => hP p (subL hp))
      (fun p hp c hpr h2 hd => Finset.mem_singleton.mp (hl p hp c hpr h2 hd))
      (fun p hp => ⟨(show (0:ℚ) ≤ 1+1/(p:ℚ) by positivity).trans (bounds p (subL hp)).1,
        (bounds p (subL hp)).2⟩) rootOK
    have total := hm.trans (mul_le_mul_of_nonneg_left bound (by positivity))
    have tailpos : (0 : ℚ) ≤ tail := by norm_num [tail,Finset.prod_range_succ,tailPart,cut]
    exact table_close ha total (by positivity) (kk_le (by decide : 1 ≤ 17) (le_refl 17) he)
      (Finset.prod_nonneg fun x hx => zero_le_one.trans (rootOK x hx)) tailpos (le_refl _) cap

  -- The table for 271 (new). Rows without a cutoff are pinned primes.
  let rows : Finset ℕ := {3,7,11,13,31,43,61,67,103,127,577,823,1087,1153,2143}
  let value : ℕ → ℚ := fun
    | 3 => 14890647/10000000
    | 7 => 124425869/100000000
    | 11 => 27919963/25000000
    | 13 => 21774527/20000000
    | 31 => 52465789/50000000
    | 43 => 102373197/100000000
    | 61 => 50826233/50000000
    | 67 => 25385323/25000000
    | 103 => 50548009/50000000
    | 127 => 128/127
    | 577 => 100261931/100000000
    | 823 => 5006197/5000000
    | 1087 => 50046919/50000000
    | 1153 => 100088467/100000000
    | 2143 => 100048037/100000000
    | _ => 1
  let stop : ℕ → ℕ := fun
    | 43 => 100
    | 67 => 63
    | 103 => 16
    | 577 => 4
    | 823 => 100
    | 1087 => 100
    | 1153 => 100
    | 2143 => 69
    | _ => 1
  exact exclude 271 (by norm_num) rows value stop
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by dsimp only [Eligible, Screen, tested, trial, pk, pin]; decide +kernel)
    (by norm_num [roots, Finset.prod_insert, Finset.prod_singleton, weight, rows, value, B, tail,
      Finset.prod_range_succ, tailPart, cut])

end OMA.D1R16

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H1_R1.H1 := by
  intro n h rep he ha h3 hcore h15493 h487 hlarge h271
  classical
  have pr : Nat.Prime 17 := by decide
  have he2 := (pr.pow_dvd_iff_le_factorization h.2.ne').mp ((rep 17).mpr rfl).2.2
  obtain ⟨hzn,hs⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' rep
  obtain ⟨hP,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨pr,hzn,h.2.ne'⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({17} : Finset ℕ))
  have hn (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2).2.1
  have hm (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h17 : p ≠ 17) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩⟩,
      by simpa using h17⟩
  have h17 : 17 ∉ P := fun h => (Finset.mem_filter.mp h).2 (by simp)
  have sub : ({3,7,11,13,31,43,61,67,103,127,15493} : Finset ℕ) ⊆ P := by
    intro q hq
    have hq' : q ∈ ({3,7,11,13,31,43,61,67,103,127} : Finset ℕ) ∨ q = 15493 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
      omega
    rcases hq' with hq' | rfl
    · have ok : ∀ q ∈ ({3,7,11,13,31,43,61,67,103,127} : Finset ℕ),
          q.Prime ∧ q ≠ 2 ∧ q ≠ 17 := by decide
      obtain ⟨a1,a2,a3⟩ := ok q hq'
      exact hm q a1 a2 a3 (hcore q hq')
    · exact hm 15493 (by norm_num) (by decide) (by decide) h15493
  exact h271 (hn 271 (OMA.D1R16.force271 hP h17 E (by omega) (by omega) sub))
