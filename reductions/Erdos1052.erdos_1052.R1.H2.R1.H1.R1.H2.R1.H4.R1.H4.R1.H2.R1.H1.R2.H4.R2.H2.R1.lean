import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2

/-! In the branch with 11 present, a path-product certificate forces ten simple
odd primes. Closure and uniqueness then restrict the prime supplying 127 to
two exact possibilities or a tail starting at 34543. Uses the path and fiber
bounds of the ancestor reductions and Bdorion1's repeated-17 split. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen kernel_balance_one one_add_le_B two_pow_mul_pow_of_odd_primes_eq fiber_bound zleaf_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (far_step kk_le table_close)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ q ∈ ({3,7,11,13,31,43,61,67,103,127} : Finset ℕ), q ∣ n) →
    15493 ∣ n → ¬ 487 ∣ n → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ q ∈ ({3,7,11,13,31,43,61,67,103,127} : Finset ℕ), q ∣ n) →
    26161 ∣ n → ¬ 823 ∣ n → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ q ∈ ({3,7,11,13,31,43,61,67,103,127} : Finset ℕ), q ∣ n) →
    ¬ 15493 ∣ n → ¬ 26161 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 34543 ≤ p ∧ 127 ∣ p+1) → padicValNat 2 n ≤ A

section

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma forced_core {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17 : 17 ∉ P)
    (E : (2^a+1)*(1+17^e)* ∏ p ∈ P, (p+1) = 2^(a+1)*17^e* ∏ p ∈ P, p)
    (ha : 20 ≤ a) (he : 4 ≤ e) (h11 : 11 ∈ P) :
    ({3,7,11,13,31,43,61,67,103,127} : Finset ℕ) ⊆ P := by
  /- Finite part of the primes of the form 2^k 17^j - 1. -/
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
  let Eligible (f c p : ℕ) : Prop :=
    p ≠ 17 ∧ p ≠ 5 ∧ p ≠ 2 ∧ p ≠ f ∧ ¬ 5 ∣ p+1 ∧ ¬ f ∣ p+1 ∧
    (3 ∣ p+1 → p = 11) ∧
    (∀ d ∈ tested, ¬ d*d ∣ p+1 ∧ (d ∣ p+1 → c ≤ d)) ∧ Screen p

  let weight (f : ℕ) (S : Finset ℕ) (w : ℕ → ℚ) (p : ℕ) : ℚ :=
    if p = f then 1 else if p ∈ S then w p else B p

  /- Each finite row bounds a path beginning at c. Past its cutoff the general
  bound B is decreasing. Before the cutoff only eligible prime successors count.
  Uniqueness fixes the successor of 3 at 11. -/
  have exclude {a e : ℕ} {P : Finset ℕ}
      (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17 : 17 ∉ P)
      (E : (2^a+1)*(1+17^e)* ∏ p ∈ P, (p+1) = 2^(a+1)*17^e* ∏ p ∈ P, p)
      (ha : 20 ≤ a) (he : 4 ≤ e) (h11 : 11 ∈ P)
      (f : ℕ) (hf : f.Prime ∧ f ≠ 2 ∧ f ≠ 17)
      (S : Finset ℕ) (w : ℕ → ℚ) (cutoff : ℕ → ℕ)
      (base : ∀ c ∈ S, step c ≤ w c ∧ w c ≤ B c)
      (rootOK : ∀ c ∈ roots, 1 ≤ weight f S w c)
      (three : step 3 * weight f S w 11 ≤ weight f S w 3)
      (far : ∀ c ∈ S, c ≠ 3 → 2 ≤ c * cutoff c - 1 ∧
        step c * B (c * cutoff c - 1) ≤ weight f S w c)
      (near : ∀ c ∈ S, c ≠ 3 → ∀ k : Fin (cutoff c), Eligible f c (c*k.val-1) →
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
    have only11 (p : ℕ) (hp : p ∈ P) (hd : 3 ∣ p+1) : p = 11 :=
      uniq 3 (by decide) (by decide) (by decide) p hp 11 h11 hd (by decide)
    have no5 : 5 ∉ P := fun h5 => by have := only11 5 h5 (by decide); omega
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
      by_cases three' : c = 3
      · subst c
        change step 3 * weight f S w p ≤ weight f S w 3
        simpa only [only11 p hp hd] using three
      obtain ⟨k,hk⟩ := hd
      have farrow := far c hS three'
      by_cases high : cutoff c ≤ k
      · have bound := Nat.mul_le_mul_left c high
        exact far_step farrow.1 (show c*cutoff c-1 ≤ p by omega) (bounds p hp).2 farrow.2
      have eligible : Eligible f c p := by
        refine ⟨fun h => h17 (h ▸ hp),fun h => no5 (h ▸ hp),(hP p hp).2,
          fun h => absent (h ▸ hp),fun h => no5 (close 5 (by decide) (by decide) (by decide) p hp h),
          fun h => absent (close f hf.1 hf.2.1 (by simpa using hf.2.2) p hp h),only11 p hp,?_,screen_of_prime (hP p hp).1⟩
        intro d h
        obtain ⟨hpr,h2,hn⟩ := td d h
        exact ⟨square d hpr h2 hn p hp,least d hpr h2 hn⟩
      have ep : c*k-1 = p := by omega
      change step c * weight f S w p ≤ weight f S w c
      simpa only [ep] using near c hS three' ⟨k,by omega⟩ (by simpa only [ep] using eligible)
    obtain ⟨L,sub,hl,hm⟩ := master_gen hP hK (by positivity) E β bounds edge
    have bound := leaves β (fun p hp => hP p (sub hp))
      (fun p hp c hpr h2 hd => Finset.mem_singleton.mp (hl p hp c hpr h2 hd))
      (fun p hp => ⟨(show (0:ℚ) ≤ 1+1/(p:ℚ) by positivity).trans (bounds p (sub hp)).1,
        (bounds p (sub hp)).2⟩) rootOK
    have total := hm.trans (mul_le_mul_of_nonneg_left bound (by positivity))
    have tailpos : (0 : ℚ) ≤ tail := by norm_num [tail,Finset.prod_range_succ,tailPart,cut]
    exact table_close ha total (by positivity) (kk_le (by decide : 1 ≤ 17) (le_refl 17) he)
      (Finset.prod_nonneg fun x hx => zero_le_one.trans (rootOK x hx)) tailpos (le_refl _) cap

  let rows7 : Finset ℕ := {3}
  let value7 : ℕ → ℚ := fun
    | 3 => 8/5
    | _ => 1
  let stop7 : ℕ → ℕ := fun
    | _ => 1

  have force7 {a e : ℕ} {P : Finset ℕ}
      (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17 : 17 ∉ P)
      (E : (2^a+1)*(1+17^e)* ∏ p ∈ P, (p+1) = 2^(a+1)*17^e* ∏ p ∈ P, p)
      (ha : 20 ≤ a) (he : 4 ≤ e) (h11 : 11 ∈ P) : 7 ∈ P := by
    exact exclude hP h17 E ha he h11 7 (by decide) rows7 value7 stop7
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by dsimp only [Eligible, Screen, tested, trial]; decide +kernel)
      (by norm_num [roots, Finset.prod_insert, Finset.prod_singleton, weight, rows7, value7, B, tail, Finset.prod_range_succ, tailPart, cut])

  let rows13 : Finset ℕ := {3,7,11,43}
  let value13 : ℕ → ℚ := fun
    | 3 => 18691589/12500000
    | 7 => 117647059/100000000
    | 11 => 56074767/50000000
    | 43 => 102803739/100000000
    | _ => 1
  let stop13 : ℕ → ℕ := fun
    | 7 => 10
    | 11 => 7
    | 43 => 10
    | _ => 1

  have force13 {a e : ℕ} {P : Finset ℕ}
      (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17 : 17 ∉ P)
      (E : (2^a+1)*(1+17^e)* ∏ p ∈ P, (p+1) = 2^(a+1)*17^e* ∏ p ∈ P, p)
      (ha : 20 ≤ a) (he : 4 ≤ e) (h11 : 11 ∈ P) : 13 ∈ P := by
    exact exclude hP h17 E ha he h11 13 (by decide) rows13 value13 stop13
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by dsimp only [Eligible, Screen, tested, trial]; decide +kernel)
      (by norm_num [roots, Finset.prod_insert, Finset.prod_singleton, weight, rows13, value13, B, tail, Finset.prod_range_succ, tailPart, cut])

  let rows31 : Finset ℕ := {3,7,11,13,43}
  let value31 : ℕ → ℚ := fun
    | 3 => 18691589/12500000
    | 7 => 125490197/100000000
    | 11 => 56074767/50000000
    | 13 => 54901961/50000000
    | 43 => 102803739/100000000
    | _ => 1
  let stop31 : ℕ → ℕ := fun
    | 7 => 4
    | 11 => 7
    | 13 => 8
    | 43 => 10
    | _ => 1

  have force31 {a e : ℕ} {P : Finset ℕ}
      (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17 : 17 ∉ P)
      (E : (2^a+1)*(1+17^e)* ∏ p ∈ P, (p+1) = 2^(a+1)*17^e* ∏ p ∈ P, p)
      (ha : 20 ≤ a) (he : 4 ≤ e) (h11 : 11 ∈ P) : 31 ∈ P := by
    exact exclude hP h17 E ha he h11 31 (by decide) rows31 value31 stop31
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by dsimp only [Eligible, Screen, tested, trial]; decide +kernel)
      (by norm_num [roots, Finset.prod_insert, Finset.prod_singleton, weight, rows31, value31, B, tail, Finset.prod_range_succ, tailPart, cut])

  let rows43 : Finset ℕ := {3,7,11,13,31,61,67,103,127,271,487,541,823,1087}
  let value43 : ℕ → ℚ := fun
    | 3 => 73563219/50000000
    | 7 => 124441747/100000000
    | 11 => 27586207/25000000
    | 13 => 425338/390625
    | 31 => 6572529/6250000
    | 61 => 101874199/100000000
    | 67 => 101682243/100000000
    | 103 => 50554459/50000000
    | 127 => 1008867/1000000
    | 271 => 50300509/50000000
    | 487 => 50115533/50000000
    | 541 => 100231161/100000000
    | 823 => 25034179/25000000
    | 1087 => 25025877/25000000
    | _ => 1
  let stop43 : ℕ → ℕ := fun
    | 7 => 4
    | 11 => 16
    | 13 => 15
    | 31 => 4
    | 61 => 15
    | 67 => 16
    | 103 => 15
    | 127 => 16
    | 271 => 4
    | 487 => 16
    | 541 => 8
    | 823 => 16
    | 1087 => 16
    | _ => 1

  have force43 {a e : ℕ} {P : Finset ℕ}
      (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17 : 17 ∉ P)
      (E : (2^a+1)*(1+17^e)* ∏ p ∈ P, (p+1) = 2^(a+1)*17^e* ∏ p ∈ P, p)
      (ha : 20 ≤ a) (he : 4 ≤ e) (h11 : 11 ∈ P) : 43 ∈ P := by
    exact exclude hP h17 E ha he h11 43 (by decide) rows43 value43 stop43
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by dsimp only [Eligible, Screen, tested, trial]; decide +kernel)
      (by norm_num [roots, Finset.prod_insert, Finset.prod_singleton, weight, rows43, value43, B, tail, Finset.prod_range_succ, tailPart, cut])

  let rows61 : Finset ℕ := {3,7,11,13,31,43,67,103,127,271,541,823,1087}
  let value61 : ℕ → ℚ := fun
    | 3 => 149271139/100000000
    | 7 => 124441747/100000000
    | 11 => 55976677/50000000
    | 13 => 425338/390625
    | 31 => 4145749/4000000
    | 43 => 102623907/100000000
    | 67 => 101682243/100000000
    | 103 => 50554459/50000000
    | 127 => 1008867/1000000
    | 271 => 50300509/50000000
    | 541 => 100231161/100000000
    | 823 => 25034179/25000000
    | 1087 => 25025877/25000000
    | _ => 1
  let stop61 : ℕ → ℕ := fun
    | 7 => 4
    | 11 => 8
    | 13 => 15
    | 31 => 16
    | 43 => 16
    | 67 => 16
    | 103 => 15
    | 127 => 16
    | 271 => 4
    | 541 => 8
    | 823 => 16
    | 1087 => 16
    | _ => 1

  have force61 {a e : ℕ} {P : Finset ℕ}
      (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17 : 17 ∉ P)
      (E : (2^a+1)*(1+17^e)* ∏ p ∈ P, (p+1) = 2^(a+1)*17^e* ∏ p ∈ P, p)
      (ha : 20 ≤ a) (he : 4 ≤ e) (h11 : 11 ∈ P) : 61 ∈ P := by
    exact exclude hP h17 E ha he h11 61 (by decide) rows61 value61 stop61
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by dsimp only [Eligible, Screen, tested, trial]; decide +kernel)
      (by norm_num [roots, Finset.prod_insert, Finset.prod_singleton, weight, rows61, value61, B, tail, Finset.prod_range_succ, tailPart, cut])

  let rows67 : Finset ℕ := {3,7,11,13,31,43,61,103,127,271,487,541}
  let value67 : ℕ → ℚ := fun
    | 3 => 149271139/100000000
    | 7 => 31143553/25000000
    | 11 => 55976677/50000000
    | 13 => 21800487/20000000
    | 31 => 6572529/6250000
    | 43 => 102623907/100000000
    | 61 => 101874199/100000000
    | 103 => 50608273/50000000
    | 127 => 1008867/1000000
    | 271 => 50300509/50000000
    | 487 => 50115533/50000000
    | 541 => 100231161/100000000
    | _ => 1
  let stop67 : ℕ → ℕ := fun
    | 7 => 4
    | 11 => 8
    | 13 => 13
    | 31 => 4
    | 43 => 16
    | 61 => 15
    | 103 => 8
    | 127 => 16
    | 271 => 4
    | 487 => 16
    | 541 => 8
    | _ => 1

  have force67 {a e : ℕ} {P : Finset ℕ}
      (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17 : 17 ∉ P)
      (E : (2^a+1)*(1+17^e)* ∏ p ∈ P, (p+1) = 2^(a+1)*17^e* ∏ p ∈ P, p)
      (ha : 20 ≤ a) (he : 4 ≤ e) (h11 : 11 ∈ P) : 67 ∈ P := by
    exact exclude hP h17 E ha he h11 67 (by decide) rows67 value67 stop67
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by dsimp only [Eligible, Screen, tested, trial]; decide +kernel)
      (by norm_num [roots, Finset.prod_insert, Finset.prod_singleton, weight, rows67, value67, B, tail, Finset.prod_range_succ, tailPart, cut])

  let rows103 : Finset ℕ := {3,7,11,13,31,43,61,67,127,271,487,541,577,1087,1153}
  let value103 : ℕ → ℚ := fun
    | 3 => 29784759/20000000
    | 7 => 12335601/10000000
    | 11 => 55846423/50000000
    | 13 => 26984127/25000000
    | 31 => 52573483/50000000
    | 43 => 25596277/25000000
    | 61 => 101861123/100000000
    | 67 => 50793651/50000000
    | 127 => 50403623/50000000
    | 271 => 50300509/50000000
    | 487 => 100218201/100000000
    | 541 => 100231161/100000000
    | 577 => 50131183/50000000
    | 1087 => 100094299/100000000
    | 1153 => 100088901/100000000
    | _ => 1
  let stop103 : ℕ → ℕ := fun
    | 7 => 4
    | 11 => 8
    | 13 => 68
    | 31 => 4
    | 43 => 80
    | 61 => 16
    | 67 => 32
    | 127 => 80
    | 271 => 4
    | 487 => 32
    | 541 => 8
    | 577 => 4
    | 1087 => 80
    | 1153 => 80
    | _ => 1

  have force103 {a e : ℕ} {P : Finset ℕ}
      (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17 : 17 ∉ P)
      (E : (2^a+1)*(1+17^e)* ∏ p ∈ P, (p+1) = 2^(a+1)*17^e* ∏ p ∈ P, p)
      (ha : 20 ≤ a) (he : 4 ≤ e) (h11 : 11 ∈ P) : 103 ∈ P := by
    exact exclude hP h17 E ha he h11 103 (by decide) rows103 value103 stop103
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by dsimp only [Eligible, Screen, tested, trial]; decide +kernel)
      (by norm_num [roots, Finset.prod_insert, Finset.prod_singleton, weight, rows103, value103, B, tail, Finset.prod_range_succ, tailPart, cut])

  let rows127 : Finset ℕ := {3,7,11,13,31,43,61,67,103,271,487,541,577,823,1087,1153,2143}
  let value127 : ℕ → ℚ := fun
    | 3 => 14890647/10000000
    | 7 => 124425869/100000000
    | 11 => 27919963/25000000
    | 13 => 21774527/20000000
    | 31 => 52573483/50000000
    | 43 => 102373197/100000000
    | 61 => 101861123/100000000
    | 67 => 25385323/25000000
    | 103 => 50548009/50000000
    | 271 => 50300509/50000000
    | 487 => 100218201/100000000
    | 541 => 100231161/100000000
    | 577 => 100261931/100000000
    | 823 => 5006197/5000000
    | 1087 => 50046919/50000000
    | 1153 => 100088467/100000000
    | 2143 => 100048037/100000000
    | _ => 1
  let stop127 : ℕ → ℕ := fun
    | 7 => 4
    | 11 => 8
    | 13 => 15
    | 31 => 4
    | 43 => 100
    | 61 => 16
    | 67 => 63
    | 103 => 16
    | 271 => 4
    | 487 => 32
    | 541 => 8
    | 577 => 4
    | 823 => 100
    | 1087 => 100
    | 1153 => 100
    | 2143 => 68
    | _ => 1

  have force127 {a e : ℕ} {P : Finset ℕ}
      (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17 : 17 ∉ P)
      (E : (2^a+1)*(1+17^e)* ∏ p ∈ P, (p+1) = 2^(a+1)*17^e* ∏ p ∈ P, p)
      (ha : 20 ≤ a) (he : 4 ≤ e) (h11 : 11 ∈ P) : 127 ∈ P := by
    exact exclude hP h17 E ha he h11 127 (by decide) rows127 value127 stop127
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by dsimp only [Eligible, Screen, tested, trial]; decide +kernel)
      (by norm_num [roots, Finset.prod_insert, Finset.prod_singleton, weight, rows127, value127, B, tail, Finset.prod_range_succ, tailPart, cut])
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17^e → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by decide)).mp (hc.dvd_of_dvd_pow hd))
  have h3 := (facts hP hK E).1 3 (by decide) (by decide) (by decide) 11 h11 (by decide)
  have h7 := force7 hP h17 E ha he h11
  have h13 := force13 hP h17 E ha he h11
  have h31 := force31 hP h17 E ha he h11
  have h43 := force43 hP h17 E ha he h11
  have h61 := force61 hP h17 E ha he h11
  have h67 := force67 hP h17 E ha he h11
  have h103 := force103 hP h17 E ha he h11
  have h127 := force127 hP h17 E ha he h11
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma no_seed (x t : ℕ) (ht : Even t) : ¬ 127 ∣ 1+x^t := by
  obtain ⟨k,hk⟩ := ht
  intro h
  have hsq : 127 ∣ 1+(x^k)^2 := by simpa [hk,pow_add,pow_two] using h
  have hzero := Nat.mod_eq_zero_of_dvd hsq
  rw [Nat.add_mod,Nat.pow_mod] at hzero
  have tab : ∀ j : Fin 127, (1+j.val^2)%127 ≠ 0 := by decide
  exact tab ⟨x^k%127,Nat.mod_lt _ (by decide)⟩ (by simpa [Nat.add_mod] using hzero)

/-- A supplier of 127 is unique. Below 34543 there are exactly two possibilities
after imposing closure, squarefreeness, and the lower bound from the core. -/
private lemma source {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+17^e)* ∏ p ∈ P, (p+1) = 2^(a+1)*17^e* ∏ p ∈ P, p)
    (hAe : Even a) (hEe : Even e) (sub : ({3,7,11,13,31,43,61,67,103,127} : Finset ℕ) ⊆ P) :
    (15493 ∈ P ∧ 487 ∉ P) ∨ (26161 ∈ P ∧ 823 ∉ P) ∨
      (15493 ∉ P ∧ 26161 ∉ P ∧ ∃ p ∈ P, 34543 ≤ p ∧ 127 ∣ p+1) := by
  let core : Finset ℕ := ({3,7,11,13,31,43,61,67,103,127} : Finset ℕ)
  let trial : Finset ℕ := {2,3,5,7,11,13,17,23,29,37,41,59,67,71,73,97,191}
  let Screen (p : ℕ) : Prop := 2 ≤ p ∧ ∀ d ∈ trial, d ∣ p → d = p
  have screen_of_prime {p : ℕ} (hp : p.Prime) : Screen p := by
    have ok : ∀ d ∈ trial, d ≠ 1 := by decide
    exact ⟨hp.two_le,fun d hd h => ((Nat.dvd_prime hp).mp h).resolve_left (ok d hd)⟩

  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17^e → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨close,_,uniq,_,_,sq,_,_⟩ := facts hP hK E
  have hp127 := sub (show 127 ∈ core by decide)
  have pr : Nat.Prime 127 := by decide
  have hd : 127 ∣ (2^a+1)*(1+17^e)* ∏ p ∈ P, (p+1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun p : ℕ => p) hp127).mul_left _
  have hd' := (pr.dvd_mul.mp hd).resolve_left (fun h => (pr.dvd_mul.mp h).elim
    (by simpa only [Nat.add_comm] using no_seed 2 a hAe) (no_seed 17 e hEe))
  obtain ⟨p,hp,hdiv⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp hd'
  by_cases x : 15493 ∈ P
  · left
    refine ⟨x,fun h => ?_⟩
    have := uniq 61 (by decide) (by decide) (by decide) 15493 x 487 h (by decide) (by decide)
    omega
  by_cases y : 26161 ∈ P
  · right; left
    refine ⟨y,fun h => ?_⟩
    have := uniq 103 (by decide) (by decide) (by decide) 26161 y 823 h (by decide) (by decide)
    omega
  right; right
  refine ⟨x,y,p,hp,?_,hdiv⟩
  have noSmall (d : ℕ) (hd : d ∈ ({5,29,37,73} : Finset ℕ)) : d ∉ P := by
    intro hdP
    have tab : ∀ d ∈ ({5,29,37,73} : Finset ℕ), d ∉ core ∧ d ≤ 132 := by decide
    obtain ⟨out,low⟩ := tab d hd
    apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.lower_kill
      hP (by decide : Nat.Prime 17) E (S := insert d core) (Finset.insert_subset hdP sub)
    rw [Finset.prod_insert out]
    have hpos : (0 : ℚ) < d := by exact_mod_cast (hP d hdP).1.pos
    have dle : (d : ℚ) ≤ 132 := by exact_mod_cast low
    have limit : (2:ℚ) ≤ (1+1/132)* ∏ q ∈ core, (1+1/(q:ℚ)) := by
      norm_num [core,Finset.prod_insert,Finset.prod_singleton]
    exact limit.trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (one_div_le_one_div_of_le hpos dle) 1) (Finset.prod_nonneg fun _ _ => by positivity))
  have forbidden (d : ℕ) (hd : d ∈ ({3,5,7,13,29,31,37,73} : Finset ℕ)) : ¬ d ∣ p+1 := by
    intro hdp
    have classify : ∀ d ∈ ({3,5,7,13,29,31,37,73} : Finset ℕ), d.Prime ∧ d ≠ 2 ∧
        d ∉ ({17} : Finset ℕ) ∧ (d ∈ ({5,29,37,73} : Finset ℕ) ∨ ∃ z ∈ core, d ∣ z+1) := by decide
    obtain ⟨hdp',h2,h17,hs | ⟨z,hz,hzd⟩⟩ := classify d hd
    · exact noSmall d hs (close d hdp' h2 h17 p hp hdp)
    · have eq := uniq d hdp' h2 h17 p hp z (sub hz) hdp hzd
      have impossible : ∀ z ∈ core, ¬ 127 ∣ z+1 := by decide
      exact impossible z hz (eq ▸ hdiv)
  by_contra! low
  obtain ⟨k,hk⟩ := hdiv
  have hk' : k < 272 := by omega
  have eq : 127*k-1 = p := by omega
  have tab : ∀ j : Fin 272, let t := 127*j.val-1
      (∀ d ∈ ({3,5,7,13,29,31,37,73} : Finset ℕ), ¬ d ∣ t+1) →
      ¬ (127*127) ∣ t+1 → t ≠ 15493 → t ≠ 26161 → ¬ Screen t := by
    dsimp only [Screen, trial]
    decide +kernel
  have hsq := sq 127 pr (by decide) (by decide) p hp
  have hh := tab ⟨k,hk'⟩
  dsimp only at hh
  rw [eq] at hh
  exact hh forbidden hsq (fun eq' => x (eq' ▸ hp)) (fun eq' => y (eq' ▸ hp)) (screen_of_prime (hP p hp).1)

/-- Necessary conditions for a large candidate in the repeated-17, 11-divisible case.
This theorem is independent of the three remaining uniform bounds. -/
theorem ten_primes_and_supplier {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (he : n.factorization 17 % 256 = 0) (ha : padicValNat 2 n % 8 = 4)
    (h11n : 11 ∣ n) (large : 20 ≤ padicValNat 2 n) :
    (∀ q ∈ ({3,7,11,13,31,43,61,67,103,127} : Finset ℕ), q ∣ n) ∧
    ((15493 ∣ n ∧ ¬ 487 ∣ n) ∨ (26161 ∣ n ∧ ¬ 823 ∣ n) ∨
      (¬ 15493 ∣ n ∧ ¬ 26161 ∣ n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 34543 ≤ p ∧ 127 ∣ p+1)) := by
  classical
  have pr : Nat.Prime 17 := by decide
  have he2 := (pr.pow_dvd_iff_le_factorization h.2.ne').mp ((rep 17).mpr rfl).2.2
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated h.2.ne' rep
  obtain ⟨hP,E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨pr,hzn,h.2.ne'⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({17} : Finset ℕ))
  have hn (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2).2.1
  have hm (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h17 : p ≠ 17) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩⟩,
      by simpa using h17⟩
  have h17 : 17 ∉ P := fun h => (Finset.mem_filter.mp h).2 (by simp)
  have h11 := hm 11 (by decide) (by decide) (by decide) h11n
  let core : Finset ℕ := ({3,7,11,13,31,43,61,67,103,127} : Finset ℕ)
  have sub := forced_core hP h17 E large (by omega) h11
  have coreN : ∀ q ∈ core, q ∣ n := fun q hq => hn q (sub hq)
  have hAe : Even (padicValNat 2 n) := Nat.even_iff.mpr (by omega)
  have hEe : Even (n.factorization 17) := Nat.even_iff.mpr (by omega)
  refine ⟨coreN,?_⟩
  rcases source hP E hAe hEe sub with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2,p,hp,hsize,hdiv⟩
  · exact Or.inl ⟨hn _ h1,fun d => h2 (hm 487 (by norm_num) (by decide) (by decide) d)⟩
  · exact Or.inr (Or.inl ⟨hn _ h1,fun d => h2 (hm 823 (by norm_num) (by decide) (by decide) d)⟩)
  · exact Or.inr (Or.inr ⟨fun d => h1 (hm 15493 (by norm_num) (by decide) (by decide) d),
      fun d => h2 (hm 26161 (by norm_num) (by decide) (by decide) d),
      p,(hP p hp).1,hn p hp,hsize,hdiv⟩)


theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2.H2 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max 19 (max A (max B C)),fun n h rep he ha h3 h11n => ?_⟩
  by_cases low : padicValNat 2 n ≤ 19
  · omega
  obtain ⟨primes,cases⟩ := ten_primes_and_supplier h rep he ha h11n (by omega)
  rcases cases with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y,z⟩
  · have := hA n h rep he ha h3 primes x y
    omega
  · have := hB n h rep he ha h3 primes x y
    omega
  · have := hC n h rep he ha h3 primes x y z
    omega

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1
