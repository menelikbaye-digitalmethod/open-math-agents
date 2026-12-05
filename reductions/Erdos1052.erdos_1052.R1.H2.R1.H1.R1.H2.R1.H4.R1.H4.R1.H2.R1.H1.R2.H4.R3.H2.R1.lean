import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3
/-! In the 11 and 13 branch, absence of 271 forces all of 487, 577, and 823.
The path estimates refine the finite-leaf argument of PR 52682. A separate
generalized Fermat argument forces a prime divisor above one million for
any positive 17-adic exponent divisible by 256. A squarefree product
argument gives a growing bound for any sole repeated odd prime whose
exponent is even. The source of 271 and
the uniqueness of the sources of 61 and 103 yield the remaining cases. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen kernel_balance_one one_add_le_B two_pow_mul_pow_of_odd_primes_eq fiber_bound zleaf_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (far_step kk_le table_close)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 11 ∣ n → 13 ∣ n → ¬ 5 ∣ n →
    (∃ q : ℕ, q.Prime ∧ 1000000 < q ∧ 512 ∣ q-1 ∧ q ∣ 17^(n.factorization 17)+1 ∧ q ∣ n) →
    (∀ t w : ℕ, Odd w → n.factorization 17 = 2^t*w →
      ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ∣ 17^(n.factorization 17)+1 ∧ 2*(2^t)^2 < (t+1)*q) →
    271 ∣ n → 541 ∣ n → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 11 ∣ n → 13 ∣ n → ¬ 5 ∣ n →
    (∃ q : ℕ, q.Prime ∧ 1000000 < q ∧ 512 ∣ q-1 ∧ q ∣ 17^(n.factorization 17)+1 ∧ q ∣ n) →
    (∀ t w : ℕ, Odd w → n.factorization 17 = 2^t*w →
      ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ∣ 17^(n.factorization 17)+1 ∧ 2*(2^t)^2 < (t+1)*q) →
    271 ∣ n → ¬ 541 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 11923 ≤ p ∧ 271 ∣ p+1) → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    (padicValNat 2 n).Coprime 4849845 → 7 ∣ n → 11 ∣ n → 13 ∣ n → ¬ 5 ∣ n →
    (∃ q : ℕ, q.Prime ∧ 1000000 < q ∧ 512 ∣ q-1 ∧ q ∣ 17^(n.factorization 17)+1 ∧ q ∣ n) →
    (∀ t w : ℕ, Odd w → n.factorization 17 = 2^t*w →
      ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ∣ 17^(n.factorization 17)+1 ∧ 2*(2^t)^2 < (t+1)*q) →
    ¬ 271 ∣ n → 487 ∣ n → 577 ∣ n → 823 ∣ n → ¬ 15493 ∣ n → ¬ 26161 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 15583 ≤ p ∧ 487 ∣ p+1) →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 110281 ≤ p ∧ 823 ∣ p+1) → padicValNat 2 n ≤ A

section

set_option maxRecDepth 30000 in
set_option maxHeartbeats 32000000 in
private lemma missing_271 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17 : 17 ∉ P)
    (E : (2^a+1)*(1+17^e)* ∏ p ∈ P, (p+1) = 2^(a+1)*17^e* ∏ p ∈ P, p)
    (ha : 20 ≤ a) (he : 4 ≤ e) (h11 : 11 ∈ P) (h13 : 13 ∈ P) (miss : 271 ∉ P) :
    487 ∈ P ∧ 577 ∈ P ∧ 823 ∈ P := by
  /- Finite part of the primes of the form 2^k 17^j - 1. -/
  let roots : Finset ℕ := {3,7,31,67,127,271,577,1087,2311,8191,78607,131071,524287,1114111,2367487,2672671}
  let cut (j : ℕ) := 22 - 4*j
  let tailPart (j : ℕ) : ℚ :=
    if j < 6 then let u : ℚ := 2^(cut j)*17^j; u/(u-2)
    else 17^6/(17^6-3)
  let tail : ℚ := ∏ j ∈ Finset.range 7, tailPart j

  have short_leaf {k j q : ℕ} (hj : j < 6) (hk : 1 ≤ k) (hcut : k ≤ cut j)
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
    have fiber (j : ℕ) (hj : j ∈ Finset.range 7) :
        ∏ x ∈ S.filter (fun x => min (J x) 6 = j), β x ≤ tailPart j := by
      let T := S.filter (fun x => min (J x) 6 = j)
      have ht (x : ℕ) (hx : x ∈ T) := Finset.mem_filter.mp hx
      have major := Finset.prod_le_prod (fun x (hx : x ∈ T) => (hw x (hs x (ht x hx).1).1).1)
        (fun x (hx : x ∈ T) => (hw x (hs x (ht x hx).1).1).2)
      apply major.trans
      by_cases low : j < 6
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
      · have hj4 : j = 6 := by have := Finset.mem_range.mp hj; omega
        have b := zleaf_bound (z := 17) (by decide) 6 (by decide) T (fun x hx => by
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
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun x => min (J x) 6) (t := Finset.range 7)
        (fun x _ => Finset.mem_range.mpr (by omega))]
      exact Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun x hx =>
        (hw x (hs x (Finset.mem_filter.mp hx).1).1).1) fiber
    have hmult := mul_le_mul hsmall htail
      (Finset.prod_nonneg fun x hx => (hw x (hs x hx).1).1)
      (Finset.prod_nonneg fun x hx => (zero_le_one.trans (hr x hx)))
    simpa only [S,Finset.prod_filter_mul_prod_filter_not] using hmult
  let trial : Finset ℕ := {2,3,5,7,11,13,17,23,29,31,37,41,47,73,181,191,233,263,379}
  let Screen (p : ℕ) : Prop := 2 ≤ p ∧ ∀ d ∈ trial, d ∣ p → d = p
  have screen_of_prime {p : ℕ} (hp : p.Prime) : Screen p := by
    have ok : ∀ d ∈ trial, d ≠ 1 := by decide
    exact ⟨hp.two_le,fun d hd h => ((Nat.dvd_prime hp).mp h).resolve_left (ok d hd)⟩

  let B (p : ℕ) : ℚ := ((p : ℚ)+1)/(p-1)
  let step (c : ℕ) : ℚ := 1+1/(c : ℚ)
  let tested : Finset ℕ := {5,11,13,19,23,29,31,37,41,43,53,61,67,71,83,101,103,127,181}
  let banned : Finset ℕ := {47,59,73,79,97,109,157,163,211}
  let Eligible (f c p : ℕ) : Prop :=
    p ≠ 17 ∧ p ≠ 2 ∧ p ≠ f ∧ p ≠ 271 ∧ ¬ f ∣ p+1 ∧ ¬ 271 ∣ p+1 ∧
    (3 ∣ p+1 → p = 11) ∧ (7 ∣ p+1 → p = 13) ∧ Screen p ∧
    (∀ d ∈ banned, ¬ d ∣ p+1) ∧ (∀ d ∈ tested, ¬ d*d ∣ p+1 ∧ (d ∣ p+1 → c ≤ d))
  let weight (f : ℕ) (S : Finset ℕ) (w : ℕ → ℚ) (p : ℕ) : ℚ :=
    if p = f ∨ p = 271 then 1 else if p ∈ S then w p else B p

  /- Each finite row bounds a path beginning at c. Past its cutoff the general
  bound B is decreasing. Before the cutoff only eligible prime successors count.
  Uniqueness fixes the successor of 3 at 11. -/
  have exclude {a e : ℕ} {P : Finset ℕ}
      (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h17 : 17 ∉ P)
      (E : (2^a+1)*(1+17^e)* ∏ p ∈ P, (p+1) = 2^(a+1)*17^e* ∏ p ∈ P, p)
      (ha : 20 ≤ a) (he : 4 ≤ e) (h11 : 11 ∈ P) (h13 : 13 ∈ P) (miss : 271 ∉ P)
      (f : ℕ) (hf : f.Prime ∧ f ≠ 2 ∧ f ≠ 17)
      (S : Finset ℕ) (w : ℕ → ℚ) (cutoff : ℕ → ℕ)
      (base : ∀ c ∈ S, step c ≤ w c ∧ w c ≤ B c)
      (rootOK : ∀ c ∈ roots, 1 ≤ weight f S w c)
      (three : step 3 * weight f S w 11 ≤ weight f S w 3)
      (seven : step 7 * weight f S w 13 ≤ weight f S w 7)
      (far : ∀ c ∈ S, c ≠ 3 → c ≠ 7 → 2 ≤ c * cutoff c - 1 ∧
        step c * B (c * cutoff c - 1) ≤ weight f S w c)
      (near : ∀ c ∈ S, c ≠ 3 → c ≠ 7 → ∀ k : Fin (cutoff c), Eligible f c (c*k.val-1) →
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
    have only13 (p : ℕ) (hp : p ∈ P) (hd : 7 ∣ p+1) : p = 13 :=
      uniq 7 (by decide) (by decide) (by decide) p hp 13 h13 hd (by decide)
    have no5 : 5 ∉ P := fun h5 => by have := only11 5 h5 (by decide); omega
    have forbidden : ∀ d ∈ banned, d ∉ P := by
      have block (d q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (h17' : q ≠ 17)
          (hd : q ∣ d+1) (out : q ∉ P) : d ∉ P :=
        fun h => out (close q hq h2 (by simpa using h17') d h hd)
      have b41 : 41 ∉ P := fun h => by have := only11 41 h (by decide); omega
      have b47 : 47 ∉ P := fun h => by have := only11 47 h (by decide); omega
      have b53 : 53 ∉ P := fun h => by have := only11 53 h (by decide); omega
      have b59 : 59 ∉ P := fun h => by have := only11 59 h (by decide); omega
      have b97 : 97 ∉ P := fun h => by have := only13 97 h (by decide); omega
      have b19 := block 19 5 (by norm_num) (by decide) (by decide) (by decide) no5
      have b37 := block 37 19 (by norm_num) (by decide) (by decide) (by decide) b19
      have b73 := block 73 37 (by norm_num) (by decide) (by decide) (by decide) b37
      have b79 := block 79 5 (by norm_num) (by decide) (by decide) (by decide) no5
      have b109 := block 109 5 (by norm_num) (by decide) (by decide) (by decide) no5
      have b157 := block 157 79 (by norm_num) (by decide) (by decide) (by decide) b79
      have b163 := block 163 41 (by norm_num) (by decide) (by decide) (by decide) b41
      have b211 := block 211 53 (by norm_num) (by decide) (by decide) (by decide) b53
      intro d hd
      simp only [banned,Finset.mem_insert,Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have bounds (p : ℕ) (hp : p ∈ P) :
        1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/(p-1) := by
      have hp' : p ≠ f := fun h => absent (h ▸ hp)
      have hp271 : p ≠ 271 := fun eq => miss (eq ▸ hp)
      by_cases hS : p ∈ S
      · simpa [β,weight,hp',hp271,hS,step,B] using base p hS
      · simpa [β,weight,hp',hp271,hS,B] using
          (show 1+1/(p:ℚ) ≤ ((p:ℚ)+1)/(p-1) ∧ _ ≤ _ from
            ⟨one_add_le_B (hP p hp).1.two_le, le_refl (((p:ℚ)+1)/(p-1))⟩)
    have td : ∀ d ∈ tested, d.Prime ∧ d ≠ 2 ∧ d ∉ ({17} : Finset ℕ) := by decide
    have edge : ∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 →
        (∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({17} : Finset ℕ) → d ∣ p+1 → c ≤ d) →
        β c ≠ ((c:ℚ)+1)/(c-1) → (1+1/(c:ℚ))*β p ≤ β c := by
      intro p hp c hc hd least changed
      have hS : c ∈ S := by
        by_contra hn
        exact changed (by simp [β,weight,B,hn,show c ≠ f from fun eq => absent (eq ▸ hc),show c ≠ 271 from fun eq => miss (eq ▸ hc)])
      by_cases three' : c = 3
      · subst c
        change step 3 * weight f S w p ≤ weight f S w 3
        simpa only [only11 p hp hd] using three
      by_cases seven' : c = 7
      · subst c
        change step 7 * weight f S w p ≤ weight f S w 7
        simpa only [only13 p hp hd] using seven
      obtain ⟨k,hk⟩ := hd
      have farrow := far c hS three' seven'
      by_cases high : cutoff c ≤ k
      · have bound := Nat.mul_le_mul_left c high
        exact far_step farrow.1 (show c*cutoff c-1 ≤ p by omega) (bounds p hp).2 farrow.2
      have eligible : Eligible f c p := by
        refine ⟨fun h => h17 (h ▸ hp),(hP p hp).2,fun h => absent (h ▸ hp),fun h => miss (h ▸ hp),
          fun h => absent (close f hf.1 hf.2.1 (by simpa using hf.2.2) p hp h),
          fun h => miss (close 271 (by norm_num) (by decide) (by decide) p hp h),only11 p hp,only13 p hp,
          screen_of_prime (hP p hp).1,?_,?_⟩
        · have bd : ∀ d ∈ banned, d.Prime ∧ d ≠ 2 ∧ d ∉ ({17} : Finset ℕ) := by decide
          intro d hd hdvd
          obtain ⟨hpr,h2,hx⟩ := bd d hd
          exact forbidden d hd (close d hpr h2 hx p hp hdvd)
        · intro d h
          obtain ⟨hpr,h2,hn⟩ := td d h
          exact ⟨square d hpr h2 hn p hp,least d hpr h2 hn⟩
      have ep : c*k-1 = p := by omega
      change step c * weight f S w p ≤ weight f S w c
      simpa only [ep] using near c hS three' seven' ⟨k,by omega⟩ (by simpa only [ep] using eligible)
    obtain ⟨L,sub,hl,hm⟩ := master_gen hP hK (by positivity) E β bounds edge
    have bound := leaves β (fun p hp => hP p (sub hp))
      (fun p hp c hpr h2 hd => Finset.mem_singleton.mp (hl p hp c hpr h2 hd))
      (fun p hp => ⟨(show (0:ℚ) ≤ 1+1/(p:ℚ) by positivity).trans (bounds p (sub hp)).1,
        (bounds p (sub hp)).2⟩) rootOK
    have total := hm.trans (mul_le_mul_of_nonneg_left bound (by positivity))
    have tailpos : (0 : ℚ) ≤ tail := by norm_num [tail,Finset.prod_range_succ,tailPart,cut]
    exact table_close ha total (by positivity) (kk_le (by decide : 1 ≤ 17) (le_refl 17) he)
      (Finset.prod_nonneg fun x hx => zero_le_one.trans (rootOK x hx)) tailpos (le_refl _) cap
  let S487 : Finset ℕ := {3,7,11,13,31,43,61,67,103,127,577,823,1087,1153,1951,2143,5503}
  let row487 : ℕ → ℚ × ℕ := fun
    | 3 => (14887183067/10000000000,1)
    | 7 => (1555304439/1250000000,1)
    | 11 => (111653873/100000000,8)
    | 13 => (10887131073/10000000000,15)
    | 31 => (10252467/9765625,4)
    | 43 => (5117469179/5000000000,200)
    | 61 => (317826477/312500000,52)
    | 67 => (1269266137/1250000000,63)
    | 103 => (10109478853/10000000000,16)
    | 127 => (5039766911/5000000000,200)
    | 577 => (1253269369/1250000000,4)
    | 823 => (400490893/400000000,200)
    | 1087 => (5004645857/5000000000,200)
    | 1153 => (10008808663/10000000000,128)
    | 1951 => (625400487/625000000,8)
    | 2143 => (2501200917/2500000000,68)
    | 5503 => (1250233831/1250000000,68)
    | _ => (1,1)
  have h487 : 487 ∈ P := by
    exact exclude hP h17 E ha he h11 h13 miss 487 (by norm_num) S487 (fun c => (row487 c).1) (fun c => (row487 c).2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by dsimp only [Eligible, Screen, trial, tested, banned]; decide +kernel)
      (by norm_num [roots, Finset.prod_insert, Finset.prod_singleton, weight, S487, row487, B,
        tail, Finset.prod_range_succ, tailPart, cut])
  let S577 : Finset ℕ := {3,7,11,13,31,43,61,67,103,127,487,823,1087}
  let row577 : ℕ → ℚ × ℕ := fun
    | 3 => (14891869699/10000000000,1)
    | 7 => (622132003/500000000,1)
    | 11 => (5584451137/5000000000,8)
    | 13 => (2721827513/2500000000,15)
    | 31 => (2102939289/2000000000,4)
    | 43 => (10238160417/10000000000,85)
    | 61 => (10186112181/10000000000,16)
    | 67 => (10158730159/10000000000,32)
    | 103 => (1263705631/1250000000,16)
    | 127 => (5040303901/5000000000,85)
    | 487 => (10021820049/10000000000,32)
    | 823 => (5006218461/5000000000,85)
    | 1087 => (5004708149/5000000000,85)
    | _ => (1,1)
  have h577 : 577 ∈ P := by
    exact exclude hP h17 E ha he h11 h13 miss 577 (by norm_num) S577 (fun c => (row577 c).1) (fun c => (row577 c).2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by dsimp only [Eligible, Screen, trial, tested, banned]; decide +kernel)
      (by norm_num [roots, Finset.prod_insert, Finset.prod_singleton, weight, S577, row577, B,
        tail, Finset.prod_range_succ, tailPart, cut])
  let S823 : Finset ℕ := {3,7,11,13,31,43,61,67,103,127,487,577,1087,1153,2143,2311,4621,5503,8191,9241,13183,15583,16381,18481,34543,78607}
  let row823 : ℕ → ℚ × ℕ := fun
    | 3 => (14886505151/10000000000,1)
    | 7 => (6214077431/5000000000,1)
    | 11 => (11164878863/10000000000,8)
    | 13 => (679664719/625000000,16)
    | 31 => (2102806447/2000000000,4)
    | 43 => (10234472291/10000000000,249)
    | 61 => (10185468727/10000000000,16)
    | 67 => (1269266137/1250000000,63)
    | 103 => (403915033/400000000,249)
    | 127 => (10079109289/10000000000,430)
    | 487 => (10021186973/10000000000,64)
    | 577 => (1253269369/1250000000,4)
    | 1087 => (500463367/500000000,272)
    | 1153 => (10008808663/10000000000,128)
    | 2143 => (2501200917/2500000000,68)
    | 2311 => (2502037573/2500000000,3)
    | 4621 => (10003821507/10000000000,3)
    | 5503 => (1250233831/1250000000,68)
    | 8191 => (10001835881/10000000000,4)
    | 9241 => (5000828557/5000000000,4)
    | 13183 => (2000156173/2000000000,68)
    | 15583 => (10000651753/10000000000,128)
    | 16381 => (10000614953/10000000000,272)
    | 18481 => (10000574917/10000000000,32)
    | 34543 => (10000361871/10000000000,8)
    | 78607 => (10000127807/10000000000,430)
    | _ => (1,1)
  have h823 : 823 ∈ P := by
    exact exclude hP h17 E ha he h11 h13 miss 823 (by norm_num) S823 (fun c => (row823 c).1) (fun c => (row823 c).2)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by dsimp only [Eligible, Screen, trial, tested, banned]; decide +kernel)
      (by norm_num [roots, Finset.prod_insert, Finset.prod_singleton, weight, S823, row823, B,
        tail, Finset.prod_range_succ, tailPart, cut])
  exact ⟨h487,h577,h823⟩

private lemma supplier {a e q : ℕ} {P : Finset ℕ}
    (E : (2^a+1)*(1+17^e)* ∏ p ∈ P, (p+1) = 2^(a+1)*17^e* ∏ p ∈ P, p)
    (hq : q.Prime) (h4 : q%4 = 3) (hm : q ∈ P) (hA : Even a) (hE : Even e) :
    ∃ p ∈ P, q ∣ p+1 := by
  have : Fact q.Prime := ⟨hq⟩
  have noSeed (x t : ℕ) (ht : Even t) : ¬ q ∣ 1+x^t := by
    rintro hd
    obtain ⟨k,hk⟩ := ht
    have zero := (ZMod.natCast_eq_zero_iff (1+x^t) q).mpr hd
    push_cast at zero
    apply (ZMod.mod_four_ne_three_of_sq_eq_neg_one (p := q) (y := (x : ZMod q)^k) ?_) h4
    rw [pow_two, ← pow_add, ← hk]
    linear_combination zero
  have hd : q ∣ (2^a+1)*(1+17^e)* ∏ p ∈ P, (p+1) := by
    rw [E]
    exact (Finset.dvd_prod_of_mem (fun x : ℕ => x) hm).mul_left _
  exact (Prime.dvd_finsetProd_iff hq.prime _).mp ((hq.dvd_mul.mp hd).resolve_left
    (fun h => (hq.dvd_mul.mp h).elim (by simpa only [Nat.add_comm] using noSeed 2 a hA) (noSeed 17 e hE)))

private lemma supplier_bound {a e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+17^e)* ∏ p ∈ P, (p+1) = 2^(a+1)*17^e* ∏ p ∈ P, p)
    (h11 : 11 ∈ P) (h13 : 13 ∈ P) (hqs : q ∈ ({271,487,823} : Finset ℕ))
    (hm : q ∈ P) (h541 : q = 271 → 541 ∉ P) (hA : Even a) (hE : Even e) :
    ∃ p ∈ P, (if q = 271 then 11923 else if q = 487 then 15583 else 110281) ≤ p ∧ q ∣ p+1 := by
  classical
  have cert : ∀ x ∈ ({271,487,823} : Finset ℕ), x.Prime ∧ x%4 = 3 ∧
      ¬ x ∣ 11+1 ∧ ¬ x ∣ 13+1 ∧ ¬ x ∣ 103+1 := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> norm_num
  obtain ⟨pr,h4,no11,no13,no103⟩ := cert q hqs
  obtain ⟨p,hp,hd⟩ := supplier E pr h4 hm hA hE
  refine ⟨p,hp,?_,hd⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17^e → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd' => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hd'))
  obtain ⟨close,_,uniq,_,_,_,_,_⟩ := facts hP hK E
  have only11 (x : ℕ) (hx : x ∈ P) (h : 3 ∣ x+1) : x = 11 :=
    uniq 3 (by decide) (by decide) (by decide) x hx 11 h11 h (by decide)
  have no5 : 5 ∉ P := fun h => by have := only11 5 h (by decide); omega
  have no29 : 29 ∉ P := fun h => by have := only11 29 h (by decide); omega
  have no19 : 19 ∉ P := fun h => no5 (close 5 (by decide) (by decide) (by decide) 19 h (by decide))
  have no37 : 37 ∉ P := fun h => no19 (close 19 (by decide) (by decide) (by decide) 37 h (by decide))
  have nosmall : ∀ d ∈ ({3,5,7,29,37} : Finset ℕ), ¬ d ∣ p+1 := by
    intro d h hdp
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact no11 (only11 p hp hdp ▸ hd)
    · exact no5 (close 5 (by decide) (by decide) (by decide) p hp hdp)
    · have e' := uniq 7 (by decide) (by decide) (by decide) p hp 13 h13 hdp (by decide)
      exact no13 (e' ▸ hd)
    · exact no29 (close 29 (by decide) (by decide) (by decide) p hp hdp)
    · exact no37 (close 37 (by decide) (by decide) (by decide) p hp hdp)
  have forbidden13 (eq : q = 823) : ¬ 13 ∣ p+1 := by
    have hs := close 103 (by norm_num) (by decide) (by decide) 823 (eq ▸ hm) (by decide)
    intro h
    have e' := uniq 13 (by decide) (by decide) (by decide) p hp 103 hs h (by decide)
    exact no103 (e' ▸ hd)
  let ds : Finset ℕ := {2,3,5,7,11,29,191}
  have screen : ∀ d ∈ ds, d ∣ p → d = p := by
    have ok : ∀ d ∈ ds, d ≠ 1 := by decide
    exact fun d h dd => ((Nat.dvd_prime (hP p hp).1).mp dd).resolve_left (ok d h)
  let stop (x : ℕ) := if x = 271 then 44 else if x = 487 then 32 else 134
  have table : ∀ x ∈ ({271,487,823} : Finset ℕ), ∀ k : Fin (stop x),
      let y := x*k.val-1
      2 ≤ y → (x = 271 → y ≠ 541) → (∀ d ∈ ({3,5,7,29,37} : Finset ℕ), ¬ d ∣ y+1) →
      (x = 823 → ¬ 13 ∣ y+1) → (∀ d ∈ ds, d ∣ y → d = y) → False := by decide +kernel
  by_contra! low
  obtain ⟨k,hk⟩ := hd
  have sk : k < stop q := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hqs
    rcases hqs with rfl | rfl | rfl <;> norm_num [stop] at low ⊢ <;> omega
  have ep : q*k-1 = p := by omega
  have bad := table q hqs ⟨k,sk⟩
  dsimp only at bad
  rw [ep] at bad
  exact bad (hP p hp).1.two_le (fun eq eq' => h541 eq (eq' ▸ hp)) nosmall forbidden13 screen

/- The only possible odd prime factor at most one million of a dyadic seed of
index at least eight is 65537, occurring at index thirteen. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private lemma small_seed_factor {b q : ℕ} (hb : 8 ≤ b) (hq : q.Prime) (h2 : q ≠ 2)
    (hd : q ∣ 17^(2^b)+1) (small : q ≤ 1000000) : b = 13 ∧ q = 65537 := by
  obtain ⟨k,eq⟩ := Nat.pow_pow_add_primeFactors_one_lt hq h2 hd
  have hk : 0 < k := by
    by_contra! hz
    have z : k = 0 := by omega
    simp [z] at eq
    have := hq.two_le
    omega
  have hprod : 2^(b+1) ≤ k*2^(b+1) := Nat.le_mul_of_pos_left _ hk
  have hhigh : b ≤ 18 := by
    by_contra! hh
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 20 ≤ b+1 by omega)
    norm_num at h
    omega
  let residue (m i : ℕ) := Nat.rec (motive := fun _ => ℕ) (17 % m) (fun _ v => v*v%m) i
  have res (m i : ℕ) : residue m i = 17^(2^i)%m := by
    induction i with
    | zero => simp [residue]
    | succ i ih =>
      change residue m i * residue m i % m = _
      simp only [ih, pow_succ 2, pow_mul, pow_two, Nat.mod_mul_mod, Nat.mul_mod_mod]
  have table : ∀ i ∈ Finset.Icc 8 18, ∀ j : Fin (1000000 / 2^(i+1)+1),
      0 < j.val → let m := j.val*2^(i+1)+1
      (residue m i+1)%m = 0 → i = 13 ∧ m = 65537 := by decide +kernel
  have bound : k ≤ 1000000 / 2^(b+1) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
  have test := table b (Finset.mem_Icc.mpr ⟨hb,hhigh⟩) ⟨k,by omega⟩ hk
  dsimp only at test
  rw [← eq, res] at test
  exact test (by simpa only [Nat.mod_add_mod] using Nat.mod_eq_zero_of_dvd hd)

/-- For every positive multiple e of 256, the odd part of 17^e+1 has a
prime factor greater than one million that is 1 modulo 512. -/
theorem large_prime_of_seed {e : ℕ} (pos : 0 < e) (he : 256 ∣ e) :
    ∃ q : ℕ, q.Prime ∧ 1000000 < q ∧ 512 ∣ q-1 ∧ q ∣ 17^e+1 := by
  obtain ⟨u,hu⟩ := he
  have hune : u ≠ 0 := by omega
  obtain ⟨s,w,ho,huw⟩ := Nat.exists_eq_two_pow_mul_odd hune
  let b := s+8
  have hb : 8 ≤ b := by dsimp [b]; omega
  have ee : e = 2^b*w := by rw [hu,huw]; dsimp [b]; rw [pow_add]; ring
  let x := 17^(2^b)+1
  let d : ℕ := if b=13 then 131074 else 2
  have hd : d ∣ x := by
    by_cases h : b = 13
    · simpa only [d,x,if_pos h,h] using (show 131074 ∣ 17^(2^13)+1 by decide +kernel)
    · have hmod := (show 17 ≡ 1 [MOD 2] by decide).pow (2^b)
      have odd : 17^(2^b)%2=1 := by simpa [Nat.ModEq] using hmod
      dsimp [d,x]; rw [if_neg h]; omega
  obtain ⟨m,hm⟩ := hd
  have xl : 131074 < x := by
    have h5 : 5 ≤ 2^b := le_trans (by decide : 5 ≤ 2^8) (Nat.pow_le_pow_right (by decide) hb)
    have h17 := Nat.pow_le_pow_right (by decide : 0 < 17) h5
    dsimp [x]; norm_num at h17; omega
  have mne : m ≠ 1 := by
    intro eq
    rw [eq,mul_one] at hm
    dsimp [d] at hm
    split at hm <;> omega
  obtain ⟨q,hq,qm⟩ := Nat.exists_prime_and_dvd mne
  have qx : q ∣ x := by rw [hm]; exact qm.mul_left _
  have qodd : q ≠ 2 := by
    intro eq
    have hd2 : 2 ∣ d := by dsimp [d]; split <;> decide
    have h4 : 4 ∣ x := by rw [hm]; exact Nat.mul_dvd_mul hd2 (eq ▸ qm)
    have mod4 := (show 17 ≡ 1 [MOD 4] by decide).pow (2^b)
    have rem : 17^(2^b)%4 = 1 := by simpa [Nat.ModEq] using mod4
    dsimp [x] at h4
    omega
  have large : 1000000 < q := by
    by_contra! small
    obtain ⟨h13,hq'⟩ := small_seed_factor hb hq qodd qx small
    have h65537 : 65537 ∣ d := by simp [d,h13]
    have sq : 65537*65537 ∣ x := by rw [hm]; exact Nat.mul_dvd_mul h65537 (hq' ▸ qm)
    have fail : ¬ (65537*65537) ∣ (17^(2^13)+1) := by decide +kernel
    exact fail (by simpa only [x,h13] using sq)
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hq qodd qx
  have power : 2^9 ∣ 2^(b+1) := pow_dvd_pow 2 (by omega)
  refine ⟨q,hq,large,?_,?_⟩
  · rw [hk,Nat.add_sub_cancel]
    exact power.trans (dvd_mul_left _ _)
  · rw [ee,pow_mul]
    exact qx.trans (by simpa [x] using ho.nat_add_dvd_pow_add_pow (17^(2^b)) 1)

/-- The large prime is a divisor of n for every unitary perfect n with a
positive 17-adic exponent divisible by 256. -/
theorem large_prime_of_unitary_perfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (pos : 0 < n.factorization 17) (he : 256 ∣ n.factorization 17) :
    ∃ q : ℕ, q.Prime ∧ 1000000 < q ∧ 512 ∣ q-1 ∧ q ∣ 17^(n.factorization 17)+1 ∧ q ∣ n := by
  obtain ⟨q,qp,big,cong,hd⟩ := large_prime_of_seed pos he
  have hz : 17 ∣ n := by
    by_contra no
    exact pos.ne' (Nat.factorization_eq_zero_of_not_dvd no)
  have hmem := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 17),hz,h.2.ne'⟩
  have d := (show q ∣ 1+17^(n.factorization 17) by simpa only [Nat.add_comm] using hd).trans
    (Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) hmem)
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at d
  exact ⟨q,qp,big,cong,hd,(qp.dvd_mul.mp d).resolve_left
    (fun bad => by have := Nat.le_of_dvd (by decide : 0 < 2) bad; omega)⟩

/-- The odd prime factors of z^(2^t)+1 are spaced by at least 2^(t+1).
Their product forces one to exceed 2*(2^t)^2/(t+1). -/
private lemma quadratic_factor {z t u : ℕ} (hz : 8 ≤ z) (hu : z^(2^t)+1 = 2*u)
    (sq : Squarefree u) (odd : ¬ 2 ∣ u) :
    ∃ q : ℕ, q.Prime ∧ q ∣ u ∧ 2*(2^t)^2 < (t+1)*q := by
  classical
  let s := 2^t
  have spos : 0 < s := by dsimp [s]; positivity
  let S := u.primeFactors
  have rep (q : ℕ) (hq : q ∈ S) : ∃ k : ℕ, q = k*(2*s)+1 := by
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
    have qx : q ∣ z^(2^t)+1 := by rw [hu]; exact qd.mul_left _
    obtain ⟨k,eq⟩ := Nat.pow_pow_add_primeFactors_one_lt qp (fun e => odd (e ▸ qd)) qx
    exact ⟨k,by simpa only [s,pow_succ,Nat.mul_comm (2^t) 2] using eq⟩
  choose! K hK using rep
  by_contra! none
  have ub (q : ℕ) (hq : q ∈ S) : (t+1)*q ≤ 2*s^2 := by
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
    exact none q qp qd
  have kpos (q : ℕ) (hq : q ∈ S) : 1 ≤ K q := by
    by_contra! small
    have eq := hK q hq
    rw [show K q = 0 by omega] at eq
    have := (Nat.mem_primeFactors.mp hq).1.two_le
    simp only [zero_mul,zero_add] at eq
    omega
  have klimit (q : ℕ) (hq : q ∈ S) : K q ≤ s/(t+1) := by
    have h : (K q*(t+1))*(2*s) ≤ s*(2*s) := calc
      _ = (t+1)*(K q*(2*s)) := by ring
      _ ≤ (t+1)*q := Nat.mul_le_mul_left _ (by have := hK q hq; omega)
      _ ≤ 2*s^2 := ub q hq
      _ = _ := by ring
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (Nat.le_of_mul_le_mul_right h (by positivity))
  have card : S.card ≤ s/(t+1) := by
    have bound := Finset.card_le_card_of_injOn (s := S) (t := Finset.Icc 1 (s/(t+1))) K
      (fun q hq => Finset.mem_Icc.mpr ⟨kpos q hq,klimit q hq⟩)
      (fun p hp q hq he => (hK p hp).trans (he ▸ (hK q hq).symm))
    simpa using bound
  have point (q : ℕ) (hq : q ∈ S) : q ≤ 2^(2*t+1) := by
    have h := (Nat.le_mul_of_pos_left q (show 0<t+1 by omega)).trans (ub q hq)
    calc q ≤ 2*s^2 := h
         _ = 2^(2*t+1) := by dsimp [s]; rw [pow_add 2 (2*t) 1, Nat.mul_comm 2 t, pow_mul 2 t 2]; ring
  have product : u ≤ (2^(2*t+1))^S.card := by
    calc u = ∏ q ∈ S, q := (Nat.prod_primeFactors_of_squarefree sq).symm
         _ ≤ ∏ _q ∈ S, 2^(2*t+1) := Finset.prod_le_prod' point
         _ = _ := by simp
  have exp : (2*t+1)*S.card ≤ 2*s := calc
    _ ≤ (2*(t+1))*(s/(t+1)) := Nat.mul_le_mul (by omega) card
    _ = 2*((t+1)*(s/(t+1))) := by ring
    _ ≤ 2*s := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  rw [← pow_mul] at product
  have us := product.trans (Nat.pow_le_pow_right (by decide : 0 < 2) exp)
  have h8 := Nat.pow_le_pow_left (show 2*4 ≤ z from hz) s
  rw [mul_pow] at h8
  have hs2 : 2^1 ≤ 2^s := Nat.pow_le_pow_right (by decide) spos
  have gap := (Nat.mul_le_mul_right (4^s) (show 2 ≤ 2^s from hs2)).trans h8
  have uus : u ≤ 4^s := by rw [pow_mul, show (2 : ℕ)^2 = 4 by decide] at us; exact us
  change z^s+1 = 2*u at hu
  omega

/-- A growing lower bound for the largest odd prime in the 17 seed.
Only the odd part of the unitary-perfect factorization is constrained. -/
theorem large_prime_of_dyadic_part {n t w : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (ho : Odd w) (he : n.factorization 17 = 2^t*w) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ∣ 17^(n.factorization 17)+1 ∧
      2*(2^t)^2 < (t+1)*q := by
  have pr : Nat.Prime 17 := by decide
  have zmem := Nat.mem_primeFactors.mpr ⟨pr,
    (dvd_pow_self _ (by decide : 2 ≠ 0)).trans ((rep 17).mpr rfl).2.2,h.2.ne'⟩
  have seed : 17^(n.factorization 17)+1 ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h, Nat.add_comm]
    exact Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) zmem
  have divides : 17^(2^t)+1 ∣ 17^(n.factorization 17)+1 := by
    rw [he,pow_mul]
    simpa using ho.nat_add_dvd_pow_add_pow (17^(2^t)) 1
  have powmod := (show 17 ≡ 1 [MOD 4] by decide).pow (2^t)
  have rem : 17^(2^t)%4 = 1 := by simpa [Nat.ModEq] using powmod
  obtain ⟨u,hu⟩ : 2 ∣ 17^(2^t)+1 := by omega
  have un : u ∣ n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hu ▸ divides.trans seed)
  have odd : ¬ 2 ∣ u := by omega
  have no17 : ¬ 17 ∣ u := by
    intro hd
    have bad : 17 ∣ 17^(2^t)+1 := by rw [hu]; exact hd.mul_left _
    have base : 17 ∣ 17^(2^t) := dvd_pow_self 17 (by positivity)
    omega
  have square : Squarefree u := by
    refine Nat.squarefree_iff_prime_squarefree.mpr ?_
    intro p hp hh
    have pu : p ∣ u := (dvd_mul_right p p).trans hh
    have eq := (rep p).mp ⟨hp,fun e => odd (e ▸ pu),
      by simpa only [pow_two] using hh.trans un⟩
    exact no17 (eq ▸ pu)
  obtain ⟨q,qp,qu,big⟩ := quadratic_factor (by decide : 8 ≤ 17) hu square odd
  have qx : q ∣ 17^(2^t)+1 := by rw [hu]; exact qu.mul_left _
  exact ⟨q,qp,qu.trans un,qx.trans divides,big⟩

/-- Every unitary perfect number with a sole repeated odd prime z of even
exponent 2^(t+1)*w has a prime q in both the number and its z seed, with
(t+1)*q > 2*(2^t)^2. This estimate is uniform in z. -/
theorem large_prime_of_single_repeated {n z t w : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (ho : Odd w) (he : n.factorization z = 2^(t+1)*w) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ∣ z^(n.factorization z)+1 ∧
      2*(2^t)^2 < (t+1)*q := by
  obtain ⟨zp,z2,zsq⟩ := (rep z).mpr rfl
  have z3 : 3 ≤ z := by have := zp.two_le; omega
  have zmem := Nat.mem_primeFactors.mpr ⟨zp,(dvd_pow_self _ (by decide : 2 ≠ 0)).trans zsq,h.2.ne'⟩
  have seed : z^(n.factorization z)+1 ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h,Nat.add_comm]
    exact Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) zmem
  have shift : (z^2)^(2^t) = z^(2^(t+1)) := by rw [← pow_mul,pow_succ 2 t,Nat.mul_comm 2 (2^t)]
  have divides : (z^2)^(2^t)+1 ∣ z^(n.factorization z)+1 := by
    rw [shift,he,pow_mul]
    simpa using ho.nat_add_dvd_pow_add_pow (z^(2^(t+1))) 1
  have oddz := Nat.odd_iff.mp (zp.odd_of_ne_two z2)
  have squareMod : z^2 ≡ 1 [MOD 4] := by
    change z^2%4 = 1%4
    rw [Nat.pow_mod]
    have hcase : z%4=1 ∨ z%4=3 := by omega
    rcases hcase with e | e <;> rw [e]
  have rem : (z^2)^(2^t)%4 = 1 := by simpa [Nat.ModEq] using squareMod.pow (2^t)
  obtain ⟨u,hu⟩ : 2 ∣ (z^2)^(2^t)+1 := by omega
  have un : u ∣ n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (hu ▸ divides.trans seed)
  have odd : ¬ 2 ∣ u := by omega
  have noz : ¬ z ∣ u := by
    intro hd
    have bad : z ∣ (z^2)^(2^t)+1 := by rw [hu]; exact hd.mul_left _
    rw [shift] at bad
    have base : z ∣ z^(2^(t+1)) := dvd_pow_self z (by positivity)
    have one := (Nat.dvd_add_right base).mp bad
    have := Nat.le_of_dvd (by decide : 0 < 1) one
    omega
  have square : Squarefree u := by
    refine Nat.squarefree_iff_prime_squarefree.mpr ?_
    intro p hp hh
    have pu := (dvd_mul_right p p).trans hh
    have eq := (rep p).mp ⟨hp,fun eq => odd (eq ▸ pu),by simpa only [pow_two] using hh.trans un⟩
    exact noz (eq ▸ pu)
  have z8 : 8 ≤ z^2 := by nlinarith
  obtain ⟨q,qp,qu,big⟩ := quadratic_factor z8 hu square odd
  have qx : q ∣ (z^2)^(2^t)+1 := by rw [hu]; exact qu.mul_left _
  exact ⟨q,qp,qu.trans un,qx.trans divides,big⟩


/-- A 271 divisor or a simultaneous triple of simple prime divisors; the two
small suppliers of 127 can occur only in the 271 branch. -/
theorem prime_alternatives {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 17)
    (he : n.factorization 17 % 256 = 0) (ha : padicValNat 2 n % 8 = 4)
    (h11n : 11 ∣ n) (h13n : 13 ∣ n) (large : 20 ≤ padicValNat 2 n) :
    (∃ q : ℕ, q.Prime ∧ 1000000 < q ∧ 512 ∣ q-1 ∧ q ∣ 17^(n.factorization 17)+1 ∧ q ∣ n) ∧
    (∀ t w : ℕ, Odd w → n.factorization 17 = 2^t*w →
      ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ∣ 17^(n.factorization 17)+1 ∧ 2*(2^t)^2 < (t+1)*q) ∧
    ((271 ∣ n ∧ 541 ∣ n) ∨
      (271 ∣ n ∧ ¬ 541 ∣ n ∧ (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 11923 ≤ p ∧ 271 ∣ p+1)) ∨
      (¬ 271 ∣ n ∧ 487 ∣ n ∧ 577 ∣ n ∧ 823 ∣ n ∧ ¬ 15493 ∣ n ∧ ¬ 26161 ∣ n ∧
        (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 15583 ≤ p ∧ 487 ∣ p+1) ∧
        (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ 110281 ≤ p ∧ 823 ∣ p+1))) := by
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
  have h13 := hm 13 (by decide) (by decide) (by decide) h13n
  have hK : ∀ c : ℕ, c.Prime → c ∣ 17^n.factorization 17 → c ∈ ({17} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc pr).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts hP hK E
  refine ⟨large_prime_of_unitary_perfect h (by omega) (Nat.dvd_of_mod_eq_zero he),
    fun _ _ hw e => large_prime_of_dyadic_part h rep hw e,?_⟩
  have hAe : Even (padicValNat 2 n) := Nat.even_iff.mpr (by omega)
  have hEe : Even (n.factorization 17) := Nat.even_iff.mpr (by omega)
  by_cases h271 : 271 ∈ P
  · by_cases h541 : 541 ∈ P
    · exact Or.inl ⟨hn _ h271,hn _ h541⟩
    · obtain ⟨p,hp,low,hd⟩ := supplier_bound hP E h11 h13 (by decide) h271 (fun _ => h541) hAe hEe
      exact Or.inr (Or.inl ⟨hn _ h271,fun d => h541 (hm 541 (by norm_num) (by decide) (by decide) d),
        p,(hP p hp).1,hn _ hp,by simpa using low,hd⟩)
  · obtain ⟨s487,s577,s823⟩ := missing_271 hP h17 E large (by omega) h11 h13 h271
    have no15493 (d : 15493 ∣ n) : False := by
      have hs := hm 15493 (by norm_num) (by decide) (by decide) d
      have := unique 61 (by norm_num) (by decide) (by decide) 15493 hs 487 s487 (by decide) (by decide)
      omega
    have no26161 (d : 26161 ∣ n) : False := by
      have hs := hm 26161 (by norm_num) (by decide) (by decide) d
      have := unique 103 (by norm_num) (by decide) (by decide) 26161 hs 823 s823 (by decide) (by decide)
      omega
    obtain ⟨p,hp,pl,pd⟩ := supplier_bound hP E h11 h13 (by decide) s487 (fun impossible => by omega) hAe hEe
    obtain ⟨t,ht,tl,td⟩ := supplier_bound hP E h11 h13 (by decide) s823 (fun impossible => by omega) hAe hEe
    exact Or.inr (Or.inr ⟨fun d => h271 (hm 271 (by norm_num) (by decide) (by decide) d),
      hn _ s487,hn _ s577,hn _ s823,no15493,no26161,
      ⟨p,(hP p hp).1,hn _ hp,by simpa using pl,pd⟩,⟨t,(hP t ht).1,hn _ ht,by simpa using tl,td⟩⟩)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max 19 (max A (max B C)),fun n h rep he ha hc h7 h11 h13 h5 => ?_⟩
  by_cases low : padicValNat 2 n ≤ 19
  · omega
  obtain ⟨big,grow,alt⟩ := prime_alternatives h rep he ha h11 h13 (by omega)
  rcases alt with ⟨u,v⟩ | ⟨u,v,w⟩ | ⟨u,v,w,x,y,z,p,t⟩
  · exact (hA n h rep he ha hc h7 h11 h13 h5 big grow u v).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hB n h rep he ha hc h7 h11 h13 h5 big grow u v w).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (hC n h rep he ha hc h7 h11 h13 h5 big grow u v w x y z p t).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R1
