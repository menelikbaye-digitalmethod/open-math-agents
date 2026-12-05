import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1_H1_R1

/-!
# A reciprocal-product bound for the residual odd primes of a fixed core

Credit: @ryouiki. Let T be the remaining simple odd primes after canceling the
small primes in F, and reduce the fixed numerator and denominator to V and D.
If a prime in T is 2 modulo 3, we count its contribution, the full power of
3 in the binary exponent, and the one in V against D. If every prime in T is
1 modulo 3, and D divides 847, the graph of prime divisors of the numbers p+1
for p in T gives 43579264 D ≤ 8980335 V for a ≥ 7. This excludes 121, 1089, and 148225 as the odd repeated core at any odd
binary exponent. The last core forces 3, 13, 31 and 61 and gives (D,V)=(847,4096).

PR #73752 by @sarrazola develops forced-prime cancellation and a ternary
budget, and excludes other fixed cores by analyzing cyclotomic factors.
The reciprocal estimate here is applied to the entire remaining product.
The file only imports the merged ancestor. The two remaining bounds concern
other cores and distinguish the presence of a residual prime congruent to
2 modulo 3.
-/

open scoped BigOperators

namespace OMA.Packet77Mersenne

private theorem exponent_form {p j : ℕ} (hp : p.Prime) (hr : p % 3 = 1)
    (he : p + 1 = 2 ^ j) (h7 : p ≠ 7) (h31 : p ≠ 31) :
    ∃ k : ℕ, p + 1 = 128 * 4 ^ k := by
  have htwo := hp.two_le
  have hj : 7 ≤ j := by
    by_contra! h
    interval_cases j <;> norm_num at he <;> omega
  have hodd : j % 2 = 1 := by
    by_contra! h
    have hpar : j = 2 * (j / 2) := by omega
    have hfour : (2 : ℕ) ^ j = 4 ^ (j / 2) := calc
      _ = 2 ^ (2 * (j / 2)) := congrArg (fun i : ℕ => 2 ^ i) hpar
      _ = _ := by rw [pow_mul]; norm_num
    have hmod : 4 ^ (j / 2) % 3 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    omega
  refine ⟨(j - 7) / 2, he.trans ?_⟩
  calc
    (2 : ℕ) ^ j = 2 ^ (7 + 2 * ((j - 7) / 2)) :=
      congrArg (fun i : ℕ => 2 ^ i) (by omega)
    _ = _ := by rw [pow_add, pow_mul]; norm_num

private theorem geometric (I : Finset ℕ) :
    (∑ k ∈ I, (1 / 4 : ℚ) ^ k) ≤ 4 / 3 := by
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range I
  have hsum (m : ℕ) : (∑ k ∈ Finset.range m, (1 / 4 : ℚ) ^ k) =
      4 / 3 * (1 - (1 / 4 : ℚ) ^ m) := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  calc
    _ ≤ ∑ k ∈ Finset.range n, (1 / 4 : ℚ) ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg hn (by intros; positivity)
    _ ≤ _ := by rw [hsum]; have := pow_nonneg (show (0 : ℚ) ≤ 1 / 4 by norm_num) n; linarith

theorem harmonic (M : Finset ℕ) (hprime : ∀ p ∈ M, Nat.Prime p)
    (hres : ∀ p ∈ M, p % 3 = 1) (hpow : ∀ p ∈ M, ∃ j : ℕ, p + 1 = 2 ^ j)
    (h7 : 7 ∉ M) (h31 : 31 ∉ M) :
    (∑ p ∈ M, (1 : ℚ) / ((p : ℚ) - 1)) ≤ 1 / 90 := by
  classical
  have hall (p : ℕ) (h : p ∈ M) : ∃ k : ℕ, p + 1 = 128 * 4 ^ k := by
    obtain ⟨j, he⟩ := hpow p h
    exact exponent_form (hprime p h) (hres p h) he
      (fun e => h7 (e ▸ h)) (fun e => h31 (e ▸ h))
  let K (p : ℕ) := if h : p ∈ M then (hall p h).choose else 0
  have hK (p : ℕ) (h : p ∈ M) : p + 1 = 128 * 4 ^ K p := by
    simpa only [K, dif_pos h] using (hall p h).choose_spec
  have hinj : Set.InjOn K (M : Set ℕ) := by
    intro x hx y hy he
    have h1 := hK x hx
    have h2 := hK y hy
    rw [he] at h1
    omega
  calc
    _ ≤ ∑ p ∈ M, (1 / 126 : ℚ) * (1 / 4 : ℚ) ^ K p := by
      apply Finset.sum_le_sum
      intro p hp
      have he : (p : ℚ) + 1 = 128 * (4 : ℚ) ^ K p := by exact_mod_cast hK p hp
      have hge : (1 : ℚ) ≤ 4 ^ K p := one_le_pow₀ (by norm_num)
      calc
        _ ≤ 1 / (126 * (4 : ℚ) ^ K p) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = _ := by simp [one_div, mul_inv_rev, inv_pow]; ring
    _ = (1 / 126 : ℚ) * ∑ k ∈ M.image K, (1 / 4 : ℚ) ^ k := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ (1 / 126 : ℚ) * (4 / 3) := by
      exact mul_le_mul_of_nonneg_left (geometric _) (by norm_num)
    _ ≤ _ := by norm_num

end OMA.Packet77Mersenne

namespace OMA.Core847Reciprocal

open Finset
open scoped Classical

theorem seven_floor {p : ℕ} (hp : p.Prime) (h3 : p%3=1) (hd : 7 ∣ p+1) :
    p=13 ∨ 97≤p := by
  by_contra! bad
  have tab : ∀ t : Fin 97, t.val.Prime → t.val%3=1 → 7 ∣ t.val+1 → t.val=13 := by decide +kernel
  exact bad.1 (tab ⟨p,bad.2⟩ hp h3 hd)

theorem thirteen_floor {p : ℕ} (hp : p.Prime) (h3 : p%3=1) (hd : 13 ∣ p+1) :
    103≤p := by
  by_contra! bad
  have tab : ∀ t : Fin 103, t.val.Prime → t.val%3=1 → ¬13 ∣ t.val+1 := by decide +kernel
  exact tab ⟨p,bad⟩ hp h3 hd

theorem eleven_floor {p : ℕ} (hp : p.Prime) (h3 : p%3=1) (hd : 11 ∣ p+1) :
    43≤p := by
  by_contra! bad
  have tab : ∀ t : Fin 43, t.val.Prime → t.val%3=1 → ¬11 ∣ t.val+1 := by decide +kernel
  exact tab ⟨p,bad⟩ hp h3 hd

theorem eleven_second_floor {p : ℕ} (hp : p.Prime) (h3 : p%3=1) (hd : 11 ∣ p+1) :
    p=43 ∨ 109≤p := by
  by_contra! bad
  have tab : ∀ t : Fin 109, t.val.Prime → t.val%3=1 → 11 ∣ t.val+1 → t.val=43 := by decide +kernel
  exact bad.1 (tab ⟨p,bad.2⟩ hp h3 hd)

/-- The exceptional prime 43 may occur once. Every other supplier of 11
in this residue class contributes at most 1/108. -/
theorem eleven_charge {S : Finset ℕ} (hcard : S.card ≤ 2)
    (hS : ∀ p∈S, p.Prime ∧ p%3=1 ∧ 11∣p+1) :
    (∑ p ∈ S, (1:ℚ)/((p:ℚ)-1)) ≤ 1/42+1/108 := by
  let w := fun p : ℕ => (1:ℚ)/((p:ℚ)-1)
  have small {A : Finset ℕ} (sub : A ⊆ S) (h43 : 43∉A) :
      ∑ p ∈ A, w p ≤ A.card*(1/108:ℚ) := by
    calc
      _ ≤ ∑ _p ∈ A, (1/108:ℚ) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨pr,res,dvd⟩ := hS p (sub hp)
        have low := (eleven_second_floor pr res dvd).resolve_left (fun e => h43 (e ▸ hp))
        have lq : (109:ℚ) ≤ p := by exact_mod_cast low
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      _ = _ := by simp
  change ∑ p ∈ S, w p ≤ _
  by_cases has : 43 ∈ S
  · have cap := small (A := S.erase 43) (erase_subset _ _) (notMem_erase _ _)
    have ec : (S.erase 43).card ≤ 1 := by rw [card_erase_of_mem has]; omega
    have ecq : ((S.erase 43).card : ℚ) ≤ 1 := by exact_mod_cast ec
    have value : w 43 = 1/42 := by norm_num [w]
    have join := sum_erase_add (s := S) w has
    rw [←join, value, add_comm (1/42:ℚ)]
    apply add_le_add_left
    exact cap.trans (by linarith only [ecq])
  · have cap := small (A := S) (Subset.rfl) has
    have sq : (S.card:ℚ) ≤ 2 := by exact_mod_cast hcard
    linarith

/-- In a finite forest, injectively charging a half-weight to a child bounds
the entire forest by twice the total weight of its terminals. -/
theorem forest_weight {U L : Finset ℕ} (w : ℕ → ℚ) (f : ℕ → ℕ)
    (hL : L ⊆ U) (hn : ∀ p∈U, 0 ≤ w p)
    (hmap : ∀ p∈U\L, f p ∈ U)
    (hinj : ∀ p∈U\L, ∀ r∈U\L, f p = f r → p=r)
    (hhalf : ∀ p∈U\L, 2*w p ≤ w (f p)) :
    ∑ p ∈ U, w p ≤ 2 * ∑ p ∈ L, w p := by
  have himg : (U\L).image f ⊆ U := by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    exact hmap p hp
  have h₁ : 2*(∑ p ∈ U\L, w p) ≤ ∑ p ∈ U\L, w (f p) := by
    rw [mul_sum]
    exact sum_le_sum hhalf
  have h₂ : (∑ p ∈ U\L, w (f p)) ≤ ∑ p ∈ U, w p := by
    calc
      _ = ∑ p ∈ (U\L).image f, w p := (sum_image (fun p hp r hr => hinj p hp r hr)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg himg (fun p hp _ => hn p hp)
  have h₃ := sum_sdiff (f := w) hL
  linarith

private theorem charge_sum {L : Finset ℕ} {q : ℕ} {w : ℕ → ℚ} {a : ℚ}
    (ha : 0≤a) (unique : ∀ p∈L, ∀ r∈L, q∣p+1 → q∣r+1 → p=r)
    (small : ∀ p∈L, q∣p+1 → w p ≤ a) :
    (∑ p ∈ L, if q∣p+1 then w p else 0) ≤ a := by
  classical
  by_cases hex : ∃ p∈L, q∣p+1
  · obtain ⟨p,hp,hd⟩ := hex
    rw [sum_eq_single p]
    · simpa [hd] using small p hp hd
    · intro r hr ne
      simp only [if_neg (fun h => ne (unique r hr p hp h hd))]
    · simp [hp]
  · push Not at hex
    simpa [sum_eq_zero (fun p hp => if_neg (hex p hp))] using ha

/-- The forest assumptions list exactly which children may occur and the
unique supplier of each ordinary or exceptional prime. Only the displayed
Mersenne-terminal sum is supplied as an additional numerical hypothesis. -/
theorem harmonic_bound {T : Finset ℕ} (hprime : ∀ p∈T, p.Prime ∧ p%3=1)
    (hstep : ∀ q∈T, ∀ p∈T, q∣p+1 → 2*q≤p+1)
    (huniq : ∀ q∈insert 7 T, ∀ p∈T, ∀ r∈T, q∣p+1 → q∣r+1 → p=r)
    (h11card : (T.filter (fun p => 11∣p+1)).card ≤ 2)
    (hsplit : ∀ p∈T, (∃ j : ℕ, p+1=2^j) ∨ 7∣p+1 ∨ 11∣p+1 ∨ ∃ q∈T, q∣p+1)
    (hm : (∑ p ∈ T.filter (fun p => ∃ j : ℕ, p+1=2^j), (1:ℚ)/((p:ℚ)-1)) ≤ 1/90) :
    (∑ p ∈ T, (1:ℚ)/((p:ℚ)+1)) ≤ 1/45+1/13+1/51+2/42+2/108 := by
  classical
  let U := T.erase 13
  let w := fun p : ℕ => (1:ℚ)/((p:ℚ)-1)
  let L := U.filter (fun p => ¬∃ q∈U, q∣p+1)
  let B : ℕ := if 13∈T then 13 else 7
  have hUT : U ⊆ T := erase_subset _ _
  have hLU : L ⊆ U := filter_subset _ _
  have ht {p : ℕ} (h : p∈L) := hUT (hLU h)
  have hpos {p : ℕ} (h : p∈T) : 1 < (p:ℚ) := by exact_mod_cast (hprime p h).1.one_lt
  have wn {p : ℕ} (h : p∈T) : 0 ≤ w p := by
    dsimp [w]
    exact div_nonneg (by norm_num) (by linarith [hpos h])
  have bmem : B ∈ insert 7 T := by by_cases h : 13∈T <;> simp [B,h]
  have bfloor (p : ℕ) (h : p∈L) (d : B ∣ p+1) : 97 ≤ p := by
    obtain ⟨hp, h3⟩ := hprime p (ht h)
    by_cases has : 13∈T
    · have := thirteen_floor hp h3 (by simpa [B,has] using d)
      omega
    · exact (seven_floor hp h3 (by simpa [B,has] using d)).resolve_left (mem_erase.mp (hLU h)).1
  have tag (p : ℕ) (h : p∈L) :
      (∃ j : ℕ, p+1=2^j) ∨ 11∣p+1 ∨ B∣p+1 := by
    rcases hsplit p (ht h) with m | d | d | ⟨q,hq,d⟩
    · exact Or.inl m
    · by_cases has : 13∈T
      · have heq := huniq 7 (by simp) p (ht h) 13 has d (by decide)
        exact False.elim ((mem_erase.mp (hLU h)).1 heq)
      · exact Or.inr (Or.inr (by simpa [B,has] using d))
    · exact Or.inr (Or.inl d)
    · have q13 : q=13 := by
        by_contra ne
        exact (mem_filter.mp h).2 ⟨q,mem_erase.mpr ⟨ne,hq⟩,d⟩
      subst q
      exact Or.inr (Or.inr (by simpa [B,hq] using d))
  have floor_bound (p n : ℕ) (hn : 1<n) (h : n≤p) :
      w p ≤ 1/((n:ℚ)-1) := by
    apply one_div_le_one_div_of_le
    · have : (1:ℚ)<n := by exact_mod_cast hn
      linarith
    · exact sub_le_sub_right (by exact_mod_cast h) _
  have cb : (∑ p ∈ L, if B∣p+1 then w p else 0) ≤ 1/96 := by
    apply charge_sum (by norm_num) (fun p hp r hr => huniq B bmem p (ht hp) r (ht hr))
    intro p hp hd
    exact (floor_bound p 97 (by decide) (bfloor p hp hd)).trans (by norm_num)
  have c11 : (∑ p ∈ L, if 11∣p+1 then w p else 0) ≤ 1/42+1/108 := by
    rw [←sum_filter]
    apply eleven_charge
    · exact (card_le_card (filter_subset_filter _ (hLU.trans hUT))).trans h11card
    · intro p hp
      obtain ⟨hl,hd⟩ := mem_filter.mp hp
      exact ⟨(hprime p (ht hl)).1,(hprime p (ht hl)).2,hd⟩
  let M := fun p : ℕ => ∃ j : ℕ, p+1=2^j
  have cm : (∑ p ∈ L, if M p then w p else 0) ≤ 1/90 := by
    rw [←sum_filter]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (hLU.trans hUT))
      (fun p hp _ => wn (mem_filter.mp hp).1)).trans hm
  have total : ∑ p ∈ L, w p ≤ 1/90+(1/42+1/108)+1/96 := by
    have z (p : ℕ) (hp : p∈L) : w p ≤ (if M p then w p else 0) +
        (if 11∣p+1 then w p else 0) + (if B∣p+1 then w p else 0) := by
      have h := tag p hp
      change M p ∨ _ at h
      have := wn (ht hp)
      split_ifs <;> first | linarith | tauto
    have zz := sum_le_sum z
    simp only [sum_add_distrib] at zz
    linarith
  let f (p : ℕ) := if h : ∃ q∈U, q∣p+1 then h.choose else 0
  have fprop (p : ℕ) (h : p∈U\L) : f p∈U ∧ f p∣p+1 := by
    obtain ⟨hu,hl⟩ := mem_sdiff.mp h
    have hx : ∃ q∈U, q∣p+1 := by
      by_contra bad
      exact hl (mem_filter.mpr ⟨hu,bad⟩)
    simpa only [f,dif_pos hx] using hx.choose_spec
  have allU : ∑ p ∈ U, w p ≤ 2 * ∑ p ∈ L, w p := by
    apply forest_weight w f hLU (fun p h => wn (hUT h)) (fun p h => (fprop p h).1)
    · intro p hp r hr eq
      have dp := (fprop p hp).2
      have dr := (fprop r hr).2
      rw [←eq] at dr
      have fm := hUT (fprop p hp).1
      exact huniq (f p) (by simp [fm]) p (hUT (mem_sdiff.mp hp).1) r
        (hUT (mem_sdiff.mp hr).1) dp dr
    · intro p hp
      obtain ⟨fm,d⟩ := fprop p hp
      have pm := hUT (mem_sdiff.mp hp).1
      have qm := hUT fm
      have rate := hstep (f p) qm p pm d
      have ppos : (0:ℚ)<(p:ℚ)-1 := by linarith [hpos pm]
      have qpos : (0:ℚ)<(f p:ℚ)-1 := by linarith [hpos qm]
      have rate' : 2*(f p:ℚ) ≤ p+1 := by exact_mod_cast rate
      dsimp [w]
      rw [mul_one_div, div_le_div_iff₀ ppos qpos]
      linarith
  let v := fun p : ℕ => (1:ℚ)/((p:ℚ)+1)
  have vu : ∑ p ∈ U, v p ≤ ∑ p ∈ U, w p := by
    apply sum_le_sum
    intro p hp
    exact one_div_le_one_div_of_le (by linarith [hpos (hUT hp)]) (by linarith)
  have vt : ∑ p ∈ T, v p ≤ (∑ p ∈ U, v p)+1/14 := by
    by_cases h : 13∈T
    · have eql := sum_erase_add (s := T) v h
      change (∑ p ∈ U, v p)+v 13 = _ at eql
      rw [←eql]
      have : v 13 ≤ 1/14 := by norm_num [v]
      linarith
    · have eqU : U=T := erase_eq_of_notMem h
      rw [eqU]
      linarith
  change (∑ p ∈ T, v p) ≤ _
  linarith

theorem product_floor (T : Finset ℕ) :
    1-(∑ p ∈ T, (1:ℚ)/((p:ℚ)+1)) ≤ ∏ p ∈ T, ((p:ℚ)/((p:ℚ)+1)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    rw [sum_insert hp, prod_insert hp]
    let V := ∏ z ∈ T, ((z:ℚ)/((z:ℚ)+1))
    have cap : V ≤ 1 := by
      apply prod_le_one
      · intro a _; positivity
      · intro a _
        apply (div_le_one (by positivity)).2
        linarith
    have single : (p:ℚ)/((p:ℚ)+1) = 1-(1:ℚ)/((p:ℚ)+1) := by
      field_simp
      ring
    rw [single]
    change _ ≤ (1-1/((p:ℚ)+1))*V
    change _ ≤ V at ih
    have h := mul_le_mul_of_nonneg_left cap (by positivity : (0:ℚ)≤1/((p:ℚ)+1))
    linarith

end OMA.Core847Reciprocal

namespace OMA.Core847Supply11

/-- At most two distinct successors can supply an 11 when all factors of 11
on the other side of the balance come from a divisor of 847. -/
theorem count {A k D : ℕ} {T : Finset ℕ}
    (bal : A * (∏ p ∈ T, (1+p)) = 2^k * D * (∏ p ∈ T, p))
    (hD : D ∣ 847) (hpr : ∀ p ∈ T, Nat.Prime p) (h11 : 11 ∉ T) :
    (T.filter (fun p => 11 ∣ p+1)).card ≤ 2 := by
  let U := T.filter (fun p => 11 ∣ p+1)
  have hsub : U ⊆ T := Finset.filter_subset _ _
  have hpower : 11^U.card ∣ ∏ p ∈ U, (1+p) := by
    simpa using Finset.prod_dvd_prod_of_dvd (s := U)
      (fun _ => (11 : ℕ)) (fun p => 1+p) (fun p hp => by
        simpa only [Nat.add_comm] using (Finset.mem_filter.mp hp).2)
  have htotal : 11^U.card ∣ A * (∏ p ∈ T, (1+p)) :=
    dvd_mul_of_dvd_right (hpower.trans (Finset.prod_dvd_prod_of_subset U T _ hsub)) _
  have hprime : Nat.Prime 11 := by decide
  have hcoprod : Nat.Coprime 11 (∏ p ∈ T, p) := by
    apply Nat.Coprime.prod_right
    intro p hp
    exact (Nat.coprime_primes hprime (hpr p hp)).mpr (fun he => h11 (he ▸ hp))
  have hco2 : Nat.Coprime 11 (2^k) := (by decide : Nat.Coprime 11 2).pow_right k
  have hco : Nat.Coprime (11^U.card) (2^k * ∏ p ∈ T, p) :=
    (hco2.mul_right hcoprod).pow_left _
  rw [bal, Nat.mul_right_comm] at htotal
  have h847 : 11^U.card ∣ 847 := (hco.dvd_of_dvd_mul_left htotal).trans hD
  change U.card ≤ 2
  by_contra! hbig
  have hthree : 11^3 ∣ (847 : ℕ) := (pow_dvd_pow 11 hbig).trans h847
  exact (by decide : ¬ 11^3 ∣ (847 : ℕ)) hthree

end OMA.Core847Supply11

namespace OMA.Core847Forest

/-- The ordinary primes and 7 occur at most once on the right of the ledger.
The remaining odd prime on that side is 11. -/
theorem supply {T : Finset ℕ} {A k D : ℕ}
    (hT : ∀ p ∈ T, p.Prime ∧ p % 3 = 1) (out7 : 7 ∉ T) (out11 : 11 ∉ T)
    (hD : D ∣ 847) (bal : A * (∏ p ∈ T, (1+p)) = 2^k * D * (∏ p ∈ T, p)) :
    (∀ q ∈ T, ∀ p ∈ T, q ∣ p+1 → 2*q ≤ p+1) ∧
    (∀ q ∈ insert 7 T, ∀ p ∈ T, ∀ r ∈ T, q ∣ p+1 → q ∣ r+1 → p=r) ∧
    (∀ p ∈ T, (∃ j : ℕ, p+1=2^j) ∨ 7 ∣ p+1 ∨ 11 ∣ p+1 ∨ ∃ q ∈ T, q ∣ p+1) := by
  classical
  let U := insert 7 T
  have pu : ∀ q ∈ U, q.Prime ∧ q ≠ 2 ∧ q ≠ 11 := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨by decide, by decide, by decide⟩
    · exact ⟨(hT q hq).1, by have := (hT q hq).2; omega, fun he => out11 (he ▸ hq)⟩
  obtain ⟨d, hd⟩ := hD
  have eq : (A * d) * (∏ p ∈ T, (1+p)) = (2^k * 121) * (∏ x ∈ U, x) := by
    calc
      _ = d * (A * (∏ p ∈ T, (1+p))) := by ring
      _ = (2^k * (D * d)) * (∏ p ∈ T, p) := by rw [bal]; ring
      _ = _ := by rw [← hd]; simp only [U, Finset.prod_insert out7]; ring
  have sf : Squarefree (∏ x ∈ U, x) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime (f := id)
    · intro p hp q hq ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pu p hp).1 (pu q hq).1).mpr ne)
    · intro p hp
      exact (pu p hp).1.prime.squarefree
  have cop {q : ℕ} (qp : q.Prime) (no2 : q ≠ 2) (no11 : q ≠ 11) : q.Coprime (2^k * 121) := by
    rw [show (121 : ℕ) = 11^2 by decide]
    exact (((Nat.coprime_primes qp Nat.prime_two).mpr no2).pow_right _).mul_right
      (((Nat.coprime_primes qp (by decide : Nat.Prime 11)).mpr no11).pow_right _)
  have within {q p : ℕ} (hq : q.Prime) (q2 : q ≠ 2) (q11 : q ≠ 11)
      (hp : p ∈ T) (dv : q ∣ p+1) : q ∈ U := by
    have pd := Finset.dvd_prod_of_mem (fun j : ℕ => 1+j) hp
    have dv' : q ∣ (A*d) * (∏ p ∈ T, (1+p)) :=
      ((by simpa only [Nat.add_comm] using dv : q ∣ 1+p).trans pd).mul_left _
    rw [eq] at dv'
    have hu := (cop hq q2 q11).dvd_of_dvd_mul_left dv'
    rw [← Nat.primeFactors_prod (fun x hx => (pu x hx).1)]
    exact Nat.mem_primeFactors.mpr ⟨hq, hu, sf.ne_zero⟩
  refine ⟨?_, ?_, ?_⟩
  · intro q hq p hp div
    have q2 : q ≠ 2 := by have := (hT q hq).2; omega
    have p2 : p ≠ 2 := by have := (hT p hp).2; omega
    have po := Nat.odd_iff.mp ((hT p hp).1.odd_of_ne_two p2)
    have c := (Nat.coprime_primes Nat.prime_two (hT q hq).1).mpr q2.symm
    exact Nat.le_of_dvd (by omega) (c.mul_dvd_of_dvd_of_dvd (by omega) div)
  · intro q hq p hp r hr dp dr
    by_contra ne
    have sub : ({p,r} : Finset ℕ) ⊆ T := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | hx
      · exact hp
      · exact (Finset.mem_singleton.mp hx) ▸ hr
    have pair := Finset.prod_dvd_prod_of_subset ({p,r} : Finset ℕ) T (fun j => 1+j) sub
    rw [Finset.prod_pair ne] at pair
    have qq : q*q ∣ (A*d) * (∏ p ∈ T, (1+p)) :=
      ((Nat.mul_dvd_mul (by simpa only [Nat.add_comm] using dp : q ∣ 1+p)
        (by simpa only [Nat.add_comm] using dr : q ∣ 1+r)).trans pair).mul_left _
    rw [eq] at qq
    have cq := cop (pu q hq).1 (pu q hq).2.1 (pu q hq).2.2
    exact Nat.squarefree_iff_prime_squarefree.mp sf q (pu q hq).1
      ((cq.mul_left cq).dvd_of_dvd_mul_left qq)
  · intro p hp
    by_cases d7 : 7 ∣ p+1
    · exact Or.inr (Or.inl d7)
    by_cases d11 : 11 ∣ p+1
    · exact Or.inr (Or.inr (Or.inl d11))
    by_cases internal : ∃ q ∈ T, q ∣ p+1
    · exact Or.inr (Or.inr (Or.inr internal))
    left
    refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega : p+1 ≠ 0) ?_⟩
    intro q qp div
    by_contra q2
    have q11 : q ≠ 11 := fun he => d11 (he ▸ div)
    rcases Finset.mem_insert.mp (within qp q2 q11 hp div) with rfl | ht
    · exact d7 div
    · exact internal ⟨q, ht, div⟩


/-- The four supplier estimates used in the reciprocal-sum bound. -/
theorem data {T : Finset ℕ} {A k D : ℕ}
    (hT : ∀ p ∈ T, p.Prime ∧ p % 3 = 1) (out7 : 7 ∉ T) (out11 : 11 ∉ T)
    (hD : D ∣ 847) (bal : A * (∏ p ∈ T, (1+p)) = 2^k * D * (∏ p ∈ T, p)) :
    (∀ q ∈ T, ∀ p ∈ T, q ∣ p+1 → 2*q ≤ p+1) ∧
    (∀ q ∈ insert 7 T, ∀ p ∈ T, ∀ r ∈ T, q ∣ p+1 → q ∣ r+1 → p=r) ∧
    (T.filter (fun p => 11 ∣ p+1)).card ≤ 2 ∧
    (∀ p ∈ T, (∃ j : ℕ, p+1=2^j) ∨ 7 ∣ p+1 ∨ 11 ∣ p+1 ∨ ∃ q ∈ T, q ∣ p+1) := by
  obtain ⟨half, unique, terminal⟩ := supply hT out7 out11 hD bal
  exact ⟨half, unique, OMA.Core847Supply11.count bal hD (fun p hp => (hT p hp).1) out11, terminal⟩

end OMA.Core847Forest

namespace OMA.Core847Bound

open Finset

/-- The reciprocal of a residual shifted-prime product has an absolute rational lower bound. -/
theorem reciprocal_product {T : Finset ℕ} {A k D : ℕ}
    (hT : ∀ p ∈ T, p.Prime ∧ p%3=1) (out7 : 7 ∉ T) (out11 : 11 ∉ T)
    (out31 : 31 ∉ T) (hD : D ∣ 847)
    (bal : A*(∏p∈T,(1+p))=2^k*D*(∏p∈T,p)) :
    (340463:ℚ)/417690 ≤ ∏p∈T, (p:ℚ)/((p:ℚ)+1) := by
  classical
  let M := T.filter (fun p => ∃ j : ℕ, p+1=2^j)
  have hs (p : ℕ) (hp : p ∈ M) := (mem_filter.mp hp).1
  have mersenne := Packet77Mersenne.harmonic M (fun p hp => (hT p (hs p hp)).1)
    (fun p hp => (hT p (hs p hp)).2) (fun _ hp => (mem_filter.mp hp).2)
    (fun h => out7 (hs _ h)) (fun h => out31 (hs _ h))
  obtain ⟨half, unique, count, split⟩ := Core847Forest.data hT out7 out11 hD bal
  have sum := Core847Reciprocal.harmonic_bound hT half unique count split mersenne
  have floor := Core847Reciprocal.product_floor T
  linarith only [sum, floor]

/-- For a seed at least 2^7, the numerator must cover a fixed proportion of the odd denominator. -/
theorem minimum_ratio {a D V : ℕ} {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime ∧ p%3=1) (out7 : 7 ∉ T) (out11 : 11 ∉ T)
    (out31 : 31 ∉ T) (hD : D ∣ 847) (dpos : 0 < D) (ha : 7 ≤ a)
    (bal : (2^a+1)*V*(∏p∈T,(1+p))=6*2^a*D*(∏p∈T,p)) :
    43579264*D ≤ 8980335*V := by
  classical
  let E := 2^a
  have ep : 0 < E := by dsimp [E]; positivity
  have lower : 128 ≤ E := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha
  have nod : ¬3 ∣ ∏p∈T,(1+p) := by
    intro dv
    obtain ⟨p,hp,hit⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun p : ℕ => 1+p)).mp dv
    have mod := (hT p hp).2
    omega
  have dprod : 3 ∣ (E+1)*V*(∏p∈T,(1+p)) := by
    rw [show (E+1)*V*(∏p∈T,(1+p))=6*E*D*(∏p∈T,p) from bal]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 6) _) _) _
  obtain ⟨A, divA⟩ := (Nat.prime_three.dvd_mul.mp dprod).resolve_right nod
  have normalized : A*(∏p∈T,(1+p)) = 2^(a+1)*D*(∏p∈T,p) := by
    change (E+1)*V*(∏p∈T,(1+p)) = 6*E*D*(∏p∈T,p) at bal
    rw [divA] at bal
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
    rw [pow_succ]
    change 3*(A*(∏p∈T,(1+p)))=3*(E*2*D*(∏p∈T,p))
    linear_combination bal
  have lower_ratio := reciprocal_product hT out7 out11 out31 hD normalized
  have ppos : (0:ℚ) < ∏p∈T, ((p:ℚ)+1) := prod_pos fun _ _ => by positivity
  have denom : (0:ℚ) < 6*(E:ℚ)*D := by positivity
  have eqprod : (∏p∈T, (p:ℚ)/((p:ℚ)+1)) = (((E+1)*V:ℕ):ℚ)/(6*(E:ℚ)*D) := by
    rw [prod_div_distrib]
    apply (div_eq_div_iff ppos.ne' denom.ne').mpr
    have z := congrArg (fun n : ℕ => (n:ℚ)) bal.symm
    change (↑(6*E*D*(∏p∈T,p)):ℚ)=↑((E+1)*V*(∏p∈T,(1+p))) at z
    push_cast at z ⊢
    simpa only [add_comm (1:ℚ), mul_comm (∏p∈T,(p:ℚ))] using z
  rw [eqprod] at lower_ratio
  have cross := (div_le_div_iff₀ (by norm_num : (0:ℚ)<417690) denom).mp lower_ratio
  have ledger : 340463*(6*E*D) ≤ (E+1)*V*417690 := by exact_mod_cast cross
  have compare : 128*(E+1) ≤ 129*E := by omega
  have total : (43579264*D)*(6*E) ≤ (8980335*V)*(6*E) := by
    calc
      (43579264*D)*(6*E) = 128*(340463*(6*E*D)) := by ring
      _ ≤ 128*((E+1)*V*417690) := Nat.mul_le_mul_left _ ledger
      _ = (128*(E+1))*(V*417690) := by ring
      _ ≤ (129*E)*(V*417690) := Nat.mul_le_mul_right _ compare
      _ = (8980335*V)*(6*E) := by ring
  exact Nat.le_of_mul_le_mul_right total (by positivity)

end OMA.Core847Bound

namespace OMA.Core847Gap

/-- The reciprocal abundance of any compatible seed in this range is strictly below 13/16. -/
theorem seed_gap {E G V D : ℕ} (he : 124 ≤ E) (hD : 0 < D)
    (seed : 3*G = E+1) (ratio : 847*V ≤ 4096*D) :
    16*(G*V) < 13*(2*E*D) := by
  have small : 16*(E+1)*4096 < 13*(2*E)*3*847 := by omega
  apply (Nat.mul_lt_mul_left (by decide : 0 < 3*847)).mp
  calc
    (3*847)*(16*(G*V)) = 16*(3*G)*(847*V) := by ring
    _ ≤ 16*(E+1)*(4096*D) := by rw [seed]; exact Nat.mul_le_mul_left _ ratio
    _ < (13*(2*E)*3*847)*D := by simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right small hD
    _ = (3*847)*(13*(2*E*D)) := by ring

/-- Coefficients divisible by 512 require room in the binary part, irrespective of the size of T. -/
theorem binary_room {a G V D : ℕ} {T : Finset ℕ}
    (hV : 512 ∣ V) (hD : Odd D) (primes : ∀ p ∈ T, Odd p)
    (bal : G*V*(∏p∈T,(1+p))=2^(a+1)*D*(∏p∈T,p)) : 8 ≤ a := by
  have h1 : 512 ∣ G*V*(∏p∈T,(1+p)) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hV G) _
  rw [bal, Nat.mul_assoc] at h1
  have odd : Odd (D*(∏p∈T,p)) := hD.mul (Finset.prod_induction (fun p : ℕ => p) Odd
    (fun _ _ => Odd.mul) odd_one primes)
  have cop : Nat.Coprime (2^9) (D*(∏p∈T,p)) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat).pow_left 9
  have dv : 2^9 ∣ 2^(a+1) := cop.dvd_of_dvd_mul_right h1
  have le := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp dv
  omega

end OMA.Core847Gap

namespace OMA.ResidualNormalizedBalance

/-- Unitary multiplicativity at the binary factor, from the merged Erdős 1052 reduction R2.H2.R6. -/
theorem sigma_pow_mul {a c : ℕ} (ha : 0<a) (hc : Odd c) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) =
    (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c := hc.not_two_dvd_nat
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc.pos.ne', Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc.pos.ne', Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

/-- For every subset of the simple primes, the reduced numerator and denominator are positive
and satisfy the remaining balance exactly. -/
theorem normalized {a c : ℕ} {S F : Finset ℕ} (ha : 0<a) (hc : Odd c)
    (sub : F ⊆ S) (pos : ∀ p ∈ F, 0<p)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p)) :
    let T := S\F
    let M := c*(∏ p ∈ F, p)
    let N := 3*(∏ p ∈ c.primeFactors, (1+p^c.factorization p))*(∏ p ∈ F, (1+p))
    let D := M/(M.gcd N)
    let V := N/(M.gcd N)
    0<D ∧ 0<V ∧ (2^a+1)*V*(∏ p ∈ T, (1+p)) = 6*2^a*D*(∏ p ∈ T, p) := by
  intro T M N D V
  let g := M.gcd N
  have hm : 0<M := Nat.mul_pos hc.pos (Finset.prod_pos pos)
  have hn : 0<N := by
    have hsig : 0 < ∏ p ∈ c.primeFactors, (1+p^c.factorization p) :=
      Finset.prod_pos fun _ _ => by omega
    have hsh : 0 < ∏ p ∈ F, (1+p) := Finset.prod_pos fun _ _ => by omega
    exact Nat.mul_pos (Nat.mul_pos (by decide) hsig) hsh
  have hg : 0<g := Nat.gcd_pos_of_pos_left N hm
  have hgd : g∣M := Nat.gcd_dvd_left _ _
  have hgv : g∣N := Nat.gcd_dvd_right _ _
  have hD : D*g=M := Nat.div_mul_cancel hgd
  have hV : V*g=N := Nat.div_mul_cancel hgv
  refine ⟨Nat.div_pos (Nat.le_of_dvd hm hgd) hg, Nat.div_pos (Nat.le_of_dvd hn hgv) hg, ?_⟩
  rw [sigma_pow_mul ha hc, ← Finset.prod_sdiff (f:=fun p => 1+p) sub,
    ← Finset.prod_sdiff (f:=fun p => p) sub] at bal
  have heq : (2^a+1)*N*(∏ p ∈ T, (1+p)) = 6*2^a*M*(∏ p ∈ T, p) := by
    dsimp only [M, N, T]
    linear_combination 3 * bal
  apply (Nat.mul_left_inj hg.ne').mp
  calc
    (2^a+1)*V*(∏ p ∈ T, (1+p))*g = (2^a+1)*(V*g)*(∏ p ∈ T, (1+p)) := by ring
    _ = 6*2^a*(D*g)*(∏ p ∈ T, p) := by rw [hV, hD]; exact heq
    _ = (6*2^a*D*(∏ p ∈ T, p))*g := by ring

end OMA.ResidualNormalizedBalance

/- Fixed prime divisors of a unitary-perfect balance with odd core 121 or 1089. -/

open Finset

namespace OMA.FixedCoreClosure

private theorem sigma_coprime_mul {m n : ℕ} (cop : m.Coprime n) :
    (∏ u ∈ (m*n : ℕ).primeFactors, (1 + u ^ (m*n : ℕ).factorization u)) = (∏ u ∈ (m : ℕ).primeFactors, (1 + u ^ (m : ℕ).factorization u)) * (∏ u ∈ (n : ℕ).primeFactors, (1 + u ^ (n : ℕ).factorization u)) := by
  change (m*n).factorization.prod (fun p k => 1+p^k) = _
  rw [Nat.factorization_mul_of_coprime cop, Finsupp.prod_add_index_of_disjoint
    cop.disjoint_primeFactors]
  rfl

private theorem sigma_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    (∏ u ∈ (p^a : ℕ).primeFactors, (1 + u ^ (p^a : ℕ).factorization u)) = p^a+1 := by
  simp [Nat.primeFactors_prime_pow ha.ne' hp, hp.factorization_pow, Nat.add_comm]

/-- Split off the contribution of 2 in the unitary divisor sum. -/
theorem sigma_pow_mul {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ u ∈ (2^a*c : ℕ).primeFactors, (1 + u ^ (2^a*c : ℕ).factorization u)) = (2^a + 1) * (∏ u ∈ (c : ℕ).primeFactors, (1 + u ^ (c : ℕ).factorization u)) := by
  rw [sigma_coprime_mul (hc.coprime_two_left.pow_left a), sigma_prime_pow Nat.prime_two ha]

private theorem sigma121 : (∏ u ∈ (121 : ℕ).primeFactors, (1 + u ^ (121 : ℕ).factorization u)) = 122 := by
  rw [show (121 : ℕ) = 11^2 by decide, sigma_prime_pow (by decide : Nat.Prime 11) (by decide)]
  decide

private theorem sigma1089 : (∏ u ∈ (1089 : ℕ).primeFactors, (1 + u ^ (1089 : ℕ).factorization u)) = 1220 := by
  change (∏ u ∈ (3^2*121 : ℕ).primeFactors, (1 + u ^ (3^2*121 : ℕ).factorization u)) = 1220
  rw [sigma_coprime_mul (by decide : Nat.Coprime (3^2) 121),
    sigma_prime_pow Nat.prime_three (by decide), sigma121]
  decide

/-- A prime outside the fixed core that divides the numerator occurs in the
set of simple primes. This holds for any fixed numerator. -/
theorem prime_mem {a c U q : ℕ} {S : Finset ℕ} (ps : ∀ p ∈ S, p.Prime)
    (balance : U * (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p))
    (pq : q.Prime) (neq : q ≠ 2) (nc : ¬q ∣ c)
    (h : q ∣ U * (∏ p ∈ S, (1+p))) : q ∈ S := by
  rw [balance] at h
  have bad : ¬q ∣ 2 := fun hq => neq ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp hq)
  have fixed : ¬q ∣ 2*(2^a*c) := by
    simpa only [pq.dvd_mul, not_or] using
      And.intro bad (And.intro (fun hq => bad (pq.dvd_of_dvd_pow hq)) nc)
  obtain ⟨p, hp, d⟩ := (pq.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp
    ((pq.dvd_mul.mp h).resolve_left fixed)
  rwa [(Nat.prime_dvd_prime_iff_eq pq (ps p hp)).mp d]

/-- Both cores force 61, whose successor forces 31. Core 121 also forces 3
from the odd exponent, while core 1089 forces 5 from its own divisor sum. -/
theorem forced {a c : ℕ} {S : Finset ℕ} (hc : c=121 ∨ c=1089)
    (ha : Odd a) (ps : ∀ p ∈ S, p.Prime)
    (balance : (∏ u ∈ (2^a*c : ℕ).primeFactors, (1 + u ^ (2^a*c : ℕ).factorization u))*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p)) :
    (if c=121 then ({3,31,61} : Finset ℕ) else {5,31,61}) ⊆ S := by
  have odd : Odd c := by rcases hc with rfl | rfl <;> decide
  rw [sigma_pow_mul ha.pos odd] at balance
  have d61 : 61 ∣ (∏ u ∈ (c : ℕ).primeFactors, (1 + u ^ (c : ℕ).factorization u)) := by rcases hc with rfl | rfl <;> norm_num [sigma121, sigma1089]
  have h61 : 61 ∈ S := prime_mem ps balance (by norm_num1) (by decide)
    (by rcases hc with rfl | rfl <;> decide)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d61 _) _)
  have d31 : 31 ∣ (∏ p ∈ S, (1+p)) := (by decide : 31 ∣ 1+(61:ℕ)).trans
    (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) h61)
  have h31 : 31 ∈ S := prime_mem ps balance (by norm_num1) (by decide)
    (by rcases hc with rfl | rfl <;> decide) (dvd_mul_of_dvd_right d31 _)
  rcases hc with rfl | rfl
  · have d3 : 3 ∣ 2^a+1 := by simpa using ha.nat_add_dvd_pow_add_pow 2 1
    have h3 : 3 ∈ S := prime_mem ps balance Nat.prime_three (by decide) (by decide)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d3 _) _)
    simp [Finset.insert_subset_iff, h3, h31, h61]
  · have d5 : 5 ∣ (∏ u ∈ (1089 : ℕ).primeFactors, (1 + u ^ (1089 : ℕ).factorization u)) := by rw [sigma1089]; decide
    have h5 : 5 ∈ S := prime_mem ps balance (by decide) (by decide) (by decide)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right d5 _) _)
    simp [Finset.insert_subset_iff, h5, h31, h61]

end OMA.FixedCoreClosure

/- The remaining unitary-divisor balances and allowed simple primes for cores 121 and 1089. -/

namespace OMA.FixedCoreBalances

open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 600000 in
theorem balances {a c : ℕ} {S : Finset ℕ} (hc : c=121 ∨ c=1089) (ha : Odd a)
    (ps : ∀ p ∈ S, p.Prime ∧ 3≤p ∧ ¬p∣2^a*c)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p)) :
    let F0 : Finset ℕ := if c=121 then {3,31,61} else {5,31,61}
    let R := S\(F0 ∪ (S∩{7}))
    let D : ℕ := if 7∈S then 847 else 121
    let V : ℕ := if 7∈S then 4096 else 512
    F0⊆S ∧ ((2^a+1)/3)*V*(∏ p ∈ R, (1+p)) = 2^(a+1)*D*(∏ p ∈ R, p) ∧
      ∀ p ∈ R, p.Prime ∧ p%3=1 ∧ p≠7 ∧ p≠11 ∧ p≠31 := by
  intro F0 R D V
  have hbase : F0 ⊆ S := OMA.FixedCoreClosure.forced hc ha (fun p hp => (ps p hp).1) bal
  let F := F0 ∪ (S∩{7})
  let M := c*(∏ p ∈ F, p)
  let N := 3*(∏ p ∈ c.primeFactors, (1+p^c.factorization p))*(∏ p ∈ F, (1+p))
  have hF : F ⊆ S := union_subset hbase inter_subset_left
  have hodd : Odd c := by rcases hc with rfl|rfl <;> decide
  have hcalc : M/(M.gcd N)=D ∧ N/(M.gcd N)=V := by
    dsimp only [M,N,F,F0,D,V]
    rcases hc with rfl|rfl <;> by_cases hs : 7∈S
    all_goals
      first | simp only [inter_singleton_of_mem hs, if_pos hs]
            | simp only [inter_singleton_of_notMem hs, if_neg hs]
      decide +kernel
  have hh := (OMA.ResidualNormalizedBalance.normalized ha.pos hodd hF
    (fun p hp => (ps p (hF hp)).1.pos) bal).2.2
  change (2^a+1)*(N/M.gcd N)*(∏ p ∈ R, (1+p)) = 6*2^a*(M/M.gcd N)*(∏ p ∈ R, p) at hh
  rw [hcalc.1, hcalc.2] at hh
  have hseed : 3 ∣ 2^a+1 := by
    have := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.twoPowOddModThree ha
    omega
  have hs3 := Nat.div_mul_cancel hseed
  have hbal : ((2^a+1)/3)*V*(∏ p ∈ R, (1+p)) = 2^(a+1)*D*(∏ p ∈ R, p) := by
    apply (Nat.mul_left_inj (by decide : (3:ℕ) ≠ 0)).mp
    calc
      ((2^a+1)/3)*V*(∏ p ∈ R, (1+p))*3 =
        (((2^a+1)/3)*3)*V*(∏ p ∈ R, (1+p)) := by ring
      _ = 6*2^a*D*(∏ p ∈ R, p) := by rw [hs3]; exact hh
      _ = (2^(a+1)*D*(∏ p ∈ R, p))*3 := by rw [pow_succ]; ring
  refine ⟨hbase,hbal,?_⟩
  have n3 (p : ℕ) (hp : p∈R) : p≠3 := by
    rintro rfl
    obtain ⟨hS,hout⟩ := mem_sdiff.mp hp
    rcases hc with rfl|rfl
    · exact hout (mem_union_left _ (by decide : 3 ∈ ({3,31,61}:Finset ℕ)))
    · exact (ps 3 hS).2.2 (dvd_mul_of_dvd_right (by decide : 3 ∣ 1089) _)
  have nd (p : ℕ) (hp : p∈R) : ¬3∣p := fun h =>
    n3 p hp (((ps p (mem_sdiff.mp hp).1).1.dvd_iff_eq (by decide : (3:ℕ)≠1)).mp h)
  have nprod : ¬ 3 ∣ ∏ p ∈ R, p := by
    intro h
    obtain ⟨p,hp,hd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h
    exact nd p hp hd
  have nD : ¬3∣D := by dsimp only [D]; split <;> decide
  have nRHS : ¬ 3 ∣ 2^(a+1)*D*(∏ p ∈ R, p) := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h|h
    · rcases Nat.prime_three.dvd_mul.mp h with h|h
      · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)
      · exact nD h
    · exact nprod h
  intro p hp
  obtain ⟨hS,hout⟩ := mem_sdiff.mp hp
  refine ⟨(ps p hS).1, ?_, ?_, ?_, ?_⟩
  · have hn0 : p%3 ≠ 0 := fun h => nd p hp (Nat.dvd_of_mod_eq_zero h)
    by_contra hn1
    have hs : 3 ∣ 1+p := by omega
    have hprod := hs.trans (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) hp)
    exact nRHS (hbal ▸ dvd_mul_of_dvd_right hprod _)
  · rintro rfl
    exact hout (mem_union_right _ (mem_inter.mpr ⟨hS,mem_singleton_self _⟩))
  · rintro rfl
    have hd : 11∣c := by rcases hc with rfl|rfl <;> decide
    exact (ps 11 hS).2.2 (dvd_mul_of_dvd_right hd _)
  · rintro rfl
    have hx : 31∈F0 := by rcases hc with rfl|rfl <;> decide
    exact hout (mem_union_left _ hx)

end OMA.FixedCoreBalances

namespace OMA.FixedCores121And1089

open Finset

/-- The full unitary-perfect product balance is incompatible with either of these odd cores
at any odd exponent of two. -/
theorem exclusion {a c : ℕ} {S : Finset ℕ} (hc : c = 121 ∨ c = 1089) (ha : Odd a)
    (ps : ∀ p ∈ S, p.Prime ∧ 3 ≤ p ∧ ¬p ∣ 2^a*c)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*
      (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p)) : False := by
  classical
  let F0 := if c=121 then ({3,31,61}:Finset ℕ) else {5,31,61}
  let R := S \ (F0 ∪ (S ∩ {7}))
  let D := if 7∈S then 847 else 121
  let V := if 7∈S then 4096 else 512
  have src := FixedCoreBalances.balances hc ha ps bal
  change F0⊆S ∧ ((2^a+1)/3)*V*(∏ p ∈ R, (1+p)) = 2^(a+1)*D*(∏ p ∈ R, p) ∧
    ∀ p ∈ R, p.Prime ∧ p%3=1 ∧ p≠7 ∧ p≠11 ∧ p≠31 at src
  obtain ⟨_, reduced, good⟩ := src
  have cases' : (D=121 ∧ V=512) ∨ (D=847 ∧ V=4096) := by
    by_cases hit : 7∈S <;> simp [D,V,hit]
  have facts : 512 ∣ V ∧ Odd D ∧ D∣847 ∧ 0<D := by
    rcases cases' with ⟨d,v⟩ | ⟨d,v⟩ <;> rw [d,v] <;> decide
  have hodd (p : ℕ) (hp : p∈R) : Odd p := by
    apply (good p hp).1.odd_of_ne_two
    intro h
    have mod := (good p hp).2.1
    omega
  have room := Core847Gap.binary_room facts.1 facts.2.1 hodd reduced
  have seed_div : 3∣2^a+1 := by simpa using ha.nat_add_dvd_pow_add_pow 2 1
  have exact_div := Nat.div_mul_cancel seed_div
  have norm : (2^a+1)*V*(∏p∈R,(1+p))=6*2^a*D*(∏p∈R,p) := by
    calc
      (2^a+1)*V*(∏p∈R,(1+p)) = 3*(((2^a+1)/3)*V*(∏p∈R,(1+p))) := by
        calc
          _ = (((2^a+1)/3)*3)*V*(∏p∈R,(1+p)) := by rw [exact_div]
          _ = _ := by ring
      _ = 3*(2^(a+1)*D*(∏p∈R,p)) := congrArg (3*·) reduced
      _ = 6*2^a*D*(∏p∈R,p) := by rw [pow_succ]; ring
  have bound := Core847Bound.minimum_ratio (fun p hp => ⟨(good p hp).1, (good p hp).2.1⟩)
    (fun h => (good 7 h).2.2.1 rfl) (fun h => (good 11 h).2.2.2.1 rfl)
    (fun h => (good 31 h).2.2.2.2 rfl) facts.2.2.1 facts.2.2.2 (by omega : 7≤a) norm
  rcases cases' with ⟨d,v⟩ | ⟨d,v⟩ <;> rw [d,v] at bound <;> norm_num at bound

end OMA.FixedCores121And1089

namespace OMA.ResidualTernaryBound

/-- The factor of three in 6 cancels the compulsory three in the binary shift.
The remaining three-adic exponent counts the exponent of the binary index, the
numerator's valuation and all valuations of shifted primes in the remainder. -/
theorem exact_ledger {a D V : ℕ} {T : Finset ℕ} (ha : Odd a) (hd : 0 < D) (hv : 0 < V)
    (hp : ∀ p ∈ T, p.Prime) (h3 : 3 ∉ T)
    (balance : (2^a+1)*V*(∏ p ∈ T, (1+p)) = 6*2^a*D*(∏ p ∈ T, p)) :
    D.factorization 3 = a.factorization 3 + V.factorization 3 + ∑ p ∈ T, (1+p).factorization 3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hm {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
      (x*y).factorization 3=x.factorization 3+y.factorization 3 := by
    rw [Nat.factorization_mul hx.ne' hy.ne', Finsupp.add_apply]
  have hT : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p h => (hp p h).pos
  have hplus : 0 < ∏ p ∈ T, (1+p) := Finset.prod_pos fun p _ => by omega
  have hzero : (∏ p ∈ T, p).factorization 3 = 0 := by
    rw [Nat.factorization_prod_apply (fun p h => (hp p h).ne_zero)]
    apply Finset.sum_eq_zero
    intro p h
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun d => h3 (((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (hp p h)).mp d).symm ▸ h)
  have lte := padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (by decide : Odd 3)
    (by decide) (by decide) ha
  have hbin : (2^a+1).factorization 3 = 1 + a.factorization 3 := by
    rw [Nat.factorization_def _ (by decide : Nat.Prime 3), Nat.factorization_def _ (by decide : Nat.Prime 3)]
    simpa only [one_pow, show padicValNat 3 (2+1)=1 by decide +kernel] using lte
  have hpow : (2^a).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬3 ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow h))
  have h6 : Nat.factorization 6 3=1 := by decide +kernel
  have E := congrArg (fun n : ℕ => n.factorization 3) balance
  change ((2^a+1)*V*(∏ p ∈ T, (1+p))).factorization 3 =
    (6*2^a*D*(∏ p ∈ T, p)).factorization 3 at E
  simp (disch := positivity) only [hm, hzero, hpow, h6, hbin] at E
  rw [Nat.factorization_prod_apply (fun p (_ : p ∈ T) => by omega : ∀ p ∈ T, 1+p ≠ 0)] at E
  omega

/-- Each residual prime congruent to two modulo three uses at least one copy of
three, in addition to the copies already used by the index and numerator. -/
theorem ternary_power_dvd {a D V : ℕ} {T : Finset ℕ} (ha : Odd a) (hd : 0 < D) (hv : 0 < V)
    (hp : ∀ p ∈ T, p.Prime) (h3 : 3 ∉ T)
    (balance : (2^a+1)*V*(∏ p ∈ T, (1+p)) = 6*2^a*D*(∏ p ∈ T, p)) :
    3^(a.factorization 3 + V.factorization 3 + (T.filter (fun p => p%3=2)).card) ∣ D := by
  apply ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hd.ne').mpr
  rw [exact_ledger ha hd hv hp h3 balance]
  apply Nat.add_le_add_left
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro p _
  split_ifs with h
  · exact (by decide : Nat.Prime 3).factorization_pos_of_dvd (by omega)
      (Nat.dvd_of_mod_eq_zero (by omega))
  · exact Nat.zero_le _

/-- If the reduced denominator has no three, neither the binary index nor
the numerator uses one, and every residual prime is one modulo three. -/
theorem coprime_denominator {a D V : ℕ} {T : Finset ℕ} (ha : Odd a) (hd : 0 < D) (hv : 0 < V)
    (hp : ∀ p ∈ T, p.Prime) (h3 : 3 ∉ T)
    (balance : (2^a+1)*V*(∏ p ∈ T, (1+p)) = 6*2^a*D*(∏ p ∈ T, p))
    (hD : ¬3 ∣ D) : ¬3 ∣ a ∧ ¬3 ∣ V ∧ ∀ p ∈ T, p%3=1 := by
  have h := (Nat.prime_three.pow_dvd_iff_le_factorization hd.ne').mp (ternary_power_dvd ha hd hv hp h3 balance)
  rw [Nat.factorization_eq_zero_of_not_dvd hD] at h
  refine ⟨fun d => ?_,fun d => ?_,?_⟩
  · have := Nat.prime_three.factorization_pos_of_dvd ha.pos.ne' d
    omega
  · have := Nat.prime_three.factorization_pos_of_dvd hv.ne' d
    omega
  · intro p hpt
    have hpos : p%3 ≠ 0 := fun e => h3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p hpt)).mp (Nat.dvd_of_mod_eq_zero e)).symm ▸ hpt)
    have hs : (T.filter (fun p => p%3=2)) = ∅ := Finset.card_eq_zero.mp (by omega)
    have hn : p%3 ≠ 2 := by
      intro he
      have hm : p ∈ T.filter (fun r => r%3=2) := Finset.mem_filter.mpr ⟨hpt,he⟩
      exact (Finset.notMem_empty p) (hs ▸ hm)
    omega

end OMA.ResidualTernaryBound

namespace OMA.Core148225Forcing

/-- The odd exponent forces 3. The fixed unitary divisor sum forces 13 and 61,
and the factor 1+61 then forces 31. -/
theorem forced {a : ℕ} {S : Finset ℕ}
    (_ha : 0 < a) (ho : Odd a) (hpr : ∀ p ∈ S, p.Prime)
    (bal : (2^a+1)*158600*(∏ p ∈ S, (1+p)) =
      2*(2^a*148225)*(∏ p ∈ S, p)) : ({3,13,31,61} : Finset ℕ) ⊆ S := by
  have member {r : ℕ} (pr : r.Prime) (c2 : r.Coprime 2) (cc : r.Coprime 148225)
      (left : r ∣ (2^a+1)*158600*(∏ p ∈ S, (1+p))) : r ∈ S := by
    rw [bal] at left
    have dv := (c2.mul_right ((c2.pow_right a).mul_right cc)).dvd_of_dvd_mul_left left
    rw [← Nat.primeFactors_prod hpr]
    exact Nat.mem_primeFactors.mpr ⟨pr, dv,
      Finset.prod_ne_zero_iff.mpr (fun p hp => (hpr p hp).ne_zero)⟩
  have h3 : (3 : ℕ) ∣ 2^a+1 := by
    simpa using ho.nat_add_dvd_pow_add_pow 2 1
  have mem3 : 3 ∈ S := member (by decide) (by decide) (by decide)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3 _) _)
  have mem13 : 13 ∈ S := member (by decide) (by decide) (by decide)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 13 ∣ (158600 : ℕ)) _) _)
  have mem61 : 61 ∈ S := member (by decide) (by decide) (by decide)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 61 ∣ (158600 : ℕ)) _) _)
  have mem31 : 31 ∈ S := member (by decide) (by decide) (by decide)
    (dvd_mul_of_dvd_right ((by decide : 31 ∣ 1+(61 : ℕ)).trans
      (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) mem61)) _)
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact mem3
  · exact mem13
  · exact mem31
  · exact mem61

set_option maxRecDepth 8192 in
/-- Numerical unitary divisor sum and the two factors after gcd reduction. -/
theorem numerals :
    (∏ p ∈ (148225 : ℕ).primeFactors, (1+p^(148225 : ℕ).factorization p)) = 158600 ∧
    let F := ({3,13,31,61} : Finset ℕ)
    let N := 3*158600*(∏ p ∈ F, (1+p))
    let M := 148225*(∏ p ∈ F, p)
    M/M.gcd N = 847 ∧ N/M.gcd N = 4096 := by
  decide +kernel

end OMA.Core148225Forcing

/- The reduced unitary-divisor balance for the fixed odd core 148225. -/

namespace OMA.Core148225

open Finset

/-- The reduced numerator 4096 and denominator 847 violate the minimum ratio
once the four indicated residual primes have been excluded. -/
theorem residual_contradiction {a : ℕ} {T : Finset ℕ} (ha : Odd a)
    (hp : ∀ p ∈ T, p.Prime ∧ 3≤p) (n3 : 3∉T) (n7 : 7∉T) (n11 : 11∉T) (n31 : 31∉T)
    (norm : (2^a+1)*4096*(∏ p ∈ T, (1+p)) = 6*2^a*847*(∏ p ∈ T, p)) : False := by
  have hseed : 3 ∣ 2^a+1 := by simpa using ha.nat_add_dvd_pow_add_pow 2 1
  have hdiv := Nat.div_mul_cancel hseed
  have reduced : ((2^a+1)/3)*4096*(∏ p ∈ T, (1+p)) = 2^(a+1)*847*(∏ p ∈ T, p) := by
    apply (Nat.mul_left_inj (by decide : (3:ℕ)≠0)).mp
    calc
      ((2^a+1)/3)*4096*(∏ p ∈ T, (1+p))*3 =
        (((2^a+1)/3)*3)*4096*(∏ p ∈ T, (1+p)) := by ring
      _ = 6*2^a*847*(∏ p ∈ T, p) := by rw [hdiv]; exact norm
      _ = 2^(a+1)*847*(∏ p ∈ T, p)*3 := by rw [pow_succ]; ring
  have no3 (p : ℕ) (h : p∈T) : ¬3∣p := fun hd =>
    n3 ((((hp p h).1.dvd_iff_eq (by decide : (3:ℕ)≠1)).mp hd) ▸ h)
  have nprod : ¬3 ∣ ∏ p ∈ T, p := by
    intro hd
    obtain ⟨p,h,d⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp hd
    exact no3 p h d
  have rhs : ¬ 3 ∣ 2^(a+1)*847*(∏ p ∈ T, p) := by
    intro hd
    rcases Nat.prime_three.dvd_mul.mp hd with hd|hd
    · rcases Nat.prime_three.dvd_mul.mp hd with hd|hd
      · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow hd)
      · exact (by decide : ¬3∣847) hd
    · exact nprod hd
  have one (p : ℕ) (h : p∈T) : p%3=1 := by
    have h0 : p%3≠0 := fun hz => no3 p h (Nat.dvd_of_mod_eq_zero hz)
    by_contra hn
    have d : 3 ∣ 1+p := by omega
    have du := d.trans (dvd_prod_of_mem (fun s : ℕ => 1+s) h)
    exact rhs (reduced ▸ dvd_mul_of_dvd_right du _)
  have oddp (p : ℕ) (h : p∈T) : Odd p :=
    (hp p h).1.odd_of_ne_two (by have := (hp p h).2; omega)
  have room := OMA.Core847Gap.binary_room (by decide : 512∣4096) (by decide : Odd 847) oddp reduced
  have limit := OMA.Core847Bound.minimum_ratio (fun p h => ⟨(hp p h).1,one p h⟩)
    n7 n11 n31 (dvd_refl 847) (by decide : 0<847) (by omega : 7≤a) norm
  norm_num at limit

/-- Cancellation of the four forced primes leaves the impossible residual balance. -/
theorem exclusion_of_forced {a : ℕ} {S : Finset ℕ} (ha : Odd a)
    (ps : ∀ p ∈ S, p.Prime ∧ 3≤p ∧ ¬p∣2^a*148225)
    (bal : (∏ p ∈ (2^a*148225).primeFactors, (1+p^(2^a*148225).factorization p))*
      (∏ p ∈ S, (1+p)) = 2*(2^a*148225)*(∏ p ∈ S, p))
    (sub : ({3,13,31,61} : Finset ℕ)⊆S) : False := by
  let F : Finset ℕ := {3,13,31,61}
  let T := S\F
  have hn := (OMA.ResidualNormalizedBalance.normalized ha.pos (by decide : Odd 148225) sub
    (fun p hp => (ps p (sub hp)).1.pos) bal).2.2
  let M := 148225*(∏ p ∈ F, p)
  let N := 3*(∏ p ∈ (148225:ℕ).primeFactors, (1+p^(148225:ℕ).factorization p))*(∏ p ∈ F, (1+p))
  have facts := OMA.Core148225Forcing.numerals
  have num : N/M.gcd N=4096 := by
    dsimp only [N,M,F]
    rw [facts.1]
    exact facts.2.2
  have den : M/M.gcd N=847 := by
    dsimp only [N,M,F]
    rw [facts.1]
    exact facts.2.1
  change (2^a+1)*(N/M.gcd N)*(∏ p ∈ T, (1+p))=6*2^a*(M/M.gcd N)*(∏ p ∈ T, p) at hn
  rw [num,den] at hn
  have core_forbidden (p : ℕ) (d : p∣148225) : p∉T := fun h =>
    (ps p (mem_sdiff.mp h).1).2.2 (dvd_mul_of_dvd_right d _)
  exact residual_contradiction ha (fun p h => ⟨(ps p (mem_sdiff.mp h).1).1,
      (ps p (mem_sdiff.mp h).1).2.1⟩)
    (fun h => (mem_sdiff.mp h).2 (by decide))
    (core_forbidden 7 (by decide)) (core_forbidden 11 (by decide))
    (fun h => (mem_sdiff.mp h).2 (by decide)) hn

/-- The core 5²·7²·11² admits no completion for any odd binary exponent. -/
theorem exclusion {a c : ℕ} {S : Finset ℕ} (hc : c=148225) (ha : Odd a)
    (ps : ∀ p ∈ S, p.Prime ∧ 3≤p ∧ ¬p∣2^a*c)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*
      (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S, p)) : False := by
  subst c
  apply exclusion_of_forced ha ps bal
  apply OMA.Core148225Forcing.forced ha.pos ha (fun p hp => (ps p hp).1)
  rw [OMA.ResidualNormalizedBalance.sigma_pow_mul ha.pos (by decide : Odd 148225)] at bal
  simpa only [OMA.Core148225Forcing.numerals.1] using bal

end OMA.Core148225

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1_H1_R1_H2_R2

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ t ∈ c.primeFactors, 2 ≤ c.factorization t) →
    (∃ t ∈ c.primeFactors, t % 3 ≠ 1) → c ≠ 121 → c ≠ 1089 → c ≠ 148225 →
    ∀ m : ℕ, ∃ L : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    let b := 2^a*c
    let u := ∏ t ∈ b.primeFactors, (1+t^b.factorization t)
    let F := S ∩ ({3,5,7,11,13,31,61} : Finset ℕ)
    let T := S \ F
    let M := c*(∏ t ∈ F,t)
    let N := 3*(∏ t ∈ c.primeFactors,(1+t^c.factorization t))*(∏ t ∈ F,(1+t))
    let D := M/(M.gcd N)
    let V := N/(M.gcd N)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ t ∈ S, t.Prime ∧ ¬ t ∣ b) →
    u*(∏ t ∈ S, (1+t)) = (2*b)*(∏ t ∈ S,t) →
    a%2 = 1 → a.primeFactors.card = m → ¬ a.Prime →
    (∃ t ∈ T, t%3 = 2) →
    3^(a.factorization 3 + V.factorization 3 + (T.filter (fun p => p%3=2)).card) ∣ D →
    ∀ p r : ℕ, p ∈ S → r ∈ S → p*r ∣ 2^a+1 →
    let d := orderOf (-2 : ZMod p)
    1 < d → d < orderOf (-2 : ZMod r) →
    ∀ q ∈ d.primeFactors, q ≤ L

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ t ∈ c.primeFactors, 2 ≤ c.factorization t) →
    (∃ t ∈ c.primeFactors, t % 3 ≠ 1) → c ≠ 121 → c ≠ 1089 → c ≠ 148225 →
    ∀ m : ℕ, ∃ L : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    let b := 2^a*c
    let u := ∏ t ∈ b.primeFactors, (1+t^b.factorization t)
    let F := S ∩ ({3,5,7,11,13,31,61} : Finset ℕ)
    let T := S \ F
    let M := c*(∏ t ∈ F,t)
    let N := 3*(∏ t ∈ c.primeFactors,(1+t^c.factorization t))*(∏ t ∈ F,(1+t))
    let D := M/(M.gcd N)
    let V := N/(M.gcd N)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ t ∈ S, t.Prime ∧ ¬ t ∣ b) →
    u*(∏ t ∈ S, (1+t)) = (2*b)*(∏ t ∈ S,t) →
    a%2 = 1 → a.primeFactors.card = m → ¬ a.Prime →
    (∀ t ∈ T, t%3 = 1) →
    (D ∣ 847 → 43579264*D ≤ 8980335*V) →
    ∀ p r : ℕ, p ∈ S → r ∈ S → p*r ∣ 2^a+1 →
    let d := orderOf (-2 : ZMod p)
    1 < d → d < orderOf (-2 : ZMod r) →
    ∀ q ∈ d.primeFactors, q ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  intro h1 h2 c hc mult mixed m
  by_cases already : (c = 121 ∨ c = 1089) ∨ c = 148225
  · refine ⟨0,?_⟩
    intro a S
    dsimp only
    intro ha _ sub primes bal parity _ comp
    have support (t : ℕ) (ht : t ∈ S) : t.Prime ∧ 3 ≤ t ∧ ¬ t ∣ 2^a*c :=
      ⟨(primes t ht).1,(Finset.mem_Icc.mp (sub ht)).1,(primes t ht).2⟩
    exact False.elim (already.elim
      (fun hc => OMA.FixedCores121And1089.exclusion hc (Nat.odd_iff.mpr parity) support bal)
      (fun hc => OMA.Core148225.exclusion hc (Nat.odd_iff.mpr parity) support bal))
  have c121 : c ≠ 121 := fun e => already (Or.inl (Or.inl e))
  have c1089 : c ≠ 1089 := fun e => already (Or.inl (Or.inr e))
  have c148225 : c ≠ 148225 := fun e => already (Or.inr e)
  obtain ⟨B,hB⟩ := h1 c hc mult mixed c121 c1089 c148225 m
  obtain ⟨C,hC⟩ := h2 c hc mult mixed c121 c1089 c148225 m
  refine ⟨max B C,?_⟩
  intro a S
  dsimp only
  intro ha four sub primes bal parity count comp p r hp hr hpr hlo hhi q hq
  let F := S ∩ ({3,5,7,11,13,31,61} : Finset ℕ)
  let T := S \ F
  let M := c*(∏ t ∈ F,t)
  let N := 3*(∏ t ∈ c.primeFactors,(1+t^c.factorization t))*(∏ t ∈ F,(1+t))
  let D := M/(M.gcd N)
  let V := N/(M.gcd N)
  have Fsub : F ⊆ S := Finset.inter_subset_left
  have pout {s : ℕ} (hs : s ∈ ({3,5,7,11,13,31,61} : Finset ℕ)) : s ∉ T := by
    intro h
    exact (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp h).1,hs⟩)
  have primeT (s : ℕ) (hs : s ∈ T) : s.Prime := (primes s (Finset.mem_sdiff.mp hs).1).1
  have oa : Odd a := Nat.odd_iff.mpr parity
  have a7 : 7 ≤ a := by
    by_contra! h
    have eq : a = 5 := by omega
    exact comp (eq ▸ (by decide : Nat.Prime 5))
  obtain ⟨dpos,vpos,ledger⟩ := OMA.ResidualNormalizedBalance.normalized (by omega : 0<a) hc Fsub
    (fun t ht => (primes t (Fsub ht)).1.pos) bal
  change 0 < D at dpos
  change 0 < V at vpos
  change (2^a+1)*V*(∏ t ∈ T,(1+t)) = 6*2^a*D*(∏ t ∈ T,t) at ledger
  by_cases bad : ∃ t ∈ T, t%3 = 2
  · have budget := OMA.ResidualTernaryBound.ternary_power_dvd oa dpos vpos primeT (pout (by decide)) ledger
    exact (hB a S ha four sub primes bal parity count comp bad budget p r hp hr hpr hlo hhi q hq).trans
      (le_max_left _ _)
  · have good (s : ℕ) (hs : s ∈ T) : s%3 = 1 := by
      have ne2 : s%3 ≠ 2 := fun e => bad ⟨s,hs,e⟩
      have ne0 : s%3 ≠ 0 := by
        intro e
        have hdiv : 3 ∣ s := Nat.dvd_of_mod_eq_zero e
        have eq : 3 = s := (Nat.dvd_prime (primeT s hs)).mp hdiv |>.resolve_left (by decide)
        exact (pout (show 3 ∈ ({3,5,7,11,13,31,61} : Finset ℕ) by decide)) (eq ▸ hs)
      omega
    have price (cap : D∣847) : 43579264*D ≤ 8980335*V :=
      OMA.Core847Bound.minimum_ratio (fun s hs => ⟨primeT s hs,good s hs⟩)
        (pout (by decide)) (pout (by decide)) (pout (by decide)) cap dpos a7 ledger
    exact (hC a S ha four sub primes bal parity count comp good price p r hp hr hpr hlo hhi q hq).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1_H1_R1_H2_R2

