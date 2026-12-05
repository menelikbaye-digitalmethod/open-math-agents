import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1
/- References:
Repository reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1 (2026), S_mem and S_sq.
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean
Repository reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H1.R1.H2.R1.H1.R1.H2.R2 (2026), forest_weight and geometric sum.
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H1.R1.H2.R1.H1.R1.H2.R2.lean
-/

open Finset
open scoped BigOperators

namespace Erdos1052Residual13

private theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

private theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

-- Each prime outside L is assigned a divisor in U, and no divisor is used twice.
private theorem forest_weight {U L : Finset ℕ} (w : ℕ → ℚ) (f : ℕ → ℕ)
    (hL : L ⊆ U) (hn : ∀ p∈U, 0 ≤ w p)
    (hmap : ∀ p∈U\L, f p ∈ U)
    (hinj : ∀ p∈U\L, ∀ r∈U\L, f p = f r → p=r)
    (hhalf : ∀ p∈U\L, (19/10)*w p ≤ w (f p)) :
    ∑ p ∈ U, w p ≤ (19/9) * ∑ p ∈ L, w p := by
  have himg : (U\L).image f ⊆ U := by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    exact hmap p hp
  have h₁ : (19/10)*(∑ p ∈ U\L, w p) ≤ ∑ p ∈ U\L, w (f p) := by
    rw [mul_sum]
    exact sum_le_sum hhalf
  have h₂ : (∑ p ∈ U\L, w (f p)) ≤ ∑ p ∈ U, w p := by
    calc
      _ = ∑ p ∈ (U\L).image f, w p := (sum_image (fun p hp r hr => hinj p hp r hr)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg himg (fun p hp _ => hn p hp)
  have h₃ := sum_sdiff (f := w) hL
  linarith

private def forced : Finset ℕ := {5, 7, 11, 13, 23, 43, 137, 257, 547}

private def weight (p : ℕ) : ℚ := 1 / ((p : ℚ) + 1)

private lemma twice_dvd_shift {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p + 1) : 2 * q ∣ p + 1 := by
  have hd2 : 2 ∣ p + 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    exact ⟨k + 1, by omega⟩
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ hd2 hd
  exact Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h).symm)

private lemma thirteen_floor {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : 13 ∣ p + 1) : 103 ≤ p := by
  have hp1 := hp.two_le
  obtain ⟨k, hk⟩ := twice_dvd_shift hp hp2 (by decide : Nat.Prime 13) (by decide) hd
  by_contra! h
  norm_num at hk
  have hcases : p = 25 ∨ p = 51 ∨ p = 77 := by omega
  rcases hcases with rfl | rfl | rfl <;> exact (by decide : ¬ Nat.Prime _) hp

private lemma geometric_half (I : Finset ℕ) :
    (∑ k ∈ I, (1 / 2 : ℚ) ^ k) ≤ 2 := by
  obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range I
  have hsum (m : ℕ) : (∑ k ∈ Finset.range m, (1 / 2 : ℚ) ^ k) =
      2 * (1 - (1 / 2 : ℚ) ^ m) := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  calc
    _ ≤ ∑ k ∈ Finset.range n, (1 / 2 : ℚ) ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg hn (by intros; positivity)
    _ ≤ _ := by
      rw [hsum]
      have := pow_nonneg (show (0 : ℚ) ≤ 1 / 2 by norm_num) n
      linarith

private lemma mersenne_weight (M : Finset ℕ) (hfloor : ∀ p ∈ M, 103 ≤ p)
    (hm : ∀ p ∈ M, ∃ j : ℕ, p + 1 = 2 ^ j) :
    ∑ p ∈ M, weight p ≤ 1 / 64 := by
  classical
  have hall (p : ℕ) (hp : p ∈ M) : ∃ k : ℕ, p + 1 = 128 * 2 ^ k := by
    obtain ⟨j, hj⟩ := hm p hp
    have hlo := hfloor p hp
    have jlo : 7 ≤ j := by
      by_contra! h
      have hle := Nat.pow_le_pow_right (n := 2) (by decide) (show j ≤ 6 by omega)
      norm_num at hle
      omega
    refine ⟨j - 7, ?_⟩
    have he : j = 7 + (j - 7) := by omega
    calc
      p + 1 = 2 ^ j := hj
      _ = 2 ^ (7 + (j - 7)) := congrArg (fun k : ℕ => 2 ^ k) he
      _ = _ := by rw [pow_add]; norm_num
  let K (p : ℕ) := if h : p ∈ M then (hall p h).choose else 0
  have hK (p : ℕ) (hp : p ∈ M) : p + 1 = 128 * 2 ^ K p := by
    simpa only [K, dif_pos hp] using (hall p hp).choose_spec
  have hinj : Set.InjOn K (M : Set ℕ) := by
    intro x hx y hy he
    have h1 := hK x hx
    have h2 := hK y hy
    rw [he] at h1
    omega
  calc
    _ = ∑ p ∈ M, (1 / 128 : ℚ) * (1 / 2 : ℚ) ^ K p := by
      apply Finset.sum_congr rfl
      intro p hp
      have he : (p : ℚ) + 1 = 128 * (2 : ℚ) ^ K p := by exact_mod_cast hK p hp
      rw [weight, he]
      simp [one_div, mul_inv_rev, inv_pow, mul_comm]
    _ = (1 / 128 : ℚ) * ∑ k ∈ M.image K, (1 / 2 : ℚ) ^ k := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ (1 / 128 : ℚ) * 2 :=
      mul_le_mul_of_nonneg_left (geometric_half _) (by norm_num)
    _ = _ := by norm_num

private lemma count_weight (B : Finset ℕ) {n : ℕ} (hcard : B.card ≤ n)
    (hfloor : ∀ p ∈ B, 103 ≤ p) : ∑ p ∈ B, weight p ≤ (n : ℚ) / 104 := by
  calc
    _ ≤ ∑ _p ∈ B, (1 / 104 : ℚ) := by
      apply Finset.sum_le_sum
      intro p hp
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast Nat.succ_le_succ (hfloor p hp))
    _ = (B.card : ℚ) / 104 := by simp [div_eq_mul_inv]
    _ ≤ _ := by gcongr

private lemma prod_complement (T : Finset ℕ) (x : ℕ → ℚ)
    (hx : ∀ p ∈ T, 0 ≤ x p ∧ x p ≤ 1) :
    1 - ∑ p ∈ T, x p ≤ ∏ p ∈ T, (1 - x p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    have hi := hx p (Finset.mem_insert_self p T)
    have hs : 0 ≤ ∑ q ∈ T, x q :=
      Finset.sum_nonneg (fun q hq => (hx q (Finset.mem_insert_of_mem hq)).1)
    have hm := mul_le_mul_of_nonneg_left
      (ih (fun q hq => hx q (Finset.mem_insert_of_mem hq))) (sub_nonneg.mpr hi.2)
    have hmul := mul_nonneg hi.1 hs
    nlinarith only [hm, hmul]

private lemma occupied {q : ℕ} (hq : q ∈ forced)
    (h5 : q ≠ 5) (h13 : q ≠ 13) (h257 : q ≠ 257) (h547 : q ≠ 547) :
    ∃ j ∈ forced, q ∣ j + 1 := by
  simp [forced, h5, h13, h257, h547] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact ⟨13, by decide, by decide⟩
  · exact ⟨43, by decide, by decide⟩
  · exact ⟨137, by decide, by decide⟩
  · exact ⟨257, by decide, by decide⟩
  · exact ⟨547, by decide, by decide⟩

private lemma forced_prod : ∏ p ∈ forced, p = 95332589587235 := by decide

private lemma forced_prod_succ : ∏ p ∈ forced, (p + 1) = 166147491299328 := by decide

private lemma balance_bound {a : ℕ} {P : Finset ℕ} (ha : 9 ≤ a)
    (hF : forced ⊆ P)
    (E : (2 ^ a + 1) * 2188 * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 2187 * (∏ p ∈ P, p)) :
    (∏ p ∈ P \ forced, ((p : ℚ) / ((p : ℚ) + 1))) < 7 / 8 := by
  let ratio (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) + 1)
  change (∏ p ∈ P \ forced, ratio p) < _
  have hf : ∏ p ∈ forced, ratio p = (95332589587235 : ℚ) / 166147491299328 := by
    have hf1 : (∏ p ∈ forced, (p : ℚ)) = 95332589587235 := by
      simpa only [Nat.cast_prod, Nat.cast_ofNat] using
        congrArg (fun n : ℕ => (n : ℚ)) forced_prod
    have hf2 : (∏ p ∈ forced, ((p : ℚ) + 1)) = 166147491299328 := by
      simpa only [Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
        congrArg (fun n : ℕ => (n : ℚ)) forced_prod_succ
    simp only [ratio, Finset.prod_div_distrib, hf1, hf2]
  have hsplit := Finset.prod_sdiff (f := ratio) hF
  rw [hf] at hsplit
  have hr : (∏ p ∈ P, ratio p) = (2188 : ℚ) / 4374 * (1 + 1 / (2 : ℚ) ^ a) := by
    have hE : ((2 : ℚ) ^ a + 1) * 2188 * (∏ p ∈ P, ((p : ℚ) + 1)) =
        (2 : ℚ) ^ (a + 1) * 2187 * (∏ p ∈ P, (p : ℚ)) := by
      simpa only [Nat.cast_prod, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one,
        Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ℚ)) E
    have hd : 0 < ∏ p ∈ P, ((p : ℚ) + 1) := Finset.prod_pos (by intros; positivity)
    have hx : (0 : ℚ) < 2 ^ a := by positivity
    simp only [ratio, Finset.prod_div_distrib]
    field_simp
    rw [pow_succ] at hE
    linarith only [hE]
  have hx : (512 : ℚ) ≤ (2 : ℚ) ^ a := by
    exact_mod_cast (Nat.pow_le_pow_right (n := 2) (by decide) ha)
  have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 512) hx
  have hb := mul_le_mul_of_nonneg_left (add_le_add_left hi 1)
    (by norm_num : (0 : ℚ) ≤ 2188 / 4374)
  rw [hr] at hsplit
  linarith only [hsplit, hb]

end Erdos1052Residual13

open Erdos1052Residual13

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1_H4_R1.H3 := by
  classical
  intro a P ha _ha16 _ha48 _ha112 hP hF hclosed _h7 hbudget E r hr _hrF hmin _h5 h13
  change forced ⊆ P at hF
  let T := P \ forced
  have tp {p : ℕ} (hp : p ∈ T) : p ∈ P := (Finset.mem_sdiff.mp hp).1
  have tn {p : ℕ} (hp : p ∈ T) : p ∉ forced := (Finset.mem_sdiff.mp hp).2
  have hlo (p : ℕ) (hp : p ∈ T) : 103 ≤ p :=
    (thirteen_floor (hP r hr).1 (hP r hr).2.1 h13).trans (hmin p (tp hp) (tn hp))
  have hP' (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 := ⟨(hP p hp).1, (hP p hp).2.1⟩
  have hK (q : ℕ) (hq : q.Prime) (hd : q ∣ 2187) : q ∈ ({3} : Finset ℕ) := by
    rw [show 2187 = (3 : ℕ) ^ 7 by decide] at hd
    exact Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow hd))
  have prop_mem {q p : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
      (hp : p ∈ P) (hd : q ∣ p + 1) : q ∈ P :=
    S_mem hP' hK E hq hq2 (by simpa using hq3)
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  have unique {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
      {p p' : ℕ} (hp : p ∈ P) (hp' : p' ∈ P) (hd : q ∣ p + 1)
      (hd' : q ∣ p' + 1) : p = p' := by
    by_contra hne
    apply S_sq hP' hK E hq hq2 (by simpa using hq3)
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]
        exact hp'
    have hdiv := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
    rw [Finset.prod_pair hne] at hdiv
    exact ((mul_dvd_mul hd hd').trans hdiv).mul_left _
  -- The primes in L have no odd divisor of their shift in the residual set T.
  let L := T.filter (fun p => ¬ ∃ q ∈ T, q ∣ p + 1)
  have hLT : L ⊆ T := Finset.filter_subset _ _
  have htags (p : ℕ) (hp : p ∈ L) :
      (∃ j : ℕ, p + 1 = 2 ^ j) ∨ 3 ∣ p + 1 ∨ 5 ∣ p + 1 ∨ 13 ∣ p + 1 := by
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with h | ⟨q, hq, hd, ho⟩
    · exact Or.inl h
    have hq2 : q ≠ 2 := by
      intro he
      subst q
      exact (by decide : ¬ Odd (2 : ℕ)) ho
    by_cases hq3 : q = 3
    · exact Or.inr (Or.inl (hq3 ▸ hd))
    by_cases hq5 : q = 5
    · exact Or.inr (Or.inr (Or.inl (hq5 ▸ hd)))
    by_cases hq13 : q = 13
    · exact Or.inr (Or.inr (Or.inr (hq13 ▸ hd)))
    have hqP := prop_mem hq hq2 hq3 (tp (hLT hp)) hd
    have hqF : q ∈ forced := by
      by_contra h
      exact (Finset.mem_filter.mp hp).2 ⟨q, Finset.mem_sdiff.mpr ⟨hqP, h⟩, hd⟩
    have hq257 : q ≠ 257 := fun he => (hclosed p (tp (hLT hp))).1 (he ▸ hd)
    have hq547 : q ≠ 547 := fun he => (hclosed p (tp (hLT hp))).2 (he ▸ hd)
    obtain ⟨j, hj, hjd⟩ := occupied hqF hq5 hq13 hq257 hq547
    exfalso
    exact (tn (hLT hp)) (unique hq hq2 hq3 (tp (hLT hp)) (hF hj) hd hjd ▸ hj)
  -- The forced primes already consume five factors of 3.
  have hthree : (T.filter (fun p => 3 ∣ p + 1)).card ≤ 2 := by
    let B := T.filter (fun p => 3 ∣ p + 1)
    change B.card ≤ 2
    have hd : 3 ^ B.card ∣ ∏ p ∈ B, (p + 1) := by
      rw [← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => (Finset.mem_filter.mp hp).2)
    have hDT := hd.trans (Finset.prod_dvd_prod_of_subset B T _ (Finset.filter_subset _ _))
    have hDF : 3 ^ 5 ∣ ∏ p ∈ forced, (p + 1) := by rw [forced_prod_succ]; decide
    have hall := mul_dvd_mul hDT hDF
    change 3 ^ B.card * 3 ^ 5 ∣ (∏ p ∈ P \ forced, (p + 1)) * ∏ p ∈ forced, (p + 1) at hall
    rw [Finset.prod_sdiff hF, ← pow_add] at hall
    by_contra! hc
    exact hbudget ((pow_dvd_pow 3 (show 8 ≤ B.card + 5 by omega)).trans hall)
  have hone {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) :
      (L.filter (fun p => q ∣ p + 1)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp p' hp'
    obtain ⟨hpL, hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpL', hd'⟩ := Finset.mem_filter.mp hp'
    exact unique hq hq2 hq3 (tp (hLT hpL)) (tp (hLT hpL')) hd hd'
  let M (p : ℕ) := ∃ j : ℕ, p + 1 = 2 ^ j
  have hlocal : ∑ p ∈ L, weight p ≤ 1 / 64 + 2 / 104 + 1 / 104 + 1 / 104 := by
    have floor_filter (f : ℕ → Prop) [DecidablePred f] :
        ∀ p ∈ L.filter f, 103 ≤ p := fun p hp => hlo p (hLT (Finset.mem_filter.mp hp).1)
    have hm := mersenne_weight (L.filter M) (floor_filter M)
      (fun _ hp => (Finset.mem_filter.mp hp).2)
    have h3 := count_weight (L.filter (fun p => 3 ∣ p + 1))
      ((Finset.card_le_card (Finset.filter_subset_filter _ hLT)).trans hthree) (floor_filter _)
    have h5 := count_weight (L.filter (fun p => 5 ∣ p + 1))
      (hone (by decide : Nat.Prime 5) (by decide) (by decide)) (floor_filter _)
    have h13' := count_weight (L.filter (fun p => 13 ∣ p + 1))
      (hone (by decide : Nat.Prime 13) (by decide) (by decide)) (floor_filter _)
    have hsum : ∑ p ∈ L, weight p ≤
        (∑ p ∈ L.filter M, weight p) +
        (∑ p ∈ L.filter (fun p => 3 ∣ p + 1), weight p) +
        (∑ p ∈ L.filter (fun p => 5 ∣ p + 1), weight p) +
        (∑ p ∈ L.filter (fun p => 13 ∣ p + 1), weight p) := by
      simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro p hp
      have ht := htags p hp
      change M p ∨ _ at ht
      have hn : 0 ≤ weight p := by unfold weight; positivity
      split_ifs <;> first | linarith only [hn] | tauto
    norm_num at h3 h5 h13' ⊢
    linarith only [hm, h3, h5, h13', hsum]
  have child (p : ℕ) (hp : p ∈ T \ L) : ∃ q ∈ T, q ∣ p + 1 := by
    obtain ⟨hpT, hpL⟩ := Finset.mem_sdiff.mp hp
    by_contra hn
    exact hpL (Finset.mem_filter.mpr ⟨hpT, hn⟩)
  let f (p : ℕ) := if hp : p ∈ T \ L then (child p hp).choose else 0
  have hf (p : ℕ) (hp : p ∈ T \ L) : f p ∈ T ∧ f p ∣ p + 1 := by
    simpa only [f, dif_pos hp] using (child p hp).choose_spec
  have hforest := forest_weight weight f hLT (fun _ _ => by unfold weight; positivity)
    (fun p hp => (hf p hp).1) (by
      intro p hp p' hp' he
      obtain ⟨hq, hq2, hq3⟩ := hP (f p) (tp (hf p hp).1)
      exact unique hq hq2 hq3 (tp (Finset.mem_sdiff.mp hp).1) (tp (Finset.mem_sdiff.mp hp').1)
        (hf p hp).2 (he ▸ (hf p' hp').2)) (by
      intro p hp
      obtain ⟨qT, hd⟩ := hf p hp
      obtain ⟨hq, hq2, _⟩ := hP (f p) (tp qT)
      obtain ⟨hp', hp2, _⟩ := hP p (tp (Finset.mem_sdiff.mp hp).1)
      have hle := Nat.le_of_dvd (Nat.succ_pos p) (twice_dvd_shift hp' hp2 hq hq2 hd)
      have hl : (19/10) * ((f p : ℚ) + 1) ≤ (p : ℚ) + 1 := by
        have hqlo : (103 : ℚ) ≤ (f p : ℚ) := by exact_mod_cast hlo (f p) qT
        have hleq : 2 * (f p : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast hle
        linarith only [hqlo, hleq]
      unfold weight
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith)
  have hsmall : ∑ p ∈ T, weight p ≤ 1 / 8 := by linarith only [hforest, hlocal]
  -- The weighted sum bounds the product of the reciprocal balance factors.
  have hprod := prod_complement T weight (fun p _ => by
    unfold weight
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by simp)⟩)
  have hratio : (∏ p ∈ T, (1 - weight p)) = ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) + 1)) := by
    apply Finset.prod_congr rfl
    intro p _
    unfold weight
    field_simp
    ring
  rw [hratio] at hprod
  have hbal := balance_bound (show 9 ≤ a by omega) hF E
  change (∏ p ∈ T, ((p : ℚ) / ((p : ℚ) + 1))) < 7 / 8 at hbal
  linarith only [hsmall, hprod, hbal]
