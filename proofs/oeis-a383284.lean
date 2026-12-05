import OMAStatements.S_oeis_a383284
import Mathlib

open OMA.S_oeis_a383284

private lemma len : ∀ n, (ekgTab n).length = n
  | 0 => rfl | 1 => rfl | 2 => rfl | n + 3 => by simp [ekgTab, len (n + 2)]

private lemma ekg_step (n : ℕ) (h : 2 ≤ (ekgTab (n + 2)).getD (n + 1) 0) :
    ∃ x, ekgTab (n + 3) = ekgTab (n + 2) ++ [x] ∧ 2 ≤ x ∧
      1 < Nat.gcd x ((ekgTab (n + 2)).getD (n + 1) 0) ∧
      ∀ d, 1 ≤ d → d ∉ ekgTab (n + 2) → 1 < Nat.gcd d ((ekgTab (n + 2)).getD (n + 1) 0) → x ≤ d := by
  set t := (ekgTab (n + 2)).getD (n + 1) 0
  have ht : 2 ≤ t := h
  have hne : {m : ℕ | 1 ≤ m ∧ m ∉ ekgTab (n + 2) ∧ 1 < Nat.gcd m t}.Nonempty :=
    ⟨t * ((ekgTab (n + 2)).sum + 1), Nat.mul_pos (by omega) (by omega),
      fun hm => by have := Nat.le_trans (Nat.mul_le_mul ht (Nat.le_refl ((ekgTab (n + 2)).sum + 1))) (List.le_sum_of_mem hm); omega,
      by rw [Nat.gcd_eq_right (dvd_mul_right _ _)]; omega⟩
  obtain ⟨h1, -, h3⟩ := Nat.sInf_mem hne
  refine ⟨_, rfl, Nat.lt_of_le_of_ne h1 fun e => ?_, h3, fun d a b c => Nat.sInf_le ⟨a, b, c⟩⟩
  rw [← e, Nat.gcd_one_left] at h3; omega

private lemma last : ∀ n, 2 ≤ (ekgTab (n + 2)).getD (n + 1) 0
  | 0 => le_rfl
  | n + 1 => by
    obtain ⟨x, hx, h2, -⟩ := ekg_step n (last n)
    show 2 ≤ (ekgTab (n + 3)).getD (n + 2) 0
    rw [hx, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_eq (len _))]
    simpa [len] using h2

private lemma app : ∀ n, ∃ x, 0 < x ∧ ekgTab (n + 1) = ekgTab n ++ [x]
  | 0 => ⟨1, by omega, rfl⟩ | 1 => ⟨2, by omega, rfl⟩
  | n + 2 => by obtain ⟨x, hx, h2, -⟩ := ekg_step n (last n); exact ⟨x, by omega, hx⟩

private lemma dv (l : List ℕ) (k : ℕ) : l.foldr Nat.lcm 1 ∣ k ↔ ∀ y ∈ l, y ∣ k := by
  induction l <;> simp [Nat.lcm_dvd_iff, *]

private lemma mem (n y : ℕ) (h : y ∈ ekgTab n) : y ∣ lcmUpTo n := (dv _ _).1 dvd_rfl y h

private lemma lsucc (n x : ℕ) (h : ekgTab (n + 1) = ekgTab n ++ [x]) :
    lcmUpTo (n + 1) = Nat.lcm (lcmUpTo n) x := by
  have fa : ∀ l : List ℕ, (l ++ [x]).foldr Nat.lcm 1 = Nat.lcm (l.foldr Nat.lcm 1) x := fun l => by
    induction l with | nil => simp | cons b t ih => simp only [List.cons_append, List.foldr_cons, ih, Nat.lcm_assoc]
  simp only [lcmUpTo, h, fa]

private lemma lpos : ∀ n, 0 < lcmUpTo n
  | 0 => by simp [lcmUpTo, ekgTab]
  | n + 1 => by obtain ⟨x, hx, h⟩ := app n; rw [lsucc n x h]; exact Nat.lcm_pos (lpos n) hx

private lemma val (n x : ℕ) (h : ekgTab (n + 1) = ekgTab n ++ [x]) :
    f (n + 1) = x / Nat.gcd (lcmUpTo n) x := by
  unfold f; rw [Nat.add_sub_cancel, lsucc n x h]; unfold Nat.lcm
  rw [Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _), Nat.mul_div_cancel_left _ (lpos n)]

private lemma f1 : f 1 = 1 := by simp [val 0 1 rfl]

private lemma f2 : f 2 = 2 := by rw [val 1 2 rfl]; simp [lcmUpTo, ekgTab]

private lemma full (n : ℕ) : ∃ x t r, ekgTab (n + 3) = ekgTab (n + 2) ++ [x] ∧ 2 ≤ x ∧
    r.Prime ∧ r ∣ x ∧ r ∣ t ∧ t ∣ lcmUpTo (n + 2) ∧
    ∀ d, 1 ≤ d → d ∉ ekgTab (n + 2) → r ∣ d → x ≤ d := by
  have ht := last n
  obtain ⟨x, hx, h2, h3, hmin⟩ := ekg_step n ht
  obtain ⟨r, hr, hrg⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt h3)
  have hlt : n + 1 < (ekgTab (n + 2)).length := by rw [len]; omega
  refine ⟨x, _, r, hx, h2, hr, hrg.trans (Nat.gcd_dvd_left _ _), hrg.trans (Nat.gcd_dvd_right _ _),
    mem _ _ ?_, fun d a b c => hmin d a b (lt_of_lt_of_le hr.one_lt (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_right _ (by omega)) (Nat.dvd_gcd c (hrg.trans (Nat.gcd_dvd_right _ _)))))⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem _

private lemma pr : ∀ n, 1 ≤ n → f n ≠ 1 → (f n).Prime
  | 0, h, _ => by omega
  | 1, _, h => (h f1).elim
  | 2, _, _ => f2.symm ▸ Nat.prime_two
  | n + 3, _, h1 => by
    by_contra h2
    obtain ⟨x, t, r, hx, h2x, hr, hrx, -, -, hmin⟩ := full n
    rw [val (n + 2) x hx] at h1 h2
    have hG : x / Nat.gcd (lcmUpTo (n + 2)) x * Nat.gcd (lcmUpTo (n + 2)) x = x :=
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    generalize x / Nat.gcd (lcmUpTo (n + 2)) x = g at h1 h2 hG
    have hgx : g ∣ x := ⟨_, hG.symm⟩
    obtain ⟨p, hp, hpg, d, hd, hrd⟩ : ∃ p, p.Prime ∧ p ∣ g ∧ ∃ d, x = p * d ∧ r ∣ d := by
      by_cases h : ∃ p, p.Prime ∧ p ∣ g ∧ p ≠ r
      · obtain ⟨p, hp, hpg, hne⟩ := h
        obtain ⟨d, hd⟩ := hpg.trans hgx
        exact ⟨p, hp, hpg, d, hd, (mul_dvd_mul_iff_left hp.ne_zero).1
          (hd ▸ ((Nat.coprime_primes hp hr).2 hne).mul_dvd_of_dvd_of_dvd (hpg.trans hgx) hrx)⟩
      · push Not at h
        obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd h1
        have hk1 : k ≠ 1 := fun e => h2 (by rw [hk, e, mul_one]; exact hp)
        obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk1
        have hpg : p ∣ g := ⟨k, hk⟩
        have e1 := h p hp hpg
        have e2 := h q hq (hk ▸ dvd_mul_of_dvd_right hqk p)
        rw [e2, ← e1] at hqk
        obtain ⟨d, hd⟩ := hpg.trans hgx
        have hprg : p * r ∣ g := by rw [← e1, hk]; exact mul_dvd_mul_left p hqk
        exact ⟨p, hp, hpg, d, hd, (mul_dvd_mul_iff_left hp.ne_zero).1 (hd ▸ (hprg.trans hgx))⟩
    have hd0 : d ≠ 0 := by rintro rfl; omega
    have hdu : d ∉ ekgTab (n + 2) := fun hm => by
      have h3 : g * d ∣ p * d := by
        rw [← hd]
        exact (mul_dvd_mul_left g (Nat.dvd_gcd (mem _ _ hm) ⟨p, mul_comm p d ▸ hd⟩)).trans (dvd_of_eq hG)
      rcases (Nat.dvd_prime hp).1 ((mul_dvd_mul_iff_right hd0).1 h3) with h | h
      · exact h1 h
      · exact h2 (h.symm ▸ hp)
    have hxd : x ≤ d := hmin d (Nat.pos_of_ne_zero hd0) hdu hrd
    have hp2 := hp.two_le; have hdpos := Nat.pos_of_ne_zero hd0; rw [hd] at hxd; nlinarith

private lemma occ {p : ℕ} (hp : p.Prime) : ∀ m, p ∣ lcmUpTo m → ∃ j, 1 ≤ j ∧ j ≤ m ∧ f j = p
  | 0, h => (hp.not_dvd_one (by simpa [lcmUpTo, ekgTab] using h)).elim
  | m + 1, h => by
    obtain ⟨x, -, hx⟩ := app m
    have e : lcmUpTo (m + 1) = lcmUpTo m * f (m + 1) := by
      unfold f; rw [Nat.add_sub_cancel, Nat.mul_div_cancel' ((lsucc m x hx).symm ▸ Nat.dvd_lcm_left _ _)]
    rcases (Nat.Prime.dvd_mul hp).1 (e ▸ h) with h | h
    · obtain ⟨j, a, b, c⟩ := occ hp m h; exact ⟨j, a, by omega, c⟩
    · exact ⟨m + 1, by omega, le_rfl,
        ((Nat.prime_dvd_prime_iff_eq hp (pr _ (by omega) fun c => hp.not_dvd_one (c ▸ h))).1 h).symm⟩

private lemma ordr {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    ∀ i, 1 ≤ i → f i = q → (∀ k, 1 ≤ k → k < i → f k ≠ q) → ∃ j, 1 ≤ j ∧ j < i ∧ f j = p
  | 0, h, _, _ => by omega
  | 1, _, hf, _ => absurd (f1 ▸ hf).symm hq.ne_one
  | 2, _, hf, _ => by rw [f2] at hf; have := hp.two_le; omega
  | n + 3, _, hf, hfirst => by
    obtain ⟨x, t, r, hx, h2x, hr, hrx, hrt, htL, hmin⟩ := full n
    have hqL : ¬ q ∣ lcmUpTo (n + 2) := fun h => by
      obtain ⟨j, a, b, c⟩ := occ hq _ h; exact hfirst j a (by omega) c
    have hqx : q ∣ x := by
      rw [← hf, val (n + 2) x hx]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
    have hne : q ≠ r := fun h => hqL (h ▸ hrt.trans htL)
    by_contra hpL
    have hpL' : ¬ p ∣ lcmUpTo (n + 2) := fun h => by
      obtain ⟨j, a, b, c⟩ := occ hp _ h; exact hpL ⟨j, a, by omega, c⟩
    have h1 := hmin (p * r) (Nat.mul_pos hp.pos hr.pos)
      (fun h => hpL' ((dvd_mul_right p r).trans (mem _ _ h))) (dvd_mul_left r p)
    have h2 := Nat.le_of_dvd (by omega : 0 < x)
      (((Nat.coprime_primes hq hr).2 hne).mul_dvd_of_dvd_of_dvd hqx hrx)
    have hrpos := hr.pos; nlinarith

private lemma first_occ {m : ℕ} (hm : 1 ≤ m) :
    ∃ i, 1 ≤ i ∧ i ≤ m ∧ f i = f m ∧ ∀ k, 1 ≤ k → k < i → f k ≠ f m := by
  classical
  have ex : ∃ i, 1 ≤ i ∧ f i = f m := ⟨m, hm, rfl⟩
  exact ⟨Nat.find ex, (Nat.find_spec ex).1, Nat.find_le ⟨hm, rfl⟩,
    (Nat.find_spec ex).2, fun k hk1 hk2 e => Nat.find_min ex hk2 ⟨hk1, e⟩⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a383284.main := by
  intro n hn
  obtain ⟨i, hi, hin, hfi, hmin⟩ := first_occ hn
  suffices h : ∀ S : Finset ℕ, (∀ m, m ∈ S ↔ (1 ≤ m ∧ m ≤ n) ∧
      (∀ j, 1 ≤ j → j < m → f j ≠ f m) ∧ (∀ k, 1 ≤ k → k < m → f k ≠ f n)) →
      S.card = 1 + Nat.primeCounting (f n) by
    unfold a; exact h _ fun m => by simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, and_imp]
  intro S hS
  have inj : Set.InjOn f S := fun x hx y hy e => by
    rcases lt_trichotomy x y with h | rfl | h
    · exact absurd e (((hS y).1 hy).2.1 x ((hS x).1 hx).1.1 h)
    · rfl
    · exact absurd e.symm (((hS x).1 hx).2.1 y ((hS y).1 hy).1.1 h)
  have key : ∀ {k}, 1 ≤ k → k ≤ i → ∃ j ∈ S, f j = f k := fun hk hki => by
    obtain ⟨j, hj1, hjk, hfj, hjmin⟩ := first_occ hk
    exact ⟨j, (hS j).2 ⟨⟨hj1, by omega⟩, fun l hl1 hlj e => hjmin l hl1 hlj (e.trans hfj),
      fun l hl1 hlj => hmin l hl1 (by omega)⟩, hfj⟩
  have img : S.image f = insert 1 ((Finset.range (f n + 1)).filter Nat.Prime) := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨m, hm, rfl⟩
      obtain ⟨⟨hm1, -⟩, hfirst, hbef⟩ := (hS m).1 hm
      by_cases h1 : f m = 1
      · exact Or.inl h1
      have hmi : m ≤ i := not_lt.1 fun h => hbef i hi h hfi
      refine Or.inr ⟨Nat.lt_succ_of_le (not_lt.1 fun hlt => ?_), pr m hm1 h1⟩
      have hfn1 : f n ≠ 1 := fun e => h1 (by
        have hi1 : i ≤ 1 := not_lt.1 fun h => hmin 1 le_rfl h (f1.trans e.symm)
        have hmeq : m = 1 := by omega
        rw [hmeq, f1])
      obtain ⟨k, hk1, hkm, hfk⟩ := ordr (pr n hn hfn1) (pr m hm1 h1) hlt m hm1 rfl hfirst
      exact hmin k hk1 (by omega) hfk
    · rintro (rfl | ⟨hv, hp⟩)
      · exact f1 ▸ key le_rfl hi
      · have hfn1 : f n ≠ 1 := by have := hp.two_le; omega
        rcases (Nat.le_of_lt_succ hv).lt_or_eq with hlt | rfl
        · obtain ⟨k, hk1, hki, hfk⟩ := ordr hp (pr n hn hfn1) hlt i hi hfi hmin
          exact hfk ▸ key hk1 (by omega)
        · exact hfi ▸ key hi le_rfl
  rw [← Finset.card_image_of_injOn inj, img, Finset.card_insert_eq_ite,
    if_neg (by simp [Nat.not_prime_one]),
    Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, Nat.add_comm 1]
