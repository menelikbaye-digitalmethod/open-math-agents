import OMAStatements.S_oeis_a338615
import Mathlib

open OMA.S_oeis_a338615

theorem a338615_adm (k M : ℕ) (e : Fin k → ℕ) (hM : ∀ r : ℕ, r.Prime → r ≤ k → r ∣ M)
    (hb : ∀ r : ℕ, r.Prime → r ∣ M → ∀ j, ¬ r ∣ e j) :
    ∀ r : ℕ, r.Prime → ∃ x : ℤ, ¬ (r : ℤ) ∣ ∏ j, ((M : ℤ) * x + (e j : ℤ)) := by
  intro r hr
  have hrZ : Prime (r : ℤ) := Nat.prime_iff_prime_int.mp hr
  by_cases hrM : r ∣ M
  · refine ⟨0, ?_⟩
    intro hd
    obtain ⟨j, -, hj⟩ := (Prime.dvd_finsetProd_iff hrZ _).mp hd
    simp only [mul_zero, zero_add] at hj
    exact hb r hr hrM j (by exact_mod_cast hj)
  · have hrk : k < r := by
      by_contra hcon
      exact hrM (hM r hr (by omega))
    by_contra hall
    push Not at hall
    have hsel : ∀ x : Fin (k + 1), ∃ j : Fin k, (r : ℤ) ∣ (M : ℤ) * (x : ℕ) + (e j : ℤ) := by
      intro x
      obtain ⟨j, -, hj⟩ := (Prime.dvd_finsetProd_iff hrZ _).mp (hall ((x : ℕ) : ℤ))
      exact ⟨j, hj⟩
    choose g hg using hsel
    obtain ⟨x, y, hxy, hgxy⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
    have h1 := hg x
    have h2 := hg y
    rw [hgxy] at h1
    have h3 : (r : ℤ) ∣ (M : ℤ) * (((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)) := by
      have := dvd_sub h1 h2
      rwa [show (M : ℤ) * ((x : ℕ) : ℤ) + (e (g y) : ℤ) - ((M : ℤ) * ((y : ℕ) : ℤ) + (e (g y) : ℤ)) =
        (M : ℤ) * (((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)) by ring] at this
    rcases hrZ.dvd_or_dvd h3 with h4 | h4
    · exact hrM (by exact_mod_cast h4)
    · have hx := x.isLt
      have hy := y.isLt
      have hne : (x : ℕ) ≠ (y : ℕ) := fun h => hxy (Fin.ext h)
      have h5 := Int.eq_zero_of_abs_lt_dvd h4 (by rw [abs_lt]; constructor <;> omega)
      omega

theorem a338615_gap (a m : ℕ) (h : ∀ i, i < m → ¬ (a + i).Prime) :
    Nat.count Nat.Prime (a + m) = Nat.count Nat.Prime a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← add_assoc, Nat.count_succ, ih (fun i hi => h i (by omega)), if_neg (h m (by omega))]
    simp

theorem a338615_nxt (n p : ℕ) (hn : 1 ≤ n) (h0 : p.Prime) (h2 : (p + 2).Prime)
    (h6 : (p + 6 * n).Prime) (h8 : (p + 6 * n + 2).Prime) (g1 : ¬ (p + 1).Prime)
    (gi : ∀ i, 2 < i → i < 6 * n → ¬ (p + i).Prime) (g7 : ¬ (p + 6 * n + 1).Prime) :
    P (Nat.count Nat.Prime p) = p ∧ P (Nat.count Nat.Prime p + 1) = p + 2 ∧
      P (Nat.count Nat.Prime p + 2) = p + 6 * n ∧ P (Nat.count Nat.Prime p + 3) = p + 6 * n + 2 := by
  set k := Nat.count Nat.Prime p with hk
  have c1 : Nat.count Nat.Prime (p + 1) = k + 1 := by rw [Nat.count_succ, if_pos h0]
  have c2 : Nat.count Nat.Prime (p + 2) = k + 1 := by
    rw [show p + 2 = (p + 1) + 1 by ring, Nat.count_succ, if_neg g1, c1]
  have c3 : Nat.count Nat.Prime (p + 3) = k + 2 := by
    rw [show p + 3 = (p + 2) + 1 by ring, Nat.count_succ, if_pos h2, c2]
  have c6 : Nat.count Nat.Prime (p + 6 * n) = k + 2 := by
    rw [show p + 6 * n = (p + 3) + (6 * n - 3) by omega, a338615_gap, c3]
    intro i hi
    rw [show p + 3 + i = p + (i + 3) by ring]
    exact gi (i + 3) (by omega) (by omega)
  have c7 : Nat.count Nat.Prime (p + 6 * n + 1) = k + 3 := by
    rw [Nat.count_succ, if_pos h6, c6]
  have c8 : Nat.count Nat.Prime (p + 6 * n + 2) = k + 3 := by
    rw [show p + 6 * n + 2 = (p + 6 * n + 1) + 1 by ring, Nat.count_succ, if_neg g7, c7]
  refine ⟨Nat.nth_count h0, ?_, ?_, ?_⟩
  · rw [← c2]; exact Nat.nth_count h2
  · rw [← c6]; exact Nat.nth_count h6
  · rw [← c8]; exact Nat.nth_count h8

theorem a338615_part1 (D : Dickson) (n : ℕ) (hn : 1 ≤ n) :
    Set.Infinite {k : ℕ | P (k + 1) = P k + 2 ∧ P (k + 2) = P k + 6 * n ∧
        P (k + 3) = P k + 6 * n + 2} := by
  -- moduli: s 0 = 6, s i = nth prime (6 n + i) for 2 < i < 6 n
  let q : ℕ → ℕ := fun i => Nat.nth Nat.Prime (6 * n + i)
  have hq : ∀ i, (q i).Prime := fun i => Nat.prime_nth_prime _
  have hqge : ∀ i, 6 * n + i + 2 ≤ q i := fun i => Nat.add_two_le_nth_prime _
  have hqinj : ∀ i j, q i = q j → i = j := by
    intro i j h
    have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
    omega
  let s : ℕ → ℕ := fun i => if i = 0 then 6 else q i
  let a : ℕ → ℕ := fun i => if i = 0 then 5 else q i - i
  let t : Finset ℕ := insert 0 (Finset.Ioo 2 (6 * n))
  have hs : ∀ i ∈ t, s i ≠ 0 := by
    intro i _
    by_cases h : i = 0
    · simp [s, h]
    · simp only [s, if_neg h]; exact (hq i).ne_zero
  have hcop6 : ∀ i, Nat.Coprime 6 (q i) := by
    intro i
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd (hq i)]
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    have := hqge i
    omega
  have pp : Set.Pairwise t (Function.onFun Nat.Coprime s) := by
    intro i hi j hj hij
    simp only [Function.onFun]
    by_cases h1 : i = 0
    · have h2 : j ≠ 0 := by omega
      simp only [s, if_pos h1, if_neg h2]; exact hcop6 j
    · by_cases h2 : j = 0
      · simp only [s, if_pos h2, if_neg h1]; exact (hcop6 i).symm
      · simp only [s, if_neg h1, if_neg h2]
        exact (Nat.coprime_primes (hq i) (hq j)).mpr (fun h => hij (hqinj i j h))
  obtain ⟨b0, hb0⟩ := Nat.chineseRemainderOfFinset a s t hs pp
  set M := ∏ i ∈ t, s i with hMdef
  have hsM : ∀ i ∈ t, s i ∣ M := fun i hi => Finset.dvd_prod_of_mem s hi
  have h6M : 6 ∣ M := by simpa [s] using hsM 0 (by simp [t])
  have hqM : ∀ i, 2 < i → i < 6 * n → q i ∣ M := by
    intro i h1 h2
    have hi : i ∈ t := by simp [t]; omega
    have := hsM i hi
    simpa [s, show i ≠ 0 by omega] using this
  have hMpos : 0 < M := Finset.prod_pos (fun i hi => Nat.pos_of_ne_zero (hs i hi))
  set b := b0 + M with hbdef
  have hb6 : b % 6 = 5 := by
    have h := hb0 0 (by simp [t])
    simp only [a, s, if_pos rfl] at h
    have : (b0 + M) % 6 = b0 % 6 := by
      obtain ⟨c, hc⟩ := h6M; rw [hc]; simp [Nat.add_mul_mod_self_left]
    rw [hbdef, this]; exact h
  have hbq : ∀ i, 2 < i → i < 6 * n → q i ∣ b + i := by
    intro i h1 h2
    have hi : i ∈ t := by simp [t]; omega
    have h := hb0 i hi
    simp only [a, s, if_neg (show i ≠ 0 by omega)] at h
    have hqi := hqge i
    have h' : b0 + i ≡ q i - i + i [MOD q i] := Nat.ModEq.add_right i h
    rw [Nat.sub_add_cancel (by omega)] at h'
    have : q i ∣ b0 + i := (Nat.modEq_zero_iff_dvd).mp (h'.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
    rw [hbdef, show b0 + M + i = (b0 + i) + M by ring]
    exact dvd_add this (hqM i h1 h2)
  have hbM : M ≤ b := by omega
  -- forms
  let d : Fin 4 → ℕ := ![0, 2, 6 * n, 6 * n + 2]
  have hprimeM : ∀ r : ℕ, r.Prime → r ∣ M → r = 2 ∨ r = 3 ∨ ∃ i, 2 < i ∧ i < 6 * n ∧ r = q i := by
    intro r hr hrM
    obtain ⟨i, hi, hri⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hrM
    by_cases h0 : i = 0
    · simp only [s, if_pos h0] at hri
      have : r ∣ 2 * 3 := hri
      rcases (Nat.Prime.dvd_mul hr).mp this with h | h
      · left; exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h
      · right; left; exact (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h
    · simp only [s, if_neg h0] at hri
      have hi' : i ∈ Finset.Ioo 2 (6 * n) := by
        simp [t] at hi; simp; omega
      simp at hi'
      right; right
      exact ⟨i, hi'.1, hi'.2, (Nat.prime_dvd_prime_iff_eq hr (hq i)).mp hri⟩
  have hadm := a338615_adm 4 M (fun j => b + d j) (by
      intro r hr hr4
      have : r = 2 ∨ r = 3 := by
        have := hr.two_le
        interval_cases r <;> simp_all <;> norm_num at hr
      rcases this with h | h <;> subst h
      · exact dvd_trans (by norm_num) h6M
      · exact dvd_trans (by norm_num) h6M) (by
      intro r hr hrM j hj
      rcases hprimeM r hr hrM with h | h | ⟨i, hi1, hi2, rfl⟩
      · subst h
        have : (b + d j) % 2 = 1 := by fin_cases j <;> simp [d] <;> omega
        omega
      · subst h
        have : (b + d j) % 3 ≠ 0 := by fin_cases j <;> simp [d] <;> omega
        omega
      · have h1 := hbq i hi1 hi2
        have hqi := hqge i
        -- q i divides both b + i and b + d j, so it divides their difference
        fin_cases j <;> simp [d] at hj
        · rw [show b + i = b + i by rfl] at h1
          have : q i ∣ i := (Nat.dvd_add_right hj).mp h1
          have := Nat.le_of_dvd (by omega) this; omega
        · rw [show b + i = (b + 2) + (i - 2) by omega] at h1
          have : q i ∣ i - 2 := (Nat.dvd_add_right hj).mp h1
          have := Nat.le_of_dvd (by omega) this; omega
        · rw [show b + 6 * n = (b + i) + (6 * n - i) by omega] at hj
          have : q i ∣ 6 * n - i := (Nat.dvd_add_right h1).mp hj
          have := Nat.le_of_dvd (by omega) this; omega
        · rw [show b + (6 * n + 2) = (b + i) + (6 * n + 2 - i) by omega] at hj
          have : q i ∣ 6 * n + 2 - i := (Nat.dvd_add_right h1).mp hj
          have := Nat.le_of_dvd (by omega) this; omega)
  have hD := D 4 (fun _ => (M : ℤ)) (fun j => ((b + d j : ℕ) : ℤ))
    (fun _ => by exact_mod_cast hMpos) (by simpa using hadm)
  have hval : ∀ (x : ℕ) (j : Fin 4), ((M : ℤ) * (x : ℤ) + ((b + d j : ℕ) : ℤ)).natAbs = M * x + b + d j := by
    intro x j
    have : ((M : ℤ) * (x : ℤ) + ((b + d j : ℕ) : ℤ)) = ((M * x + b + d j : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_natCast]
  let g : ℕ → ℕ := fun x => Nat.count Nat.Prime (M * x + b)
  refine Set.Infinite.mono ?_ (hD.image (f := g) ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have hp : ∀ j : Fin 4, (M * x + b + d j).Prime := fun j => by rw [← hval]; exact (hx j).2
    have p0 : (M * x + b).Prime := hp 0
    have p2 : (M * x + b + 2).Prime := hp 1
    have p6 : (M * x + b + 6 * n).Prime := hp 2
    have p8 : (M * x + b + 6 * n + 2).Prime := by rw [add_assoc]; exact hp 3
    have h6x : 6 ∣ M * x := dvd_mul_of_dvd_left h6M x
    have hpodd : (M * x + b) % 2 = 1 := by omega
    obtain ⟨e0, e1, e2, e3⟩ := a338615_nxt n (M * x + b) hn p0 p2 p6 p8
      (by
        intro h
        rcases h.eq_one_or_self_of_dvd 2 (by omega) with h' | h' <;> omega)
      (by
        intro i hi1 hi2 h
        have hd : q i ∣ M * x + b + i := by
          rw [show M * x + b + i = (b + i) + M * x by ring]
          exact dvd_add (hbq i hi1 hi2) (dvd_mul_of_dvd_left (hqM i hi1 hi2) x)
        have hle : q i ≤ M := Nat.le_of_dvd hMpos (hqM i hi1 hi2)
        rcases h.eq_one_or_self_of_dvd (q i) hd with h' | h'
        · have := (hq i).two_le; omega
        · omega)
      (by
        intro h
        rcases h.eq_one_or_self_of_dvd 2 (by omega) with h' | h' <;> omega)
    simp only [Set.mem_ofPred_eq, g]
    rw [e0, e1, e2, e3]
    exact ⟨rfl, rfl, rfl⟩
  · intro x hx y hy hxy
    have px : (M * x + b).Prime := by have := (hx 0).2; rw [hval] at this; exact this
    have py : (M * y + b).Prime := by have := (hy 0).2; rw [hval] at this; exact this
    have e : M * x + b = M * y + b := by
      rw [← Nat.nth_count px, ← Nat.nth_count py]
      exact congrArg (Nat.nth Nat.Prime) hxy
    exact Nat.eq_of_mul_eq_mul_left hMpos (by omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a338615.main := by
  intro D n hn
  have h1 := a338615_part1 D n hn
  refine ⟨h1, ?_⟩
  obtain ⟨k, hk, hgt⟩ := h1.exists_gt (12 * n)
  obtain ⟨e1, e2, e3⟩ := hk
  have hP : k + 2 ≤ P k := Nat.add_two_le_nth_prime k
  refine ⟨k, ?_, ?_⟩
  · rw [e1, e2, show (P k + 2) * (P k + 6 * n) = P k * (P k + 6 * n + 2) + 12 * n by ring,
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · rw [e1, e2, e3, show (P k + 2) * (P k + 6 * n) = (P k + 6 * n + 2) * P k + 12 * n by ring,
      Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
