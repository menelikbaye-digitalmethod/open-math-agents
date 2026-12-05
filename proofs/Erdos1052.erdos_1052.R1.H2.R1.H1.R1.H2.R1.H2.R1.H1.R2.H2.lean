import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2
-- uses note #240300
-- uses note #240338
-- uses note #240353
-- uses note #240375
-- uses note #240392
-- uses note #240410
-- uses note #240431
-- uses note #240453
-- uses note #240473
-- uses note #240490
namespace OMA.FS
abbrev B_step := @OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_step
abbrev S_mem := @OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.S_mem
abbrev exists_child := @OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_child
abbrev facts := @OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
abbrev one_add_le_B := @OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_le_B
abbrev path_bound := @OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.path_bound
abbrev tail_bound := @OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.tail_bound
abbrev two_mul_le := @OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
abbrev two_pow_of_no_odd_prime := @OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_of_no_odd_prime
theorem hK5 (e : ℕ) : ∀ c : ℕ, c.Prime → c ∣ 5 ^ e → c ∈ ({5} : Finset ℕ) :=
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (z := 5) (e := e) (by decide)
end OMA.FS
section BasePart
namespace OMA.NU
def num (a : ℕ) (P : Finset ℕ) : ℕ :=
  (2 ^ a + 1) * 626 * ∏ p ∈ P, (p + 1)
def wt (P : Finset ℕ) : ℚ := ∏ p ∈ P, (1 + 1 / (p : ℚ))
structure Cfg (a : ℕ) (P : Finset ℕ) : Prop where
  lower : 2 ≤ a
  mod_four : a % 4 = 2
  primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  five_not_mem : 5 ∉ P
  balance : num a P = 2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p
theorem num_ne0 (a : ℕ) (P : Finset ℕ) : num a P ≠ 0 := by
  unfold num
  exact mul_ne_zero (mul_ne_zero (Nat.succ_ne_zero _) (by decide))
    (Finset.prod_ne_zero_iff.mpr fun p _ => by omega)
theorem prod_fac {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (c : ℕ) :
    (∏ p ∈ P, p).factorization c = if c ∈ P then 1 else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => (hP p hp).ne_zero)]
  calc
    ∑ p ∈ P, p.factorization c = ∑ p ∈ P, if p = c then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(hP p hp).factorization]
      simp only [Finsupp.single_apply]
    _ = if c ∈ P then 1 else 0 := by simp
theorem Cfg.two_out {a : ℕ} {P : Finset ℕ} (h : Cfg a P) : 2 ∉ P := by
  intro hp
  exact (h.primes 2 hp).2 rfl
theorem Cfg.num_fac {a : ℕ} {P : Finset ℕ}
    (h : Cfg a P) (c : ℕ) :
    (num a P).factorization c =
      (a + 1) * (2 : ℕ).factorization c + 4 * (5 : ℕ).factorization c +
        if c ∈ P then 1 else 0 := by
  rw [h.balance,
    Nat.factorization_mul (mul_ne_zero (by positivity) (by positivity))
      (Finset.prod_ne_zero_iff.mpr fun p hp => (h.primes p hp).1.ne_zero),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_pow, Nat.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [prod_fac (fun p hp => (h.primes p hp).1)]
theorem Cfg.fac5 {a : ℕ} {P : Finset ℕ}
    (h : Cfg a P) : (num a P).factorization 5 = 4 := by
  rw [h.num_fac]
  norm_num [Nat.prime_two.factorization, (show Nat.Prime 5 by decide).factorization,
    h.five_not_mem]
theorem Cfg.facOrd {a : ℕ} {P : Finset ℕ}
    (h : Cfg a P) {c : ℕ} (hc2 : c ≠ 2) (hc5 : c ≠ 5) :
    (num a P).factorization c = if c ∈ P then 1 else 0 := by
  rw [h.num_fac]
  simp [Nat.prime_two.factorization, (show Nat.Prime 5 by decide).factorization,
    Ne.symm hc2, Ne.symm hc5]
theorem Cfg.mem_dvd {a : ℕ} {P : Finset ℕ}
    (h : Cfg a P) {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hc5 : c ≠ 5)
    (hd : c ∣ num a P) : c ∈ P := by
  exact OMA.FS.S_mem h.primes (OMA.FS.hK5 4)
    h.balance hc hc2 (by simpa using hc5) hd
theorem Cfg.mem_seed {a : ℕ} {P : Finset ℕ}
    (h : Cfg a P) {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hc5 : c ≠ 5)
    (hd : c ∣ 2 ^ a + 1) : c ∈ P :=
  h.mem_dvd hc hc2 hc5 ((hd.mul_right 626).mul_right _)
theorem Cfg.mem_ker {a : ℕ} {P : Finset ℕ}
    (h : Cfg a P) {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hc5 : c ≠ 5)
    (hd : c ∣ 626) : c ∈ P :=
  h.mem_dvd hc hc2 hc5 ((hd.mul_left (2 ^ a + 1)).mul_right _)
theorem Cfg.mem_succ {a : ℕ} {P : Finset ℕ}
    (h : Cfg a P) {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hc5 : c ≠ 5)
    (hp : p ∈ P) (hd : c ∣ p + 1) : c ∈ P :=
  h.mem_dvd hc hc2 hc5
    ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
theorem Cfg.source {a : ℕ} {P : Finset ℕ}
    (h : Cfg a P) {c : ℕ} (hcP : c ∈ P) :
    c ∣ 2 ^ a + 1 ∨ c ∣ 626 ∨ ∃ p ∈ P, c ∣ p + 1 ∧ c < p := by
  have hc := (h.primes c hcP).1
  have hd : c ∣ num a P := by
    rw [h.balance]
    exact (Finset.dvd_prod_of_mem (fun p => p) hcP).mul_left _
  unfold num at hd
  rcases hc.dvd_mul.mp hd with hd | hd
  · rcases hc.dvd_mul.mp hd with hd | hd
    · exact Or.inl hd
    · exact Or.inr (Or.inl hd)
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
    have hh := OMA.FS.two_mul_le hc (h.primes c hcP).2
      (h.primes p hp).1 (h.primes p hp).2 hcp
    exact Or.inr (Or.inr ⟨p, hp, hcp, by have := hc.two_le; omega⟩)
theorem odd_quot {a b : ℕ} (ha : a % 4 = 2) (hb : b % 4 = 2)
    (hab : a ∣ b) : ∃ k, Odd k ∧ b = a * k := by
  obtain ⟨k, rfl⟩ := hab
  refine ⟨k, ?_, rfl⟩
  rw [Nat.odd_iff]
  rw [Nat.mul_mod, ha] at hb
  omega
theorem seed_dvd {a b : ℕ} (ha : a % 4 = 2) (hb : b % 4 = 2)
    (hab : a ∣ b) : 2 ^ a + 1 ∣ 2 ^ b + 1 := by
  obtain ⟨k, hk, rfl⟩ := odd_quot ha hb hab
  simpa only [one_pow, ← pow_mul] using hk.nat_add_dvd_pow_add_pow (2 ^ a) 1
theorem mul3_le {a b : ℕ} (_ha : 2 ≤ a) (ham : a % 4 = 2)
    (hbm : b % 4 = 2) (hab : a ∣ b) (hlt : a < b) : 3 * a ≤ b := by
  obtain ⟨k, hk, rfl⟩ := odd_quot ham hbm hab
  have hk1 : 1 < k := by nlinarith
  rw [Nat.odd_iff] at hk
  have hk3 : 3 ≤ k := by omega
  nlinarith
theorem Cfg.sup_seed {a b : ℕ} {P R : Finset ℕ}
    (h : Cfg a P) (g : Cfg b R) (hseed : 2 ^ a + 1 ∣ 2 ^ b + 1) : P ⊆ R := by
  classical
  by_contra hn
  obtain ⟨p, hp, hpr⟩ := Finset.not_subset.mp hn
  let D := P \ R
  have hD : D.Nonempty := ⟨p, Finset.mem_sdiff.mpr ⟨hp, hpr⟩⟩
  let c := D.max' hD
  have hcD : c ∈ D := Finset.max'_mem D hD
  obtain ⟨hcP, hcR⟩ := Finset.mem_sdiff.mp hcD
  have hc := (h.primes c hcP).1
  have hc2 := (h.primes c hcP).2
  have hc5 : c ≠ 5 := by intro he; exact h.five_not_mem (he ▸ hcP)
  apply hcR
  rcases h.source hcP with hs | hk | ⟨q, hq, hcq, hcqlt⟩
  · exact g.mem_seed hc hc2 hc5 (hs.trans hseed)
  · exact g.mem_ker hc hc2 hc5 hk
  · have hqR : q ∈ R := by
      by_contra hqR
      have hqD : q ∈ D := Finset.mem_sdiff.mpr ⟨hq, hqR⟩
      have := Finset.le_max' D q hqD
      omega
    exact g.mem_succ hc hc2 hc5 hqR hcq
theorem Cfg.sup_mono {a b : ℕ} {P R : Finset ℕ}
    (h : Cfg a P) (g : Cfg b R) (hab : a ∣ b) : P ⊆ R :=
  h.sup_seed g (seed_dvd h.mod_four g.mod_four hab)
theorem num_dvd {a b : ℕ} {P R : Finset ℕ}
    (hseed : 2 ^ a + 1 ∣ 2 ^ b + 1) (hPR : P ⊆ R) :
    num a P ∣ num b R :=
  Nat.mul_dvd_mul (Nat.mul_dvd_mul hseed (dvd_refl 626))
    (Finset.prod_dvd_prod_of_subset P R (fun p => p + 1) hPR)
theorem num_new_dvd {a b : ℕ} {P R : Finset ℕ} {p : ℕ}
    (hseed : 2 ^ a + 1 ∣ 2 ^ b + 1) (hPR : P ⊆ R)
    (hpR : p ∈ R) (hpP : p ∉ P) :
    num a P * (p + 1) ∣ num b R := by
  have hsub : insert p P ⊆ R := Finset.insert_subset hpR hPR
  have hd := num_dvd hseed hsub
  simpa only [num, Finset.prod_insert hpP, ← mul_assoc,
    mul_comm (p + 1), mul_left_comm (p + 1)] using hd
theorem Cfg.no_old_succ {a b : ℕ} {P R : Finset ℕ}
    (h : Cfg a P) (g : Cfg b R) (hab : a ∣ b) {p c : ℕ}
    (hpR : p ∈ R) (hpP : p ∉ P) (hc : c ∈ P ∨ c = 5) : ¬ c ∣ p + 1 := by
  have hcprime : c.Prime := by rcases hc with hc | rfl; exact (h.primes c hc).1; decide
  have heq : (num a P).factorization c = (num b R).factorization c := by
    rcases hc with hc | rfl
    · have hc2 := (h.primes c hc).2
      have hc5 : c ≠ 5 := by rintro rfl; exact h.five_not_mem hc
      rw [h.facOrd hc2 hc5, g.facOrd hc2 hc5,
        if_pos hc, if_pos (h.sup_mono g hab hc)]
    · rw [h.fac5, g.fac5]
  intro hd
  have hdiv := num_new_dvd (seed_dvd h.mod_four g.mod_four hab)
    (h.sup_mono g hab) hpR hpP
  have hfac := (Nat.factorization_le_iff_dvd
    (mul_ne_zero (num_ne0 a P) (by omega)) (num_ne0 b R)).mpr hdiv c
  rw [Nat.factorization_mul (num_ne0 a P) (by omega), Finsupp.add_apply, heq] at hfac
  have hpos := hcprime.factorization_pos_of_dvd (by omega : p + 1 ≠ 0) hd
  omega
theorem Cfg.diff_closed {a b : ℕ} {P R : Finset ℕ}
    (h : Cfg a P) (g : Cfg b R) (hab : a ∣ b) :
    ∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ R \ P, c ∣ p + 1 → c ∈ R \ P := by
  intro c hc hc2 p hp hd
  obtain ⟨hpR, hpP⟩ := Finset.mem_sdiff.mp hp
  have hc5 : c ≠ 5 := by rintro rfl; exact h.no_old_succ g hab hpR hpP (Or.inr rfl) hd
  have hcR := g.mem_succ hc hc2 hc5 hpR hd
  have hcP : c ∉ P := fun hcP => h.no_old_succ g hab hpR hpP (Or.inl hcP) hd
  exact Finset.mem_sdiff.mpr ⟨hcR, hcP⟩
end OMA.NU
end BasePart
section ClosurePart
namespace OMA.FGC
inductive Gen (A : ℕ → Prop) (E : ℕ → ℕ → Prop) : ℕ → Prop
  | root {c : ℕ} : A c → Gen A E c
  | step {p c : ℕ} : Gen A E p → E p c → Gen A E c
theorem gen_mem {R : Finset ℕ} {A : ℕ → Prop}
    {E : ℕ → ℕ → Prop}
    (hA : ∀ c, A c → c ∈ R)
    (hE : ∀ p c, p ∈ R → E p c → c ∈ R)
    {c : ℕ} (hc : Gen A E c) : c ∈ R := by
  induction hc with
  | root h => exact hA _ h
  | step _ hpc ih => exact hE _ _ ih hpc
theorem exists_closure
    (R : Finset ℕ) (A : ℕ → Prop) (E : ℕ → ℕ → Prop)
    (hA : ∀ c, A c → c ∈ R)
    (hE : ∀ p c, p ∈ R → E p c → c ∈ R) :
    ∃ D : Finset ℕ, D ⊆ R ∧
      (∀ c, A c → c ∈ D) ∧
      (∀ p c, p ∈ D → E p c → c ∈ D) ∧
      (∀ c, c ∈ D → A c ∨ ∃ p ∈ D, E p c) := by
  classical
  let D : Finset ℕ := R.filter (Gen A E)
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro c hc
    exact (Finset.mem_filter.mp hc).1
  · intro c hc
    exact Finset.mem_filter.mpr ⟨hA c hc, Gen.root hc⟩
  · intro p c hp hpc
    exact Finset.mem_filter.mpr
      ⟨hE p c (Finset.mem_filter.mp hp).1 hpc,
        Gen.step (Finset.mem_filter.mp hp).2 hpc⟩
  · intro c hc
    have hcG : Gen A E c := (Finset.mem_filter.mp hc).2
    cases hcG with
    | root h => exact Or.inl h
    | step hp hpc =>
        exact Or.inr
          ⟨_, Finset.mem_filter.mpr ⟨gen_mem hA hE hp, hp⟩, hpc⟩
end OMA.FGC
end ClosurePart
section CorePart
namespace OMA.NU
theorem int_res {a b d : ℕ} (ha : a % 4 = 2) (hb : b % 4 = 2)
    (had : a ∣ d) (hdb : d ∣ b) : d % 4 = 2 := by
  have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
  have h2d : d % 2 = 0 := Nat.mod_eq_zero_of_dvd (h2a.trans had)
  have h4d : d % 4 ≠ 0 := by
    intro hz
    have := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero hz).trans hdb)
    omega
  omega
theorem int_lower {a b d : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (had : a ∣ d) (hdb : d ∣ b) : 2 ≤ d := by
  have hd0 : d ≠ 0 := by
    intro hd
    have : b = 0 := by simpa [hd] using hdb
    omega
  exact ha.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) had)
theorem Cfg.sup_closed {a : ℕ} {P D : Finset ℕ}
    (h : Cfg a P)
    (hroot : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 →
      (c ∣ 2 ^ a + 1 ∨ c ∣ 626) → c ∈ D)
    (hclosed : ∀ p c : ℕ, p ∈ D → c.Prime → c ≠ 2 → c ≠ 5 →
      c ∣ p + 1 → c ∈ D) : P ⊆ D := by
  classical
  by_contra hn
  obtain ⟨p, hp, hpd⟩ := Finset.not_subset.mp hn
  let X := P \ D
  have hX : X.Nonempty := ⟨p, Finset.mem_sdiff.mpr ⟨hp, hpd⟩⟩
  let c := X.max' hX
  have hcX : c ∈ X := Finset.max'_mem X hX
  obtain ⟨hcP, hcD⟩ := Finset.mem_sdiff.mp hcX
  have hc := (h.primes c hcP).1
  have hc2 := (h.primes c hcP).2
  have hc5 : c ≠ 5 := by intro he; exact h.five_not_mem (he ▸ hcP)
  apply hcD
  rcases h.source hcP with hs | hk | ⟨q, hq, hcq, hcqlt⟩
  · exact hroot c hc hc2 hc5 (Or.inl hs)
  · exact hroot c hc hc2 hc5 (Or.inr hk)
  · have hqD : q ∈ D := by
      by_contra hqD
      have hqX : q ∈ X := Finset.mem_sdiff.mpr ⟨hq, hqD⟩
      have := Finset.le_max' X q hqX
      omega
    exact hclosed q c hqD hc hc2 hc5 hcq
theorem Cfg.gen_mid {a b d : ℕ} {P R : Finset ℕ}
    (h : Cfg a P) (g : Cfg b R) (had : a ∣ d) (hdb : d ∣ b) :
    ∃ D : Finset ℕ, P ⊆ D ∧ D ⊆ R ∧
      (∀ c, c.Prime → c ≠ 2 → c ≠ 5 →
        (c ∣ 2 ^ d + 1 ∨ c ∣ 626) → c ∈ D) ∧
      (∀ p c, p ∈ D → c.Prime → c ≠ 2 → c ≠ 5 → c ∣ p + 1 → c ∈ D) ∧
      (∀ c ∈ D, c ∣ num d D) := by
  classical
  have hdmod := int_res h.mod_four g.mod_four had hdb
  have hadseed := seed_dvd h.mod_four hdmod had
  have hdbseed := seed_dvd hdmod g.mod_four hdb
  let A : ℕ → Prop := fun c => c.Prime ∧ c ≠ 2 ∧ c ≠ 5 ∧
    (c ∣ 2 ^ d + 1 ∨ c ∣ 626)
  let E : ℕ → ℕ → Prop := fun p c => c.Prime ∧ c ≠ 2 ∧ c ≠ 5 ∧ c ∣ p + 1
  have hA : ∀ c, A c → c ∈ R := by
    rintro c ⟨hc, hc2, hc5, hs | hk⟩
    · exact g.mem_seed hc hc2 hc5 (hs.trans hdbseed)
    · exact g.mem_ker hc hc2 hc5 hk
  have hE : ∀ p c, p ∈ R → E p c → c ∈ R := by
    rintro p c hp ⟨hc, hc2, hc5, hd⟩
    exact g.mem_succ hc hc2 hc5 hp hd
  obtain ⟨D, hDR, hroot, hclosed, hgen⟩ :=
    OMA.FGC.exists_closure R A E hA hE
  have hroots : ∀ c, c.Prime → c ≠ 2 → c ≠ 5 →
      (c ∣ 2 ^ d + 1 ∨ c ∣ 626) → c ∈ D := by
    intro c hc hc2 hc5 hcd
    exact hroot c ⟨hc, hc2, hc5, hcd⟩
  have hcl : ∀ p c, p ∈ D → c.Prime → c ≠ 2 → c ≠ 5 → c ∣ p + 1 → c ∈ D := by
    intro p c hp hc hc2 hc5 hd
    exact hclosed p c hp ⟨hc, hc2, hc5, hd⟩
  have hPD : P ⊆ D := h.sup_closed
    (fun c hc hc2 hc5 hd => hroots c hc hc2 hc5
      (hd.imp (fun hh => hh.trans hadseed) id)) hcl
  refine ⟨D, hPD, hDR, hroots, hcl, ?_⟩
  intro c hcD
  rcases hgen c hcD with hrc | ⟨p, hpD, hep⟩
  · rcases hrc.2.2.2 with hs | hk
    · exact (hs.mul_right 626).mul_right _
    · exact (hk.mul_left (2 ^ d + 1)).mul_right _
  · exact (hep.2.2.2.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hpD)).mul_left _
theorem pow_ker_fac (t : ℕ) {D : Finset ℕ}
    (hD : ∀ p ∈ D, p.Prime) (c : ℕ) :
    (2 ^ t * 5 ^ 4 * ∏ p ∈ D, p).factorization c =
      t * (2 : ℕ).factorization c + 4 * (5 : ℕ).factorization c +
        if c ∈ D then 1 else 0 := by
  rw [Nat.factorization_mul (mul_ne_zero (by positivity) (by positivity))
      (Finset.prod_ne_zero_iff.mpr fun p hp => (hD p hp).ne_zero),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_pow, Nat.factorization_pow]
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [prod_fac hD]
theorem Cfg.mid_shape {a b d : ℕ} {P R : Finset ℕ}
    (h : Cfg a P) (g : Cfg b R) (had : a ∣ d) (hdb : d ∣ b) :
    ∃ D : Finset ℕ, ∃ t : ℕ, P ⊆ D ∧ D ⊆ R ∧
      num d D = 2 ^ t * 5 ^ 4 * ∏ p ∈ D, p := by
  classical
  obtain ⟨D, hPD, hDR, hroots, hcl, hgen⟩ := h.gen_mid g had hdb
  have hdmod := int_res h.mod_four g.mod_four had hdb
  have hadseed := seed_dvd h.mod_four hdmod had
  have hdbseed := seed_dvd hdmod g.mod_four hdb
  have hlow : num a P ∣ num d D := num_dvd hadseed hPD
  have hupp : num d D ∣ num b R := num_dvd hdbseed hDR
  have hflo := (Nat.factorization_le_iff_dvd (num_ne0 a P)
    (num_ne0 d D)).mpr hlow
  have hfup := (Nat.factorization_le_iff_dvd (num_ne0 d D)
    (num_ne0 b R)).mpr hupp
  have hD : ∀ p ∈ D, p.Prime := fun p hp => (g.primes p (hDR hp)).1
  have hD2 : 2 ∉ D := fun hp => g.two_out (hDR hp)
  have hD5 : 5 ∉ D := fun hp => g.five_not_mem (hDR hp)
  have hf5 : (num d D).factorization 5 = 4 := by
    have hlo := hflo 5
    have hup := hfup 5
    rw [h.fac5] at hlo
    rw [g.fac5] at hup
    omega
  have hford : ∀ c : ℕ, c ≠ 2 → c ≠ 5 →
      (num d D).factorization c = if c ∈ D then 1 else 0 := by
    intro c hc2 hc5
    by_cases hcD : c ∈ D
    · rw [if_pos hcD]
      have hpos := (hD c hcD).factorization_pos_of_dvd (num_ne0 d D) (hgen c hcD)
      have hup := hfup c
      rw [g.facOrd hc2 hc5, if_pos (hDR hcD)] at hup
      omega
    · rw [if_neg hcD]
      by_cases hc : c.Prime
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        apply hcD
        unfold num at hd
        rcases hc.dvd_mul.mp hd with hfirst | hsucc
        · rcases hc.dvd_mul.mp hfirst with hs | hk
          · exact hroots c hc hc2 hc5 (Or.inl hs)
          · exact hroots c hc hc2 hc5 (Or.inr hk)
        · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hsucc
          exact hcl p c hp hc hc2 hc5 hcp
      · exact Nat.factorization_eq_zero_of_not_prime _ hc
  let t := (num d D).factorization 2
  refine ⟨D, t, hPD, hDR, ?_⟩
  apply Nat.eq_of_factorization_eq (num_ne0 d D)
    (mul_ne_zero (mul_ne_zero (by positivity) (by positivity))
      (Finset.prod_ne_zero_iff.mpr fun p hp => (hD p hp).ne_zero))
  intro c
  rw [pow_ker_fac t hD c]
  by_cases hc2 : c = 2
  · subst c
    simp [Nat.prime_two.factorization, (show Nat.Prime 5 by decide).factorization, hD2, t]
  by_cases hc5 : c = 5
  · subst c
    simp [Nat.prime_two.factorization, (show Nat.Prime 5 by decide).factorization, hD5, hf5]
  · rw [hford c hc2 hc5]
    simp [Nat.prime_two.factorization, (show Nat.Prime 5 by decide).factorization,
      Ne.symm hc2, Ne.symm hc5]
end OMA.NU
end CorePart
section MersennePart
section
namespace OMA.NUM
open OMA.FS
open scoped Classical BigOperators
theorem mer_exp {n : ℕ} (hn1 : n ≠ 1)
    (hP : (2 ^ n - 1).Prime) : n.Prime := by
  have hn0 : n ≠ 0 := by
    intro h
    subst n
    norm_num at hP
  refine Nat.prime_def.mpr ⟨(Nat.two_le_iff n).mpr ⟨hn0, hn1⟩, fun d hdn ↦ ?_⟩
  have hinj : ∀ x y, 2 ^ x - 1 = 2 ^ y - 1 → x = y :=
    fun x y h ↦ Nat.pow_right_injective le_rfl
      (Nat.sub_one_cancel (pow_pos (by decide : 0 < 2) x)
        (pow_pos (by decide : 0 < 2) y) h)
  let h := Nat.sub_dvd_pow_sub_pow (2 ^ d) 1 (n / d)
  rw [one_pow, ← pow_mul, Nat.mul_div_cancel' hdn] at h
  exact (hP.eq_one_or_self_of_dvd (2 ^ d - 1) h).imp (hinj d 1) (hinj d n)
theorem forest_tail (Q : Finset ℕ) (N : ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2)
    (hclosed : ∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ Q, c ∣ p + 1 → c ∈ Q)
    (hunique : ∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ Q, ∀ p' ∈ Q,
      c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (hN : 4 ≤ N)
    (hleaf : ∀ p ∈ Q, (∃ r : ℕ, p + 1 = 2 ^ r) → N ≤ p) :
    (∏ p ∈ Q, (1 + 1 / (p : ℚ))) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
  obtain ⟨g, hg⟩ := exists_child (∅ : Finset ℕ)
  have hgp : ∀ p ∈ Q, g p ≠ 1 →
      (g p).Prime ∧ g p ≠ 2 ∧ g p ∈ Q ∧ 2 * g p ≤ p + 1 := by
    intro p hp h1
    obtain ⟨hc, hc2, _⟩ := (hg p).2.2.1 h1
    exact ⟨hc, hc2, hclosed _ hc hc2 p hp (hg p).1,
      two_mul_le hc hc2 (hQ p hp).1 (hQ p hp).2 (hg p).1⟩
  have hg1 : ∀ p ∈ Q, g p ∈ Q → g p ≠ 1 := by
    intro p _ hmem h1
    have hprime := (hQ _ hmem).1
    rw [h1] at hprime
    exact Nat.not_prime_one hprime
  have hpath := path_bound g (fun p => ((p : ℚ) + 1) / ((p : ℚ) - 1))
    Q.card Q rfl
    (fun p hp => (hQ p hp).1.pos)
    (by
      intro p hp hmem
      obtain ⟨hc, _, _, htwo⟩ := hgp p hp (hg1 p hp hmem)
      have := hc.two_le
      omega)
    (by
      intro p hp p' hp' hmem he
      obtain ⟨hc, hc2, _, _⟩ := hgp p hp (hg1 p hp hmem)
      exact hunique _ hc hc2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => one_add_le_B (hQ p hp).1.two_le)
    (by
      intro p hp hmem
      obtain ⟨hc, _, _, htwo⟩ := hgp p hp (hg1 p hp hmem)
      exact B_step hc.two_le htwo)
  let L := Q.filter (fun p => g p ∉ Q)
  have hLQ : ∀ p ∈ L, p ∈ Q := fun p hp => (Finset.mem_filter.mp hp).1
  have hpow : ∀ p ∈ L, ∃ r : ℕ, p + 1 = 2 ^ r := by
    intro p hp
    have h1 : g p = 1 := by
      by_contra h1
      exact (Finset.mem_filter.mp hp).2 (hgp p (hLQ p hp) h1).2.2.1
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hd
    exact Finset.notMem_empty c ((hg p).2.1 h1 c hc hc2 hd)
  have htail := tail_bound L.card L N rfl hN
    (fun p hp => hleaf p (hLQ p hp) (hpow p hp))
    (by
      intro p hp p' hp' hlt
      obtain ⟨r, hr⟩ := hpow p hp
      obtain ⟨s, hs⟩ := hpow p' hp'
      have hrs : r < s := by
        by_contra h
        have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp h)
        omega
      have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt hrs)
      rw [pow_succ] at hle
      omega)
  exact hpath.trans htail
theorem ratio_tail {u v : ℚ} (hu : 4 ≤ u) (hv : u ^ 3 ≤ v) :
    8 * u / (8 * u - 4) < (1 + 1 / u) / (1 + 1 / v) := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := lt_of_lt_of_le (pow_pos hu0 3) hv
  have hnorm : (1 + 1 / u) / (1 + 1 / u ^ 3) =
      (u + 1) * u ^ 2 / (u ^ 3 + 1) := by
    field_simp
  have hstrict : 8 * u / (8 * u - 4) < (1 + 1 / u) / (1 + 1 / u ^ 3) := by
    rw [hnorm, div_lt_div_iff₀ (by linarith) (by positivity)]
    have hu2 : 0 < u - 2 := by linarith
    have hprod : 0 < 4 * u * (u - 2) * (u + 1) := by positivity
    nlinarith only [hprod]
  have hinv : 1 / v ≤ 1 / u ^ 3 :=
    one_div_le_one_div_of_le (pow_pos hu0 3) hv
  exact hstrict.trans_le (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (by linarith))
theorem mer_prime {a b : ℕ} (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2)
    (hclosed : ∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ Q, c ∣ p + 1 → c ∈ Q)
    (hunique : ∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ Q, ∀ p' ∈ Q,
      c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (hgap : ∀ p ∈ Q, 2 ^ a < p)
    (ha : 2 ≤ a) (heven : a % 2 = 0) (hab : 3 * a ≤ b)
    (hbalance : (∏ p ∈ Q, (1 + 1 / (p : ℚ))) =
      (1 + 1 / (2 : ℚ) ^ a) / (1 + 1 / (2 : ℚ) ^ b)) :
    (2 ^ (a + 1) - 1).Prime := by
  by_contra hnot
  have hN : 4 ≤ 2 ^ (a + 3) - 1 := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ a + 3 by omega)
    norm_num at hpow
    omega
  have hleaf : ∀ p ∈ Q, (∃ r : ℕ, p + 1 = 2 ^ r) → 2 ^ (a + 3) - 1 ≤ p := by
    intro p hp hshape
    obtain ⟨r, hr⟩ := hshape
    have hgt : a < r := by
      by_contra h
      have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp h)
      have := hgap p hp
      omega
    have hM : (2 ^ r - 1).Prime := by
      rw [← hr, Nat.add_sub_cancel]
      exact (hQ p hp).1
    have hrp : r.Prime := mer_exp (by omega) hM
    have hrodd : r % 2 = 1 := Nat.odd_iff.mp (hrp.odd_of_ne_two (by omega))
    have hrne : r ≠ a + 1 := by
      intro he
      exact hnot (he ▸ hM)
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show a + 3 ≤ r by omega)
    omega
  have htail := forest_tail Q (2 ^ (a + 3) - 1) hQ hclosed hunique hN hleaf
  have hNcast : ((2 ^ (a + 3) - 1 : ℕ) : ℚ) = 8 * (2 : ℚ) ^ a - 1 := by
    have hpowpos : 0 < (2 : ℕ) ^ (a + 3) := by positivity
    rw [Nat.cast_sub (show 1 ≤ (2 : ℕ) ^ (a + 3) by omega)]
    push_cast
    rw [pow_add]
    norm_num
    ring
  rw [hNcast, hbalance] at htail
  have hu : (4 : ℚ) ≤ (2 : ℚ) ^ a := by
    have hle := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha
    norm_num at hle
    exact hle
  have hv : ((2 : ℚ) ^ a) ^ 3 ≤ (2 : ℚ) ^ b := by
    rw [← pow_mul]
    apply pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2)
    omega
  have hstrict := ratio_tail hu hv
  have hnorm :
      (8 * (2 : ℚ) ^ a - 1 + 1) / (8 * (2 : ℚ) ^ a - 1 - 3) =
        8 * (2 : ℚ) ^ a / (8 * (2 : ℚ) ^ a - 4) := by congr 1 <;> ring
  rw [hnorm] at htail
  exact (not_lt_of_ge htail) hstrict
theorem succ_prime {a b : ℕ} (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2)
    (hclosed : ∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ Q, c ∣ p + 1 → c ∈ Q)
    (hunique : ∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ Q, ∀ p' ∈ Q,
      c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (hgap : ∀ p ∈ Q, 2 ^ a < p)
    (ha : 2 ≤ a) (heven : a % 2 = 0) (hab : 3 * a ≤ b)
    (hbalance : (∏ p ∈ Q, (1 + 1 / (p : ℚ))) =
      (1 + 1 / (2 : ℚ) ^ a) / (1 + 1 / (2 : ℚ) ^ b)) :
    (a + 1).Prime := by
  exact mer_exp (by omega)
    (mer_prime Q hQ hclosed hunique hgap ha heven hab hbalance)
end OMA.NUM
end
end MersennePart
section WeightsPart
namespace OMA.NU
theorem wt_ratio (a : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 0 < p) :
    (1 + 1 / (2 : ℚ) ^ a) * (626 / 625) * wt P =
      (num a P : ℚ) / ((2 : ℚ) ^ a * 625 * ∏ p ∈ P, (p : ℚ)) := by
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hP p hp
  have e : wt P =
      (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    unfold wt
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hP p hp
    field_simp
  rw [e]
  simp only [num, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, Nat.cast_prod]
  field_simp
theorem Cfg.normalized {a : ℕ} {P : Finset ℕ} (h : Cfg a P) :
    (1 + 1 / (2 : ℚ) ^ a) * (626 / 625) * wt P = 2 := by
  have hP : ∀ p ∈ P, 0 < p := fun p hp => (h.primes p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hP p hp
  rw [wt_ratio a P hP, h.balance]
  push_cast
  rw [pow_succ]
  field_simp
theorem wt_pos (P : Finset ℕ) : 0 < wt P := by
  exact Finset.prod_pos fun p _ => by positivity
theorem one_le_wt (P : Finset ℕ) : 1 ≤ wt P := by
  exact Finset.one_le_prod fun p _ => by
    have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith
theorem wt_mono {P R : Finset ℕ} (hPR : P ⊆ R) : wt P ≤ wt R := by
  exact Finset.prod_le_prod_of_subset_of_one_le hPR
    (fun p _ => by positivity) (fun p _ _ => by
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith)
theorem wt_diff {P R : Finset ℕ} (hPR : P ⊆ R) :
    wt (R \ P) * wt P = wt R := by
  exact Finset.prod_sdiff hPR
theorem Cfg.diff_wt {a b : ℕ} {P R : Finset ℕ}
    (h : Cfg a P) (g : Cfg b R) (hab : a ∣ b) :
    wt (R \ P) = (1 + 1 / (2 : ℚ) ^ a) / (1 + 1 / (2 : ℚ) ^ b) := by
  have hg := g.normalized
  rw [← wt_diff (h.sup_mono g hab)] at hg
  apply (eq_div_iff (by positivity : (1 + 1 / (2 : ℚ) ^ b) ≠ 0)).mpr
  apply mul_right_cancel₀ (ne_of_gt (wt_pos P))
  nlinarith [h.normalized]
theorem Cfg.diff_gap {a b : ℕ} {P R : Finset ℕ}
    (h : Cfg a P) (g : Cfg b R) (hab : a ∣ b) :
    ∀ p ∈ R \ P, 2 ^ a < p := by
  intro p hp
  have hpR := (Finset.mem_sdiff.mp hp).1
  have hpq : (0 : ℚ) < p := by exact_mod_cast (g.primes p hpR).1.pos
  have hsingle : (1 + 1 / (p : ℚ)) ≤ wt (R \ P) := by
    have hsub : ({p} : Finset ℕ) ⊆ R \ P := Finset.singleton_subset_iff.mpr hp
    simpa [wt] using wt_mono hsub
  have hlt : wt (R \ P) < 1 + 1 / (2 : ℚ) ^ a := by
    rw [h.diff_wt g hab]
    exact div_lt_self (by positivity) (by
      have : (0 : ℚ) < 1 / (2 : ℚ) ^ b := by positivity
      linarith)
  have hrecip : 1 / (p : ℚ) < 1 / (2 : ℚ) ^ a := by linarith
  have hpow : (2 : ℚ) ^ a < p := lt_of_one_div_lt_one_div hpq hrecip
  exact_mod_cast hpow
theorem Cfg.diff_unique {a b : ℕ} {P R : Finset ℕ}
    (h : Cfg a P) (g : Cfg b R) (hab : a ∣ b) :
    ∀ c : ℕ, c.Prime → c ≠ 2 → ∀ p ∈ R \ P, ∀ p' ∈ R \ P,
      c ∣ p + 1 → c ∣ p' + 1 → p = p' := by
  intro c hc hc2 p hp p' hp' hd hd'
  obtain ⟨hpR, hpP⟩ := Finset.mem_sdiff.mp hp
  have hc5 : c ≠ 5 := by
    rintro rfl
    exact h.no_old_succ g hab hpR hpP (Or.inr rfl) hd
  have hf := OMA.FS.facts g.primes (OMA.FS.hK5 4) g.balance
  exact hf.2.2.1 c hc hc2 (by simpa using hc5)
    p hpR p' (Finset.mem_sdiff.mp hp').1 hd hd'
theorem Cfg.succ_pr {a b : ℕ} {P R : Finset ℕ}
    (h : Cfg a P) (g : Cfg b R) (hab : a ∣ b) (hlt : a < b) :
    (a + 1).Prime := by
  exact OMA.NUM.succ_prime (R \ P)
    (fun p hp => g.primes p (Finset.mem_sdiff.mp hp).1)
    (h.diff_closed g hab) (h.diff_unique g hab)
    (h.diff_gap g hab) h.lower (by have := h.mod_four; omega)
    (mul3_le h.lower h.mod_four g.mod_four hab hlt)
    (h.diff_wt g hab)
end OMA.NU
end WeightsPart
section InterpPart
namespace OMA.NU
theorem Cfg.mid_exp {b d t : ℕ} {D R : Finset ℕ}
    (g : Cfg b R) (hd : 2 ≤ d) (hDR : D ⊆ R)
    (hshape : num d D = 2 ^ t * 5 ^ 4 * ∏ p ∈ D, p) : t = d + 1 := by
  have hDpos : ∀ p ∈ D, 0 < p := fun p hp => (g.primes p (hDR hp)).1.pos
  have hprod : (0 : ℚ) < ∏ p ∈ D, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hDpos p hp
  have hrat : (1 + 1 / (2 : ℚ) ^ d) * (626 / 625) * wt D =
      (2 : ℚ) ^ t / (2 : ℚ) ^ d := by
    rw [wt_ratio d D hDpos]
    have hcast := congrArg (Nat.cast : ℕ → ℚ) hshape
    push_cast at hcast
    rw [hcast]
    field_simp
  have hW := one_le_wt D
  have hWmono := wt_mono hDR
  have hWRpos := wt_pos R
  have hnorm := g.normalized
  have hdpow : (0 : ℚ) < (2 : ℚ) ^ d := by positivity
  have hbpow : (0 : ℚ) < (2 : ℚ) ^ b := by positivity
  have hdrec : (0 : ℚ) < 1 / (2 : ℚ) ^ d := by positivity
  have hbrec : (0 : ℚ) < 1 / (2 : ℚ) ^ b := by positivity
  have hdpow1 : (1 : ℚ) < (2 : ℚ) ^ d := by
    exact one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) (by omega)
  have hdrec1 : 1 / (2 : ℚ) ^ d < 1 := (div_lt_one hdpow).mpr hdpow1
  have hlow : (1 : ℚ) < (2 : ℚ) ^ t / (2 : ℚ) ^ d := by
    rw [← hrat]
    nlinarith [mul_pos hdrec (by linarith : (0 : ℚ) < wt D)]
  have hRlt : (626 / 625 : ℚ) * wt R < 2 := by
    nlinarith [mul_pos hbrec hWRpos]
  have hDlt : (626 / 625 : ℚ) * wt D < 2 := by nlinarith
  have hupp : (2 : ℚ) ^ t / (2 : ℚ) ^ d < 4 := by
    rw [← hrat]
    have hp : (0 : ℚ) < (626 / 625 : ℚ) * wt D := by positivity
    nlinarith [mul_pos (by linarith : (0 : ℚ) < 1 - 1 / (2 : ℚ) ^ d) hp]
  have hltpow : (2 : ℚ) ^ d < (2 : ℚ) ^ t := by
    have := (lt_div_iff₀ hdpow).mp hlow
    simpa using this
  have htpow : (2 : ℚ) ^ t < (2 : ℚ) ^ (d + 2) := by
    have hh := (div_lt_iff₀ hdpow).mp hupp
    calc
      (2 : ℚ) ^ t < 4 * (2 : ℚ) ^ d := hh
      _ = (2 : ℚ) ^ (d + 2) := by rw [pow_add]; norm_num; ring
  have hdt : d < t := by
    by_contra! hle
    have := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hle
    linarith
  have htd : t < d + 2 := by
    by_contra! hle
    have := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hle
    linarith
  omega
theorem Cfg.interp {a b d : ℕ} {P R : Finset ℕ}
    (h : Cfg a P) (g : Cfg b R) (had : a ∣ d) (hdb : d ∣ b) :
    ∃ D : Finset ℕ, Cfg d D := by
  obtain ⟨D, t, _hPD, hDR, hshape⟩ := h.mid_shape g had hdb
  have hd := int_lower h.lower g.lower had hdb
  have ht := g.mid_exp hd hDR hshape
  refine ⟨D, hd, int_res h.mod_four g.mod_four had hdb,
    (fun p hp => g.primes p (hDR hp)), (fun hp => g.five_not_mem (hDR hp)), ?_⟩
  simpa only [ht] using hshape
end OMA.NU
end InterpPart
section FinitePart
namespace OMA.DIF
private theorem unbdd_coord {ι : Type*} [Finite ι]
    (f : ℕ → ι → ℕ) (hf : Function.Injective f) :
    ∃ i, ∀ M : ℕ, ∃ n, M ≤ f n i := by
  classical
  by_contra! h
  choose bound hbound using h
  let g : ℕ → ∀ i, Fin (bound i) := fun n i => ⟨f n i, hbound i n⟩
  have hg : Function.Injective g := by
    intro m n hmn
    apply hf
    funext i
    exact congrArg Fin.val (congrFun hmn i)
  let : Finite ℕ := Finite.of_injective g hg
  exact not_finite ℕ
private theorem fac_zero {a B p : ℕ}
    (hprimes : ∀ q, q.Prime → q ∣ a → q ≤ B) (hp : B < p) :
    a.factorization p = 0 := by
  by_cases hprime : p.Prime
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro hpa
    exact (not_le_of_gt hp) (hprimes p hprime hpa)
  · exact Nat.factorization_eq_zero_of_not_prime a hprime
private theorem dvd_coords {a b B : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hprimes : ∀ q, q.Prime → q ∣ a → q ≤ B)
    (hle : ∀ i : Fin (B + 1), a.factorization i ≤ b.factorization i) :
    a ∣ b := by
  apply (Nat.factorization_le_iff_dvd ha hb).mp
  intro p
  by_cases hp : p ≤ B
  · exact hle ⟨p, by omega⟩
  · rw [fac_zero hprimes (by omega)]
    exact Nat.zero_le _
private theorem no_succ_ray {a q : ℕ}
    (ha : 2 ≤ a) (hq : q.Prime) (hqa : q ∣ a)
    (hprime : ∀ k : ℕ, (a * q ^ k + 1).Prime) : False := by
  have ha0 : 0 < a := by omega
  have hr : (a + 1).Prime := by simpa using hprime 0
  have hqle : q ≤ a := Nat.le_of_dvd ha0 hqa
  have hndvd : ¬a + 1 ∣ q := Nat.not_dvd_of_pos_of_lt hq.pos (by omega)
  have hcop : q.Coprime (a + 1) := (hr.coprime_iff_not_dvd.mpr hndvd).symm
  have hF := Nat.ModEq.pow_card_sub_one_eq_one hr hcop
  have hd : a + 1 ∣ a * q ^ a + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    simpa [Nat.ModEq] using (hF.mul_left a).add_right 1
  have hpow : 1 < q ^ a := one_lt_pow' hq.one_lt (by omega)
  have hgt : a + 1 < a * q ^ a + 1 := by nlinarith
  rcases (hprime a).eq_one_or_self_of_dvd (a + 1) hd with h | h
  · omega
  · omega
theorem finite_C {C : ℕ → Prop} (B : ℕ)
    (ha : ∀ a, C a → 2 ≤ a)
    (hprimes : ∀ a, C a → ∀ q, q.Prime → q ∣ a → q ≤ B)
    (hinterp : ∀ a b d, C a → C b → a ∣ d → d ∣ b → C d)
    (hsuccprime : ∀ a b, C a → C b → a ∣ b → a < b → (a + 1).Prime) :
    {a | C a}.Finite := by
  classical
  by_contra hinf
  have hInf : Set.Infinite {a | C a} := hinf
  let e : ℕ ↪ {a // C a} := hInf.natEmbedding _
  let f : ℕ → ℕ := fun n => (e n).val
  have hfC : ∀ n, C (f n) := fun n => (e n).property
  have hf0 : ∀ n, f n ≠ 0 := fun n => by have := ha _ (hfC n); omega
  have hfinj : Function.Injective f := by
    intro m n h
    apply e.injective
    exact Subtype.ext h
  let v : ℕ → Fin (B + 1) → ℕ := fun n p => (f n).factorization p
  obtain ⟨g, hg⟩ := (wellQuasiOrdered_le (α := Fin (B + 1) → ℕ)).exists_monotone_subseq v
  let u : ℕ → ℕ := fun n => f (g n)
  have huC : ∀ n, C (u n) := fun n => hfC (g n)
  have hu0 : ∀ n, u n ≠ 0 := fun n => hf0 (g n)
  have huinj : Function.Injective u := hfinj.comp g.injective
  have hudvd : ∀ m n, m ≤ n → u m ∣ u n := by
    intro m n hmn
    exact dvd_coords (hu0 m) (hu0 n) (hprimes _ (huC m))
      (hg m n hmn)
  have huval : ∀ m n p, m ≤ n → (u m).factorization p ≤ (u n).factorization p := by
    intro m n p hmn
    exact (Nat.factorization_le_iff_dvd (hu0 m) (hu0 n)).mpr (hudvd m n hmn) p
  let w : ℕ → Fin (B + 1) → ℕ := fun n p => (u n).factorization p
  have hwinj : Function.Injective w := by
    intro m n h
    apply huinj
    apply Nat.dvd_antisymm
    · exact dvd_coords (hu0 m) (hu0 n) (hprimes _ (huC m))
        (fun i => (congrFun h i).le)
    · exact dvd_coords (hu0 n) (hu0 m) (hprimes _ (huC n))
        (fun i => (congrFun h i).ge)
  obtain ⟨q, hqun⟩ := unbdd_coord w hwinj
  obtain ⟨n₀, hn₀⟩ := hqun 1
  have hqprime : q.val.Prime := by
    by_contra hn
    have hz := Nat.factorization_eq_zero_of_not_prime (u n₀) hn
    change 1 ≤ (u n₀).factorization q.val at hn₀
    omega
  let a := u n₀
  have haC : C a := huC n₀
  have haq : q.val ∣ a := Nat.dvd_of_factorization_pos (by
    change (u n₀).factorization q.val ≠ 0
    change 1 ≤ (u n₀).factorization q.val at hn₀
    omega)
  have hray : ∀ k : ℕ, C (a * q.val ^ k) := by
    intro k
    obtain ⟨m, hm⟩ := hqun (a.factorization q.val + k)
    let j := max m n₀
    have haj : a ∣ u j := hudvd n₀ j (Nat.le_max_right _ _)
    have hlarge : a.factorization q.val + k ≤ (u j).factorization q.val :=
      hm.trans (huval m j q.val (Nat.le_max_left _ _))
    have hdiv : a * q.val ^ k ∣ u j := by
      apply (Nat.factorization_le_iff_dvd
        (mul_ne_zero (hu0 n₀) (pow_ne_zero _ hqprime.ne_zero)) (hu0 j)).mp
      intro p
      rw [Nat.factorization_mul (hu0 n₀) (pow_ne_zero _ hqprime.ne_zero),
        hqprime.factorization_pow, Finsupp.add_apply]
      by_cases hp : p = q.val
      · subst p
        simpa using hlarge
      · simpa [Finsupp.single_apply, hp, Ne.symm hp] using
          (Nat.factorization_le_iff_dvd (hu0 n₀) (hu0 j)).mpr haj p
    exact hinterp a (u j) (a * q.val ^ k) haC (huC j) (dvd_mul_right _ _) hdiv
  apply no_succ_ray (ha _ haC) hqprime haq
  intro k
  apply hsuccprime (a * q.val ^ k) (a * q.val ^ (k + 1)) (hray k) (hray (k + 1))
  · rw [pow_succ, ← mul_assoc]
    exact dvd_mul_right _ _
  · have hp : 0 < a * q.val ^ k :=
      Nat.mul_pos (by have := ha _ haC; omega) (pow_pos hqprime.pos _)
    rw [pow_succ, ← mul_assoc]
    nlinarith [hqprime.two_le]
theorem len_bound {C : ℕ → Prop} (B : ℕ)
    (ha : ∀ a, C a → 2 ≤ a)
    (hprimes : ∀ a, C a → ∀ q, q.Prime → q ∣ a → q ≤ B)
    (hinterp : ∀ a b d, C a → C b → a ∣ d → d ∣ b → C d)
    (hsuccprime : ∀ a b, C a → C b → a ∣ b → a < b → (a + 1).Prime) :
    ∃ L : ℕ, ∀ a, C a → a.primeFactorsList.length ≤ L := by
  have hf := finite_C B ha hprimes hinterp hsuccprime
  obtain ⟨L, hL⟩ := (hf.image (fun a => a.primeFactorsList.length)).bddAbove
  exact ⟨L, fun a hCa => hL ⟨a, hCa, rfl⟩⟩
end OMA.DIF
end FinitePart
section TargetPart
namespace OMA.NUT
open OMA.NU
theorem cfg_lengths (B : ℕ) :
    ∃ L : ℕ, ∀ a : ℕ, ∀ P : Finset ℕ, Cfg a P →
      (∀ q : ℕ, q.Prime → q ∣ a → q ≤ B) → a.primeFactorsList.length ≤ L := by
  let C : ℕ → Prop := fun a => ∃ P : Finset ℕ, Cfg a P ∧
    ∀ q : ℕ, q.Prime → q ∣ a → q ≤ B
  have hbounded := OMA.DIF.len_bound
    (C := C) B
    (by
      intro a ha
      obtain ⟨P, hP, _⟩ := ha
      exact hP.lower)
    (by
      intro a ha
      obtain ⟨_, _, hprimes⟩ := ha
      exact hprimes)
    (by
      intro a b d ha hb had hdb
      obtain ⟨P, hP, _⟩ := ha
      obtain ⟨R, hR, hbound⟩ := hb
      obtain ⟨D, hD⟩ := hP.interp hR had hdb
      exact ⟨D, hD, fun q hq hqd => hbound q hq (hqd.trans hdb)⟩)
    (by
      intro a b ha hb hab hlt
      obtain ⟨P, hP, _⟩ := ha
      obtain ⟨R, hR, _⟩ := hb
      exact hP.succ_pr hR hab hlt)
  obtain ⟨L, hL⟩ := hbounded
  exact ⟨L, fun a P hP hbound => hL a ⟨P, hP, hbound⟩⟩
theorem cfg_of_upn {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4)
    (h4 : padicValNat 2 n % 4 = 2) (ha : 2 ≤ padicValNat 2 n) :
    ∃ P : Finset ℕ, Cfg (padicValNat 2 n) P := by
  classical
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({5} : Finset ℕ))
  have hzn : 5 ∣ n :=
    (dvd_pow_self 5 two_ne_zero).trans ((hS 5).mpr rfl).2.2
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 5 → n.factorization r = 1 := by
    intro r hr hr2 hr5
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    have hsq : r ^ 2 ∣ n :=
      (hrp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)
    exact hr5 ((hS r).mp ⟨hrp, hr2, hsq⟩)
  have hzpf : 5 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one
      h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  change (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
    2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p at E
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  refine ⟨P, ?_⟩
  exact {
    lower := ha
    mod_four := h4
    primes := hP
    five_not_mem := by simp [P]
    balance := by simpa [num] using E
  }
end OMA.NUT
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R2.H2 := by
  intro B
  obtain ⟨L, hL⟩ := OMA.NUT.cfg_lengths B
  refine ⟨L, ?_⟩
  intro n hn hS he h4 ha _hsmall _h5 _h27 hbound
  obtain ⟨P, hP⟩ := OMA.NUT.cfg_of_upn hn hS he h4 (by omega)
  exact hL (padicValNat 2 n) P hP hbound
end TargetPart
