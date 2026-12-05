import OMAReductions.R_Erdos287_erdos_287_R1

/-! A dyadic decomposition of the two-gap Egyptian fraction problem. -/

-- Reduction Erdos287.erdos_287.R1.H2.R1 of step Erdos287.erdos_287.R1.H2
-- Credit: @lettucrisp

namespace OMA.R_Erdos287_erdos_287_R1_H2_R1

open Finset

private theorem not_dvd_lcm {p e : ℕ} (hp : p.Prime) (he : 0 < e) (B : Finset ℕ)
    (hb : ∀ d ∈ B, ¬p^e ∣ d) : ¬ p^e ∣ B.lcm id := by
  induction B using Finset.induction_on with
  | empty => simpa using (show ¬ p^e ∣ 1 by
      intro h
      have := Nat.le_of_dvd Nat.one_pos h
      exact (not_lt_of_ge this) (one_lt_pow' hp.one_lt he.ne'))
  | @insert d B hd ih =>
    have hx := hb d (mem_insert_self d B)
    have hy := ih (fun i hi => hb i (mem_insert_of_mem hi))
    let y := B.lcm id
    have dx : d ≠ 0 := fun h => hx (by simp [h])
    have dy : y ≠ 0 := fun h => hy (show p^e ∣ y by simp [h])
    rw [Finset.lcm_insert, id_eq]
    change ¬p^e ∣ Nat.lcm d y
    change ¬p^e ∣ y at hy
    rw [hp.pow_dvd_iff_le_factorization dx] at hx
    rw [hp.pow_dvd_iff_le_factorization dy] at hy
    rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero dx dy), Nat.factorization_lcm dx dy]
    change ¬ e ≤ max (d.factorization p) (y.factorization p)
    omega

private theorem gap_of_pair {k x : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ)
    (hstart : s ⟨0, by omega⟩ ≤ x+1)
    (hend : x ≤ s ⟨k-1, by omega⟩)
    (hmiss : ∀ i, s i ≠ x ∧ s i ≠ x+1) : 3 ≤ Erdos287.max_gap k s := by
  by_contra! hg
  have hbelow (j : ℕ) (hj : j < k) : s ⟨j,hj⟩ < x := by
    induction j with
    | zero => have := hmiss ⟨0,hj⟩; omega
    | succ j ih =>
      have prev := ih (by omega)
      let idx : Fin (k-1) := ⟨j, by omega⟩
      have step := Finset.le_sup (s := Finset.univ)
        (f := fun i : Fin (k-1) => s ⟨i.val+1, by omega⟩ - s ⟨i.val, by omega⟩)
        (Finset.mem_univ idx)
      change s ⟨j+1,hj⟩ - s ⟨j,by omega⟩ ≤ Erdos287.max_gap k s at step
      have := hmiss ⟨j+1,hj⟩
      omega
  exact (not_lt_of_ge hend) (hbelow (k-1) (by omega))

private theorem start_bound {k : ℕ} (hk : 2 ≤ k) (s : Fin k → ℕ) (hs : StrictMono s)
    (ha : 1 < s ⟨0, by omega⟩) (h : ∑ i, 1/(s i : ℝ) = 1) :
    2 * s ⟨0, by omega⟩ ≤ s ⟨k-1, by omega⟩ + 1 := by
  let a := s ⟨0, by omega⟩
  have hmin (i : Fin k) : a ≤ s i := hs.monotone (show (⟨0, by omega⟩ : Fin k) ≤ i from Nat.zero_le i.val)
  have hle : (a:ℝ) ≤ k := calc
    _ = ∑ i, (a:ℝ) * (1/(s i : ℝ)) := by rw [← Finset.mul_sum, h, mul_one]
    _ ≤ ∑ _ : Fin k, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := hmin i
      have hpos : 0 < (s i : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < a) hi)
      rw [mul_one_div, div_le_one hpos]
      exact_mod_cast hi
    _ = k := by simp
  have hak : a ≤ k := by exact_mod_cast hle
  have hl (j : ℕ) (hj : j < k) : a+j ≤ s ⟨j,hj⟩ := by
    induction j with
    | zero => simp [a]
    | succ j ih =>
      have hinc : s ⟨j, by omega⟩ < s ⟨j+1, hj⟩ := hs (show (⟨j,by omega⟩ : Fin k) < ⟨j+1,hj⟩ by exact Nat.lt_succ_self j)
      have := ih (by omega)
      omega
  have := hl (k-1) (by omega)
  change 2*a ≤ _
  omega

/-- Each denominator divides the lcm of the others. -/
private theorem dvd_others {S : Finset ℕ} (hpos : ∀ d ∈ S, 0 < d)
    (hsum : ∑ d ∈ S, 1/(d:ℝ) = 1) {x : ℕ} (hx : x ∈ S) :
    x ∣ (S.erase x).lcm id := by
  let B := S.erase x
  let L := B.lcm id
  have hsplit : 1/(x:ℝ) + (∑ d ∈ B, 1/(d:ℝ)) = 1 := by
    exact (Finset.add_sum_erase S (fun d : ℕ => 1/(d:ℝ)) hx).trans hsum
  have hclear : L + x*(∑ d ∈ B, L/d) = x*L := by
    apply Nat.cast_injective (R := ℝ)
    push_cast
    have h := congrArg (fun z : ℝ => (x:ℝ)*L*z) hsplit
    rw [mul_add, mul_one, mul_assoc, mul_comm (L:ℝ), ← mul_assoc,
      mul_one_div, div_self (by exact_mod_cast (hpos x hx).ne'), one_mul] at h
    rw [← h, add_right_inj, Finset.mul_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro d hd
    have hdiv : d ∣ L := dvd_lcm hd
    rw [Nat.cast_div hdiv (by exact_mod_cast (hpos d (mem_of_mem_erase hd)).ne')]
    ring
  have ht : x ∣ L + x*(∑ d ∈ B, L/d) := hclear ▸ dvd_mul_right x L
  exact (Nat.dvd_add_left (dvd_mul_right x _)).mp ht

private theorem partner {S : Finset ℕ} (hpos : ∀ d ∈ S, 0 < d)
    (hsum : ∑ d ∈ S, 1/(d:ℝ) = 1) {e x : ℕ} (he : 0 < e)
    (hx : x ∈ S) (hd : 2^e ∣ x) : ∃ y ∈ S, y ≠ x ∧ 2^e ∣ y := by
  by_contra! hn
  apply (not_dvd_lcm Nat.prime_two he (S.erase x) ?_) (hd.trans (dvd_others hpos hsum hx))
  intro y hy
  exact hn y (mem_of_mem_erase hy) (ne_of_mem_erase hy)

/-- In a dyadic band [2q,4q), the central denominator 2q is forbidden.
The top remaining layer contains either neither of q,3q or both of them.
H1 rules out the empty layer. -/
def H1 : Prop :=
  ∀ e : ℕ, 0 < e → let q := 2^e
    ∀ R : Finset ℕ, (∀ d ∈ R, 2 ≤ d ∧ d < 4*q ∧ ¬q ∣ d) →
    2*q-1 ∈ R → 2*q+1 ∈ R →
    (∀ a ∈ R, ∀ b ∈ R, ∀ x, a ≤ x → x < b → x ∈ R ∨ x+1 ∈ R) →
    ∑ d ∈ R, 1/(d:ℝ) ≠ 1

/-- In the occupied layer, remove q and 3q and test the remaining reciprocal budget. -/
def H2 : Prop :=
  ∀ e : ℕ, 0 < e → let q := 2^e
    ∀ R : Finset ℕ, (∀ d ∈ R, 2 ≤ d ∧ d < 4*q ∧ ¬q ∣ d) →
    2*q-1 ∈ R → 2*q+1 ∈ R →
    let T := insert q (insert (3*q) R)
    (∀ a ∈ T, ∀ b ∈ T, ∀ x, a ≤ x → x < b → x ∈ T ∨ x+1 ∈ T) →
    ∑ d ∈ R, 1/(d:ℝ) ≠ 1 - 4/(3*(q:ℝ))

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_R1.H2 := by
  intro emptyLayer fullLayer k hk s hs ha hsum hg
  let M := s ⟨k-1,by omega⟩
  let S := univ.image s
  have bounds : ∀ d ∈ S, 2 ≤ d ∧ d ≤ M := by
    intro d hd
    obtain ⟨i, _, rfl⟩ := mem_image.mp hd
    have low := hs.monotone (show (⟨0,by omega⟩ : Fin k) ≤ i from Nat.zero_le _)
    exact ⟨by omega, hs.monotone (show i ≤ ⟨k-1,by omega⟩ from (show i.val ≤ k-1 by omega))⟩
  have hpos := fun d hd => (by have := (bounds d hd).1; omega : 0 < d)
  have hS : ∑ d ∈ S, 1/(d:ℝ) = 1 := by
    simpa [S, sum_image (fun i _ j _ h => hs.injective h)] using hsum
  have hM : 4 ≤ M := by
    by_contra! hm
    have sub : S ⊆ {2,3} := by
      intro d hd
      obtain ⟨hl,hu⟩ := bounds d hd
      simp; omega
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => 1/(d:ℝ)) sub (by intros; positivity)
    rw [hS] at h
    norm_num at h
  let e := Nat.log 2 (M/2)
  let q := 2^e
  have he : 0 < e := Nat.log_pos (by decide) (by omega)
  have hq : 2 ≤ q := by
    change 2 ≤ 2^e
    calc 2 = 2^1 := by decide
         _ ≤ _ := Nat.pow_le_pow_right (by decide) he
  have lowM : 2*q ≤ M := by
    have h : q ≤ M/2 := Nat.pow_log_le_self 2 (by omega)
    omega
  have highM : M < 4*q := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (M/2)
    change M/2 < 2^(e+1) at h
    rw [pow_succ] at h
    change M/2 < q*2 at h
    omega
  have noCenter : 2*q ∉ S := by
    intro hx
    have hc : 2^(e+1) = 2*q := by simp [q,pow_succ,Nat.mul_comm]
    obtain ⟨y,hy,hn,hd⟩ := partner hpos hS (Nat.succ_pos e) hx (hc ▸ dvd_refl _)
    rw [hc] at hd
    obtain ⟨j,rfl⟩ := hd
    obtain ⟨hlo,hhi⟩ := bounds _ hy
    have hj : j < 2 := by
      by_contra! hj
      have := Nat.mul_le_mul_left (2*q) hj
      omega
    interval_cases j <;> simp only [Nat.mul_zero,Nat.mul_one] at hlo hn <;> omega
  have cover (x : ℕ) (lo : s ⟨0,by omega⟩ ≤ x+1) (hi : x ≤ M) : x ∈ S ∨ x+1 ∈ S := by
    by_contra! hn
    have g := gap_of_pair hk s lo hi (fun i => by
      have hm : s i ∈ S := mem_image_of_mem _ (mem_univ _)
      exact ⟨fun h => hn.1 (h ▸ hm), fun h => hn.2 (h ▸ hm)⟩)
    omega
  have start := start_bound hk s hs ha hsum
  change 2*_ ≤ M+1 at start
  have left : 2*q-1 ∈ S := by
    have h := cover (2*q-1) (by omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega), or_iff_left noCenter] at h
  have right := (cover (2*q) (by omega) lowM).resolve_left noCenter
  have holes : ∀ a ∈ S, ∀ b ∈ S, ∀ x, a ≤ x → x < b → x ∈ S ∨ x+1 ∈ S := by
    intro a hA b hB x hl hu
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    have hmin := hs.monotone (show (⟨0,by omega⟩ : Fin k) ≤ i from Nat.zero_le _)
    exact cover x (by omega) (hu.le.trans (bounds _ hB).2)
  have mult {d : ℕ} (hd : d ∈ S) (hdq : q ∣ d) : d = q ∨ d = 3*q := by
    obtain ⟨j,rfl⟩ := hdq
    obtain ⟨hl,hu⟩ := bounds _ hd
    have hj : j < 4 := by
      by_contra! hn
      have := Nat.mul_le_mul_left q hn
      omega
    interval_cases j
    · simp at hl
    · simp
    · exact False.elim (noCenter (by simpa only [Nat.mul_comm q 2] using hd))
    · exact Or.inr (Nat.mul_comm _ _)
  have paired : q ∈ S ↔ 3*q ∈ S := by
    constructor
    · intro hqS
      obtain ⟨y,hy,hn,hd⟩ := partner hpos hS he hqS (dvd_refl q)
      rwa [(mult hy hd).resolve_left hn] at hy
    · intro h3
      obtain ⟨y,hy,hn,hd⟩ := partner hpos hS he h3 (dvd_mul_left q 3)
      rwa [(mult hy hd).resolve_right hn] at hy
  by_cases hqS : q ∈ S
  · let R := (S.erase q).erase (3*q)
    have memR (d : ℕ) : d ∈ R ↔ d ≠ 3*q ∧ d ≠ q ∧ d ∈ S := by simp [R]
    have restore : insert q (insert (3*q) R) = S := by
      ext d
      simp only [mem_insert, memR]
      have h3 := paired.mp hqS
      constructor
      · rintro (rfl | rfl | ⟨_, _, h⟩) <;> assumption
      · intro h
        by_cases h₁ : d = q
        · exact Or.inl h₁
        by_cases h₂ : d = 3*q
        · exact Or.inr (Or.inl h₂)
        exact Or.inr (Or.inr ⟨h₂,h₁,h⟩)
    have residual := fullLayer e he R (fun d hd => by
      obtain ⟨hn₃,hn₁,hdS⟩ := (memR _).mp hd
      exact ⟨(bounds _ hdS).1, (bounds _ hdS).2.trans_lt highM, fun h => (mult hdS h).elim hn₁ hn₃⟩)
      ((memR _).mpr ⟨by omega,by omega,left⟩) ((memR _).mpr ⟨by omega,by omega,right⟩)
      (by rw [restore]; exact holes)
    apply residual
    rw [← restore] at hS
    rw [sum_insert (by simp [memR]; omega), sum_insert (by simp [memR])] at hS
    push_cast at hS
    have hqr : (q:ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    field_simp [hqr] at hS ⊢
    linarith
  · apply emptyLayer e he S _ left right holes hS
    intro d hd
    exact ⟨(bounds _ hd).1, (bounds _ hd).2.trans_lt highM, fun h =>
      (mult hd h).elim (fun heq => hqS (heq ▸ hd)) (fun heq => hqS (paired.mpr (heq ▸ hd)))⟩

end OMA.R_Erdos287_erdos_287_R1_H2_R1
