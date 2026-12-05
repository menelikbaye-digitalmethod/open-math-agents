import OMAReductions.R_oeis_a020735_R1

namespace OMA.Auto

def pl : ℕ → ℕ → ℕ → Bool
  | 0, x, d => Nat.blt x (d * d)
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && pl f x (d + 2))

theorem pl_sound : ∀ f x d, pl f x d = true → ∀ m, d ≤ m → m * m ≤ x → m % 2 = d % 2 → x % m ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro x d h m hm hmx _
    simp only [pl, Nat.blt_eq] at h
    nlinarith [Nat.mul_le_mul hm hm]
  | succ f ih =>
    intro x d h m hm hmx hpar
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · nlinarith [Nat.mul_le_mul hm hm]
    · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · omega
      · exact ih x (d + 2) h2 m (by omega) hmx (by omega)

theorem pl_complete : ∀ f x d, x < (d + 2 * f) * (d + 2 * f) →
    (∀ m, d ≤ m → m * m ≤ x → x % m ≠ 0) → pl f x d = true := by
  intro f
  induction f with
  | zero => intro x d h _; simp only [pl, Nat.blt_eq]; simpa using h
  | succ f ih =>
    intro x d h hm
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true]
    by_cases hx : x < d * d
    · exact Or.inl hx
    · refine Or.inr ⟨Nat.pos_of_ne_zero (hm d le_rfl (by omega)), ih x (d + 2) (by nlinarith) ?_⟩
      intro m hm' hmx
      exact hm m (by omega) hmx

def pr (x : ℕ) : Bool := Nat.beq x 2 || (Nat.blt 2 x && Nat.blt 0 (x % 2) && pl x x 3)

theorem pr_iff (x : ℕ) : pr x = true ↔ x.Prime := by
  simp only [pr, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, Nat.blt_eq]
  constructor
  · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
    · exact Nat.prime_two
    · by_contra hp
      have h4 := Nat.minFac_prime (show x ≠ 1 by omega)
      have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hp
      have hd := Nat.minFac_dvd x
      have hodd : x.minFac % 2 = 1 := by
        rcases h4.eq_two_or_odd with h5 | h5
        · rw [h5] at hd; omega
        · exact h5
      rcases Nat.eq_or_lt_of_le h4.two_le with h5 | h5
      · omega
      · exact pl_sound _ _ _ h3 _ (by omega) (by nlinarith) (by omega) (Nat.mod_eq_zero_of_dvd hd)
  · intro hp
    rcases hp.eq_two_or_odd with h | h
    · exact Or.inl h
    · refine Or.inr ⟨⟨by have := hp.two_le; omega, by omega⟩, pl_complete _ _ _ (by nlinarith) ?_⟩
      intro m hm hmx h0
      rcases (Nat.dvd_prime hp).1 (Nat.dvd_of_mod_eq_zero h0) with h1 | h1
      · omega
      · subst h1; nlinarith [hp.two_le]

instance (priority := high) decPrime : DecidablePred Nat.Prime := fun x => decidable_of_iff _ (pr_iff x)

def goW (P : ℕ → ℕ → Bool) (B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | c + 1, N, n => P n (N % B) && goW P B c (N / B) (n + 1)

theorem goWS (P : ℕ → ℕ → Bool) (B : ℕ) : ∀ c N n, goW P B c N n = true → ∀ i < c, ∃ e, P (n + i) e = true := by
  intro c
  induction c with
  | zero => intro _ _ i hi; omega
  | succ c ih =>
    intro N n h i hi
    simp only [goW, Bool.and_eq_true] at h
    rcases i with _ | i
    · exact ⟨_, h.1⟩
    · rw [show n + (i + 1) = n + 1 + i by omega]; exact ih _ _ h.2 i (by omega)

def P (n e : ℕ) : Bool := decide (¬ ((n % 2 = 1) ∧ (5 ≤ n) ∧ (n ≤ 1004))) || decide (Nat.Prime (n - ((e % 20 : ℕ)) ^ 2 - ((e % 20 : ℕ))) ∧ n = ((e % 20 : ℕ)) ^ 2 + ((e % 20 : ℕ)) + (n - ((e % 20 : ℕ)) ^ 2 - ((e % 20 : ℕ))))

set_option maxRecDepth 100000 in
theorem hgo : goW P 20 900 84738840338275960100275654258716833679201753627418476206418542753414532554140071193153292640146181849060640908383967544212161240571314423922149953738446091014086442356530182710586664269258735498010500076206833067827252872226082622438414416214717363571208990551172359105588051300627726622289588543708824423209415924077052517956506857393002863127695128571438431494983129254340082629886860970022675466809950053332060964531760929843902753573788705393292565622254193242187614229310129898004011718835177012302011340444493058935249860603445587558432826543198254525523779130285663248786248313010309201482881858708938533725093423951008160184795719506427703565778459964651796245723927087172867540184661252076965608743959456076312133058766780455073829258368165264214087760216610628951196305485172094034327363876393585651250272727166141722941690033805294796731218323588547461408837264651127896981314902866395645596828393930795912939045195190059385432356722131996792194708808234417458047781490136134954889833911958794245567771960792335103518958231523779456854196871680961684798446530525688034434884142725649888648671627647342013099106118049560842008002727877018255360010240000160000 5 = true ∧ goW P 20 100 63778868898105992430480393419220043429438458807954884628860513989524453568240050110006655258120840974382662287368263705600160006 905 = true := by
  decide +kernel

end OMA.Auto

open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a020735_R1.H1 := by
  intro n h0_ h1_ h2_
  obtain ⟨e, he⟩ : ∃ e, P n e = true := by
    by_cases h0 : n < 905
    · have := goWS _ _ _ _ _ hgo.1 (n - 5) (by omega)
      rwa [show 5 + (n - 5) = n by omega] at this
    · have := goWS _ _ _ _ _ hgo.2 (n - 905) (by omega)
      rwa [show 905 + (n - 905) = n by omega] at this
  simp only [P, Bool.or_eq_true, decide_eq_true_eq] at he
  rcases he with he | he
  · exact absurd ⟨h0_, h1_, h2_⟩ he
  · exact ⟨_, _, he⟩
